// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Translation between yaspar-ir typed ASTs and cvc5 objects.
//!
//! This module provides bidirectional translation between yaspar-ir and cvc5:
//!
//! - **Forward** ([`ConvertToCvc5`]): translates yaspar-ir [`Sort`], [`Term`], and [`Command`]
//!   into their cvc5 counterparts.
//! - **Backward** ([`ConvertFromCvc5`]): translates cvc5 sorts and terms back into yaspar-ir
//!   typed ASTs.
//!
//! # Forward translation
//!
//! - [`ConvertToCvc5<Env>`] — the core trait, implemented for [`Sort`], [`Term`], and [`Command`].
//! - [`Cvc5Env<'tm, Ctx>`] — holds a [`cvc5_14::TermManager`], a [`Context`] handle (any
//!   `Ctx: HasMutRef<Context>` — e.g. `&mut Context`, `Rc<RefCell<Context>>`), and caches
//!   for sort/term/symbol translation in both directions. Used as the environment for
//!   `Sort::to_cvc5`, `Term::to_cvc5`, `CSort::conv_from_cvc5`, and `CTerm::conv_from_cvc5`.
//! - [`Cvc5EnvSolver`] — wraps a [`Cvc5Env`] and a [`Solver`]. Used as the environment
//!   for `Command::to_cvc5`, since commands may interact with the solver (e.g. `assert`,
//!   `check-sat`, `define-fun`).
//!
//! # Backward translation
//!
//! - [`ConvertFromCvc5<Env>`] — the core trait, implemented for [`CSort`] and [`CTerm`].
//! - [`Cvc5Env`] — also serves as the environment for backward translation, sharing the
//!   sort/term caches with the forward direction, and additionally holding scoped variable
//!   bindings and a record of uninterpreted sort values encountered.
//!
//! The backward translation handles constants, logical connectives, quantifiers (including
//! `:pattern` annotations), arithmetic/bitvector/string operators, indexed operators,
//! datatype constructors/selectors/testers, match expressions, and uninterpreted sort values.
//!
//! Command results that carry terms ([`CommandResult::GetValue`] and [`CommandResult::Terms`])
//! are backward-translated into yaspar-ir [`Term`] values before being returned, so callers
//! never see raw [`CTerm`] handles.
//!
//! # Example
//!
//! ```rust
//! use yaspar_ir::cvc5::{Solver, TermManager};
//! use yaspar_ir::ast::{Context, Typecheck};
//! use yaspar_ir::cvc5::{ConvertToCvc5, Cvc5Env, Cvc5EnvSolver};
//! use yaspar_ir::untyped::UntypedAst;
//!
//! let mut ctx = Context::new();
//! let cmds = UntypedAst
//!     .parse_script_str("(set-logic QF_LIA) (declare-const x Int) (assert (> x 0)) (check-sat)")
//!     .unwrap()
//!     .type_check(&mut ctx)
//!     .unwrap();
//!
//! let mut tm = TermManager::new();
//! let mut solver = Solver::new(&tm);
//! let mut env = Cvc5Env::new(&mut tm, &mut ctx);
//! let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
//! for cmd in &cmds {
//!     cmd.to_cvc5(&mut es).unwrap();
//! }
//! ```
//!
//! # Caching
//!
//! [`Cvc5Env`] keeps a single bidirectional cache for sorts and a single one for terms, shared
//! by both directions: a forward translation that produces a `(yaspar, cvc5)` pair populates
//! the cache, and a subsequent reverse translation of the same cvc5 object hits it without
//! recomputing.
//!
//! # Assertion levels
//!
//! `push` and `pop` are forwarded to the solver, and [`Cvc5Env`] tracks the same levels: the
//! sorts, globals and `:named` labels declared in a level, as well as the cache entries added in
//! it, are discarded when the level is popped; `reset-assertions` discards all of them. Since
//! cvc5 has no full reset, `reset` is rejected; see [`Cvc5Env::reset_env`].
//!
//! # Annotations
//!
//! Quantifier `:pattern` annotations are preserved in both directions: translated to cvc5
//! `INST_PATTERN` / `INST_PATTERN_LIST` terms in the forward direction, and reconstructed as
//! `Attribute::Pattern` annotations in the backward direction.
//!
//! `:named` annotations on `assert` are recorded in a `CTerm → name` table during forward
//! translation. When cvc5 returns terms that match a named assertion (e.g. via
//! `get-unsat-core`, `get-assertions`, or `get-unsat-assumptions`), the recorded name is
//! returned as a yaspar-ir global identifier rather than the assertion body — recovering
//! the SMT-LIB label that cvc5's solver-level API would otherwise drop.

use crate::ast::alg::{LocalId, VarBinding};
use crate::ast::*;
use crate::ast::{DefaultDialect, Dialect};
use crate::raw::alg;
use crate::raw::alg::CheckIdentifier;
use crate::raw::alg::rec::TermRecursionScheme;
use crate::raw::alg::rec_memo::{MemoizedRecursion, MemoizedScheme, Memoizing};
use crate::statics::*;
use crate::traits::{AllocatableString, Contains, HasMutRef, Repr};
use crate::untyped::UntypedAst;
pub use cvc5_14::{Kind, ProofComponent, Solver, TermManager};
use dashu::float::DBig;
use dashu::integer::{IBig, Sign, UBig};
use num_traits::Signed;
use scoped::{ScopedBiCache, ScopedMap};
use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;
use yaspar::ast::Keyword;
use yaspar::{binary_to_string, hex_to_string};
use yaspar_macros::stack_safe;

mod scoped;

/// A cvc5 sort, tied to the lifetime of the [`TermManager`] that created it.
pub type CSort = cvc5_14::Sort;
/// A cvc5 term, tied to the lifetime of the [`TermManager`] that created it.
pub type CTerm = cvc5_14::Term;
/// A cvc5 satisfiability result, tied to the lifetime of the [`Solver`] that produced it.
pub type CResult = cvc5_14::SmtResult;
/// A cvc5 proof object, tied to the lifetime of the [`Solver`] that produced it.
pub type CProof = cvc5_14::Proof;
type Res<T> = std::result::Result<T, String>;

/// Report a cvc5 error in this module's [`Res`]
trait IntoRes<T> {
    fn res(self) -> Res<T>;
}

impl<T> IntoRes<T> for cvc5_14::Result<T> {
    fn res(self) -> Res<T> {
        self.map_err(|e| e.to_string())
    }
}

/// The result of translating and executing a single SMTLib command via cvc5.
///
/// cvc5 reference counts satisfiability results and proofs, so they may outlive the [`Solver`]
/// that produced them.
#[derive(Debug)]
pub enum CommandResult {
    /// No meaningful return value (declarations, definitions, `assert`, `set-logic`,
    /// `set-info`, `set-option`, `define-sort`, `push`, `pop`, `reset-assertions`, `echo`,
    /// `exit`).
    None,
    /// Result of `check-sat` or `check-sat-assuming`.
    CheckSat(CResult),
    /// Result of `get-value`: a list of yaspar-ir terms (each cvc5-returned value
    /// is backward-translated into [`Term`]).
    GetValue(Vec<Term>),
    /// Result of `get-model`: the model as a string.
    GetModel(String),
    /// Result of `get-assertions`, `get-unsat-core`, or `get-unsat-assumptions`: a list
    /// of yaspar-ir terms. For each cvc5-returned formula, if its `CTerm` was registered
    /// via an `(assert (! ... :named X))` form, `X` is returned as a global identifier;
    /// otherwise the formula is backward-translated into a [`Term`].
    Terms(Vec<Term>),
    /// Result of `get-info` or `get-option`: a string response.
    Info(String),
    /// Result of `get-proof`: the full proof tree.
    GetProof(Vec<CProof>),
}

/// Convert a yaspar-ir typed AST node to its cvc5 counterpart.
///
/// This trait is implemented for [`Sort`], [`Term`], and [`Command`], each with a
/// different environment type:
///
/// | AST node    | Environment          | Output             |
/// |-------------|----------------------|--------------------|
/// | [`Sort`]    | [`Cvc5Env`]          | [`CSort`]          |
/// | [`Term`]    | [`Cvc5Env`]          | [`CTerm`]          |
/// | [`Command`] | [`Cvc5EnvSolver`]    | [`CommandResult`]  |
///
/// Translation may fail if the AST references symbols or sorts not yet registered
/// in the environment (e.g. an undeclared global variable).
pub trait ConvertToCvc5<Env> {
    /// The cvc5 type produced by the translation.
    type Output;
    /// Translate `self` into a cvc5 object, using `env` for symbol/sort lookup and caching.
    fn to_cvc5(&self, env: &mut Env) -> Res<Self::Output>;
}

/// Convert a cvc5 object back to its yaspar-ir typed AST counterpart.
///
/// This trait is implemented for [`CSort`] and [`CTerm`], both using
/// [`Cvc5Env`] as the environment:
///
/// | cvc5 type   | Environment   | Output   |
/// |-------------|---------------|----------|
/// | [`CSort`]   | [`Cvc5Env`]   | [`Sort`] |
/// | [`CTerm`]   | [`Cvc5Env`]   | [`Term`] |
///
/// Translation may fail if the cvc5 object uses features not supported by yaspar-ir
/// (e.g. floating-point sorts, set operations).
pub trait ConvertFromCvc5<Env> {
    /// The yaspar-ir type produced by the translation.
    type Output;
    /// Translate `self` into a yaspar-ir object, using `env` for allocation and scope tracking.
    fn conv_from_cvc5(&self, env: &mut Env) -> Res<Self::Output>;
}

/// A translated cvc5 term together with any `:pattern` annotations collected during traversal.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct WithPattern {
    /// The translated cvc5 term.
    term: CTerm,
    /// Pattern terms collected from `:pattern` annotations (empty when none are present).
    ///
    /// Multiple `:pattern`s are maintained.
    patterns: Vec<Vec<CTerm>>,
    /// Terms collected from `:no-pattern` annotations (each an anti-trigger).
    #[cfg(feature = "no-pattern")]
    no_patterns: Vec<CTerm>,
}

/// Pattern / anti-pattern groups collected from a term's annotations, produced
/// by the `on_attribute_*` callbacks and merged in `on_annotated`.
#[derive(Default)]
pub struct PatternAttrs {
    /// `:pattern` groups; each becomes an `INST_PATTERN`.
    patterns: Vec<Vec<CTerm>>,
    /// `:no-pattern` terms; each becomes an `INST_NO_PATTERN`.
    #[cfg(feature = "no-pattern")]
    no_patterns: Vec<CTerm>,
}

impl From<WithPattern> for CTerm {
    fn from(value: WithPattern) -> Self {
        value.term
    }
}

impl From<CTerm> for WithPattern {
    fn from(value: CTerm) -> Self {
        WithPattern {
            term: value,
            patterns: vec![],
            #[cfg(feature = "no-pattern")]
            no_patterns: vec![],
        }
    }
}

/// Cached sort-parameter substitution for parametric datatypes.
///
/// When translating `match` expressions over parametric datatypes, selector codomain sorts
/// are uninstantiated (e.g. the sort parameter `X`). This substitution maps sort parameters
/// to their concrete instantiations so that bound variables receive the correct sorts.
/// `None` for monomorphic datatypes.
type SortSubst = Option<(Vec<CSort>, Vec<CSort>)>;

/// The unified environment for bidirectional translation between yaspar-ir and cvc5.
///
/// This struct holds the [`TermManager`] reference, a [`Context`] handle (any
/// `Ctx: HasMutRef<Context>`, e.g. `&mut Context` or `Rc<RefCell<Context>>`), and all
/// translation state for both directions:
///
/// - **Shared**: bidirectional caches for sorts and terms, plus a `CTerm →
///   :named` table for recovering SMT-LIB labels in command results.
/// - **Forward (yaspar-ir → cvc5)**: global and local symbol tables, datatype
///   bookkeeping, scope stacks, and parametric-match substitutions.
/// - **Backward (cvc5 → yaspar-ir)**: scoped variable bindings keyed by cvc5 ids and
///   tracking of uninterpreted sort values.
///
/// # Construction
///
/// ```rust
/// use yaspar_ir::cvc5::TermManager;
/// use yaspar_ir::ast::Context;
/// use yaspar_ir::cvc5::Cvc5Env;
///
/// let mut tm = TermManager::new();
/// let mut ctx = Context::new();
/// let mut env = Cvc5Env::new(&mut tm, &mut ctx);
/// ```
pub struct Cvc5Env<'tm, Ctx, D: Dialect = DefaultDialect> {
    // ── Shared (used by both forward and reverse translation) ────────────
    /// The cvc5 term manager that owns all created sorts and terms.
    tm: &'tm mut TermManager,
    /// The backing yaspar-ir context, used during reverse translation for arena
    /// allocation and theory-aware constant construction.
    ctx: Ctx,
    /// Bidirectional cache between yaspar-ir [`Sort`] and translated [`CSort`].
    /// Used for both forward and reverse sort translation.
    sort_cache: ScopedBiCache<Sort, CSort>,
    /// Bidirectional cache between yaspar-ir [`Term`] and translated [`WithPattern`].
    /// Used for forward memoization and reverse term lookup.
    term_cache: ScopedBiCache<Term, WithPattern>,
    /// Reverse map from a translated assertion's [`CTerm`] back to the SMT-LIB `:named`
    /// label(s) declared on its enclosing `(assert (! ... :named X))` form. Populated
    /// during forward translation of `assert` commands and consulted during reverse
    /// translation of cvc5-returned terms (e.g. `get-unsat-core`).
    named_assertions: ScopedMap<CTerm, Str>,

    // ── Forward direction (yaspar-ir → cvc5) ─────────────────────────────
    /// Named sorts registered by `declare-sort` or datatype declarations. While a datatype
    /// declaration is translated, an inner scope holds the datatypes being declared, and one more the
    /// `par` parameters of the datatype at hand, which shadow them.
    sort: ScopedMap<Str, CSort>,
    /// Global symbols (constants, functions, constructors, selectors, testers).
    globals: ScopedMap<Str, CTerm>,
    /// Forward-direction local (bound) variables, keyed by their yaspar-ir local id.
    locals: HashMap<LocalId, WithPattern>,
    /// The cvc5 variable of each local that a quantifier, a function definition or a match pattern
    /// binds, keyed with its cvc5 sort, so that every binder of the local binds the same variable.
    /// A term translates the same wherever it occurs only if its locals do, and the term cache
    /// relies on that: a rewrite such as `let_elim` rebuilds a binder of the same local over
    /// sub-terms it shares with the original, which the cache returns as translated under the
    /// original binder. A fresh variable per binder would leave those sub-terms' variable unbound.
    /// The variables follow the assertion levels, like the caches.
    binder_vars: ScopedMap<(LocalId, CSort), CTerm>,
    /// Stack of bound-variable lists for scope management in quantifiers and match arms (forward direction).
    scope_stack: Vec<Vec<CTerm>>,
    /// Cached sort-parameter substitutions for parametric datatype match translation.
    sort_subst_map: ScopedMap<Term, SortSubst>,

    // ── Reverse direction (cvc5 → yaspar-ir) ─────────────────────────────
    /// Backward-direction bound variable map: cvc5 term id → VarBinding.
    locals_from: HashMap<u64, VarBinding<Str, Sort>>,
    /// Stack of bound variable cvc5 ids for scope cleanup (backward direction).
    scope_stack_from: Vec<Vec<u64>>,
    /// Allocated symbols for uninterpreted sort values encountered during reverse translation.
    uninterpreted_values: HashSet<Str>,
    /// Whether declarations go into the first assertion level, which `pop` and
    /// `reset-assertions` keep (`:global-declarations`)
    global_declarations: bool,
    /// The dialect of the context, which is only a type: nothing of it is stored.
    dialect: PhantomData<D>,
}

impl<'tm, Ctx, D: Dialect> Cvc5Env<'tm, Ctx, D>
where
    Ctx: HasMutRef<Context<D>>,
{
    /// Create a new translation environment backed by the given [`TermManager`] and [`Context`].
    pub fn new(tm: &'tm mut TermManager, ctx: Ctx) -> Self {
        Self {
            tm,
            ctx,
            sort_cache: ScopedBiCache::new(),
            term_cache: ScopedBiCache::new(),
            named_assertions: ScopedMap::new(),
            sort: ScopedMap::new(),
            globals: ScopedMap::new(),
            locals: HashMap::new(),
            binder_vars: ScopedMap::new(),
            scope_stack: vec![],
            sort_subst_map: ScopedMap::new(),
            locals_from: HashMap::new(),
            scope_stack_from: Vec::new(),
            uninterpreted_values: HashSet::new(),
            global_declarations: D::GLOBAL_DECLARATIONS,
            dialect: PhantomData,
        }
    }

    /// The cvc5 term this environment made for the global symbol `name`, if there is one: a
    /// declared or defined constant or function, a datatype constructor, selector or tester.
    ///
    /// This is how to ask cvc5 for the value of a declared function. `(get-value (f))` is not
    /// SMT-LIB, because a function symbol on its own is not a term, so yaspar-ir has no [`Term`]
    /// for `f`, and [`CommandResult::GetValue`] cannot return its value. The cvc5 constant made at
    /// `declare-fun` is a term for cvc5, and `Solver::get_value` of it gives the function's model
    /// as a `lambda`.
    pub fn global_term<S: AllocatableString<Arena>>(&mut self, name: S) -> Option<CTerm> {
        let sym = name.allocate(self.ctx.ref_mut().arena());
        self.globals.get(&sym).cloned()
    }

    /// Returns whether the given symbol is an uninterpreted sort value.
    pub fn check_uninterpreted_value<S: AllocatableString<Arena>>(&mut self, name: S) -> bool {
        let sym = name.allocate(self.ctx.ref_mut().arena());
        self.uninterpreted_values.contains(&sym)
    }

    /// Backward-translate a list of cvc5 terms, substituting any `:named` label
    /// recorded for an asserted formula in place of that formula's translation.
    fn conv_terms_with_names(&mut self, cts: &[CTerm]) -> Res<Vec<Term>> {
        cts.iter()
            .map(|ct| {
                if let Some(name) = self.named_assertions.get(ct).cloned() {
                    let mut rf = self.ctx.ref_mut();
                    let bool_sort = rf.bool_sort();
                    let qid = QualifiedIdentifier::simple(name);
                    Ok(rf.global(qid, Some(bool_sort)))
                } else {
                    ct.conv_from_cvc5(self)
                }
            })
            .collect()
    }
}

impl<'tm, Ctx, D: Dialect> Cvc5Env<'tm, Ctx, D> {
    /// The [`TermManager`] this environment translates with. The environment holds it mutably,
    /// so cvc5 sorts and terms built while the environment is alive, e.g. to translate them back,
    /// are built through here.
    pub fn term_manager(&mut self) -> &mut TermManager {
        self.tm
    }

    /// Returns the set of uninterpreted sort value names encountered.
    pub fn uninterpreted_values(&self) -> &HashSet<Str> {
        &self.uninterpreted_values
    }

    /// The number of assertion levels pushed on top of the first one
    pub fn assertion_level(&self) -> usize {
        self.globals.level()
    }

    /// Push `n` new assertion levels, mirroring `push` on the solver.
    pub fn push_levels(&mut self, n: usize) {
        self.sort_cache.push(n);
        self.term_cache.push(n);
        self.named_assertions.push(n);
        self.sort.push(n);
        self.globals.push(n);
        self.sort_subst_map.push(n);
        self.binder_vars.push(n);
    }

    /// Pop the top `n` assertion levels, mirroring `pop` on the solver: everything declared or
    /// cached in them is discarded; error if fewer than `n` levels have been pushed.
    pub fn pop_levels(&mut self, n: usize) -> Res<()> {
        let level = self.assertion_level();
        if n > level {
            return Err(format!(
                "cannot pop {n} assertion levels; only {level} have been pushed!"
            ));
        }
        self.sort_cache.pop(n);
        self.term_cache.pop(n);
        self.named_assertions.pop(n);
        self.sort.pop(n);
        self.globals.pop(n);
        self.sort_subst_map.pop(n);
        self.binder_vars.pop(n);
        Ok(())
    }

    /// Pop all assertion levels and empty the first one, mirroring `reset-assertions` on the
    /// solver: all sorts, globals and `:named` labels are discarded, but those declared under
    /// `:global-declarations`.
    pub fn reset_assertion_stack(&mut self) {
        // the caches do not track the first level, so everything is evicted
        self.sort_cache = ScopedBiCache::new();
        self.term_cache = ScopedBiCache::new();
        self.sort_subst_map = ScopedMap::new();
        self.binder_vars = ScopedMap::new();
        if self.global_declarations {
            self.named_assertions.pop_all();
            self.sort.pop_all();
            self.globals.pop_all();
        } else {
            self.named_assertions = ScopedMap::new();
            self.sort = ScopedMap::new();
            self.globals = ScopedMap::new();
        }
    }

    /// Declare a global symbol at the current assertion level, or globally.
    fn declare_global(&mut self, name: Str, ct: CTerm) {
        if self.global_declarations {
            self.globals.insert_first(name, ct);
        } else {
            self.globals.insert(name, ct);
        }
    }

    /// Declare a sort at the current assertion level, or globally.
    fn declare_sort(&mut self, name: Str, cs: CSort) {
        if self.global_declarations {
            self.sort.insert_first(name, cs);
        } else {
            self.sort.insert(name, cs);
        }
    }

    /// Record a `:named` label at the current assertion level, or globally.
    fn declare_label(&mut self, ct: CTerm, name: Str) {
        if self.global_declarations {
            self.named_assertions.insert_first(ct, name);
        } else {
            self.named_assertions.insert(ct, name);
        }
    }

    /// Drop all translation state, as if the environment were newly created.
    ///
    /// cvc5 cannot reset a [`Solver`] in place, so the `reset` command is rejected by
    /// [`Command::to_cvc5`](ConvertToCvc5::to_cvc5); to follow a `reset`, call this method and
    /// continue with a fresh [`Solver`].
    pub fn reset_env(&mut self) {
        self.global_declarations = D::GLOBAL_DECLARATIONS;
        self.reset_assertion_stack();
        self.locals.clear();
        self.scope_stack.clear();
        self.locals_from.clear();
        self.scope_stack_from.clear();
        self.uninterpreted_values.clear();
    }

    /// Push a new scope with the given cvc5 variable IDs (backward direction).
    fn push_scope_from(&mut self, ids: Vec<u64>) {
        self.scope_stack_from.push(ids);
    }

    /// Pop the current scope and remove all its bindings from `locals_from` (backward direction).
    fn pop_scope_from(&mut self) -> Vec<VarBinding<Str, Sort>> {
        let scope_ids = self
            .scope_stack_from
            .pop()
            .expect("fatal error: unbalanced scope stack!");
        scope_ids
            .iter()
            .filter_map(|id| self.locals_from.remove(id))
            .collect()
    }
}

impl<'tm, Ctx, D: Dialect> Memoizing<Term, WithPattern> for Cvc5Env<'tm, Ctx, D> {
    type Cache<'a>
        = &'a mut ScopedBiCache<Term, WithPattern>
    where
        Self: 'a;

    fn cache_mut(&mut self) -> Self::Cache<'_> {
        &mut self.term_cache
    }
}

/// Environment combining a [`Cvc5Env`] with a [`Solver`] for translating commands.
///
/// Commands like `assert`, `check-sat`, `define-fun`, and `declare-datatypes` need
/// access to both the translation environment (for sort/term translation) and the
/// solver (for issuing solver calls). This struct bundles the two together.
///
/// # Example
///
/// ```rust
/// use yaspar_ir::cvc5::{Solver, TermManager};
/// use yaspar_ir::ast::Context;
/// use yaspar_ir::cvc5::{Cvc5Env, Cvc5EnvSolver};
///
/// let mut tm = TermManager::new();
/// let mut ctx = Context::new();
/// let mut solver = Solver::new(&tm);
/// let mut env = Cvc5Env::new(&mut tm, &mut ctx);
/// let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
/// // now use es.to_cvc5() on Command values
/// ```
pub struct Cvc5EnvSolver<'a, 'tm, Ctx, D: Dialect = DefaultDialect> {
    /// The translation environment for sorts and terms.
    pub env: &'a mut Cvc5Env<'tm, Ctx, D>,
    /// The cvc5 solver instance.
    pub solver: &'a mut Solver,
}

impl<'a, 'tm, Ctx, D: Dialect> Cvc5EnvSolver<'a, 'tm, Ctx, D> {
    /// Create a new command-translation environment from a [`Cvc5Env`] and a [`Solver`].
    pub fn new(env: &'a mut Cvc5Env<'tm, Ctx, D>, solver: &'a mut Solver) -> Self {
        Self { env, solver }
    }
}

// ── Sort translation ─────────────────────────────────────────
impl<'tm, Ctx, D: Dialect> ConvertToCvc5<Cvc5Env<'tm, Ctx, D>> for Sort {
    type Output = CSort;

    fn to_cvc5(&self, env: &mut Cvc5Env<'tm, Ctx, D>) -> Res<CSort> {
        sort_to_cvc5(self, env)
    }
}

/// A sort nests in its arguments — an array's index and element, a parametric sort's parameters —
/// so the two functions that walk it are one `#[stack_safe]` group, as the backward direction is.
///
/// A sub-sort is reached through the node it sits in, i.e. through `repr()`, so what travels in a
/// frame is a reference into the arena rather than anything the driver owns.
#[stack_safe]
mod csort_forward {
    use super::*;

    /// Translate `sort`, answering from the cache when it has been translated before.
    pub(super) fn sort_to_cvc5<'tm, Ctx, D: Dialect>(
        sort: &Sort,
        env: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<CSort> {
        if let Some(cs) = env.sort_cache.get_by_left(sort) {
            return Ok(cs.clone());
        }
        let cs = translate_sort_inner(sort, env)?;
        env.sort_cache.insert(sort.clone(), cs.clone());
        Ok(cs)
    }

    pub(super) fn translate_sort_inner<'tm, Ctx, D: Dialect>(
        sort: &Sort,
        env: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<CSort> {
        let s = sort.repr();
        let name = match s {
            alg::Sort::BitVec(n) => {
                let w: u32 = n
                    .clone()
                    .try_into()
                    .map_err(|_| format!("bv width too large: {n}"))?;
                return Ok(env.tm.mk_bv_sort(w).res()?);
            }
            alg::Sort::RegLan => return Ok(env.tm.regexp_sort()),
            alg::Sort::Var(name) => name,
            alg::Sort::App(id, _) if !id.indices.is_empty() => {
                return Err(format!("unknown sort with indices: {s}"));
            }
            alg::Sort::App(id, _) => &id.symbol,
        };
        if let Some(cs) = env.sort.get(name).cloned() {
            if s.args().is_empty() {
                return Ok(cs);
            }
            // Parametric sort: instantiate with translated parameters
            let params: Vec<CSort> = params_to_cvc5(sort, env)?;
            return Ok(cs.instantiate(&params).res()?);
        }
        if sort.is_bool() {
            return Ok(env.tm.boolean_sort());
        }
        if sort.is_int() {
            return Ok(env.tm.integer_sort());
        }
        if sort.is_real() {
            return Ok(env.tm.real_sort());
        }
        if sort.is_string() {
            return Ok(env.tm.string_sort());
        }
        if sort.is_array().is_some() {
            // Through `repr()` rather than the `(Sort, Sort)` `is_array` clones, so that each
            // argument is a place in the arena and travels as a plain borrow.
            let ci = sort_to_cvc5(&sort.repr().args()[0], env)?;
            let ce = sort_to_cvc5(&sort.repr().args()[1], env)?;
            return Ok(env.tm.mk_array_sort(ci, ce).res()?);
        }
        #[cfg(feature = "finite-set")]
        if sort.is_fset().is_some() {
            let ce = sort_to_cvc5(&sort.repr().args()[0], env)?;
            return Ok(env.tm.mk_set_sort(ce).res()?);
        }

        Err(format!("unsupported sort: {sort}"))
    }

    /// Translate every argument of `sort`, in order.
    pub(super) fn params_to_cvc5<'tm, Ctx, D: Dialect>(
        sort: &Sort,
        env: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Vec<CSort>> {
        let count: usize = sort.repr().args().len();
        let mut out: Vec<CSort> = Vec::with_capacity(count);
        let mut i = 0usize;
        while i < count {
            out.push(sort_to_cvc5(&sort.repr().args()[i], env)?);
            i += 1;
        }
        Ok(out)
    }
}

// ── Reverse sort translation (CSort → Sort) ─────────────────

impl<'tm, Ctx, D: Dialect> ConvertFromCvc5<Cvc5Env<'tm, Ctx, D>> for CSort
where
    Ctx: HasMutRef<Context<D>>,
{
    type Output = Sort;

    fn conv_from_cvc5(&self, fenv: &mut Cvc5Env<'tm, Ctx, D>) -> Res<Sort> {
        conv_csort(self, fenv)
    }
}

#[stack_safe(data_in_frame)]
mod csort_cycle {
    use super::*;

    pub(super) fn conv_csort<'tm, Ctx, D: Dialect>(
        cs: &CSort,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Sort>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        if let Some(s) = fenv.sort_cache.get_by_right(&cs) {
            return Ok(s.clone());
        }
        let s = translate_sort_from_cvc5(cs, fenv)?;
        fenv.sort_cache.insert(s.clone(), cs.clone());
        Ok(s)
    }

    pub(super) fn translate_sort_from_cvc5<'tm, Ctx, D: Dialect>(
        cs: &CSort,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Sort>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        if cs.is_boolean() {
            return Ok(fenv.ctx.ref_mut().bool_sort());
        }
        if cs.is_integer() {
            return Ok(fenv.ctx.ref_mut().int_sort());
        }
        if cs.is_real() {
            return Ok(fenv.ctx.ref_mut().real_sort());
        }
        if cs.is_string() {
            return Ok(fenv.ctx.ref_mut().string_sort());
        }
        if cs.is_regexp() {
            return Ok(fenv.ctx.ref_mut().reglan_sort());
        }
        if cs.is_bv() {
            return Ok(fenv.ctx.ref_mut().bv_sort(cs.bv_size().res()?.into()));
        }
        if cs.is_array() {
            let index_sort = cs.array_index_sort().res()?;
            let idx = conv_csort(&index_sort, fenv)?;
            let element_sort = cs.array_element_sort().res()?;
            let elem = conv_csort(&element_sort, fenv)?;
            return Ok(fenv.ctx.ref_mut().array_sort(idx, elem));
        }
        #[cfg(feature = "finite-set")]
        if cs.is_set() {
            let element_sort = cs.set_element_sort().res()?;
            let elem = conv_csort(&element_sort, fenv)?;
            return Ok(fenv.ctx.ref_mut().fset_sort(elem));
        }
        // Instantiated parametric datatype (e.g. (List Int))
        if cs.is_dt() && cs.is_instantiated() {
            let name: String = cs.datatype().res()?.name().to_string();
            let params: Vec<CSort> = cs.instantiated_parameters().res()?;
            let mut ir_params: Vec<Sort> = Vec::with_capacity(params.len());
            let mut i = 0usize;
            while i < params.len() {
                ir_params.push(conv_csort(&params[i], fenv)?);
                i += 1;
            }
            let mut rf = fenv.ctx.ref_mut();
            let sym = rf.allocate_symbol(&name);
            return Ok(rf.sort_n(sym, ir_params));
        }
        // Monomorphic datatype sort
        if cs.is_dt() {
            let dt = cs.datatype().res()?;
            let name = dt.name();
            return Ok(fenv.ctx.ref_mut().simple_sort(name));
        }
        // Instantiated parametric uninterpreted sort (e.g. (Pair A B))
        if cs.is_instantiated() {
            let name: String = cs
                .uninterpreted_sort_constructor()
                .res()?
                .symbol()
                .res()?
                .to_string();
            let params: Vec<CSort> = cs.instantiated_parameters().res()?;
            let mut ir_params: Vec<Sort> = Vec::with_capacity(params.len());
            let mut i = 0usize;
            while i < params.len() {
                ir_params.push(conv_csort(&params[i], fenv)?);
                i += 1;
            }
            let mut rf = fenv.ctx.ref_mut();
            let sym = rf.allocate_symbol(&name);
            return Ok(rf.sort_n(sym, ir_params));
        }
        // Uninterpreted sort
        if cs.is_uninterpreted_sort() {
            let name = cs.symbol().res()?;
            return Ok(fenv.ctx.ref_mut().simple_sort(name));
        }
        Err(format!("unsupported cvc5 sort: {cs}"))
    }
}

// ── Term: cvc5 → yaspar-ir ───────────────────────────────────

impl<'tm, Ctx, T, D: Dialect> ConvertFromCvc5<Cvc5Env<'tm, Ctx, D>> for [T]
where
    T: ConvertFromCvc5<Cvc5Env<'tm, Ctx, D>>,
{
    type Output = Vec<T::Output>;

    fn conv_from_cvc5(&self, env: &mut Cvc5Env<'tm, Ctx, D>) -> Res<Self::Output> {
        let mut out = Vec::with_capacity(self.len());
        for s in self {
            out.push(s.conv_from_cvc5(env)?);
        }
        Ok(out)
    }
}

impl<'tm, Ctx, D: Dialect> ConvertFromCvc5<Cvc5Env<'tm, Ctx, D>> for CTerm
where
    Ctx: HasMutRef<Context<D>>,
{
    type Output = Term;

    fn conv_from_cvc5(&self, fenv: &mut Cvc5Env<'tm, Ctx, D>) -> Res<Term> {
        conv_cterm(self, fenv)
    }
}

#[stack_safe(data_in_frame)]
mod cterm_cycle {
    use super::*;

    pub(super) fn conv_cterm<'tm, Ctx, D: Dialect>(
        ct: &CTerm,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Term>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        // Reverse lookup: a plain CTerm corresponds to a `WithPattern` with empty
        // patterns (the quantifier case never reaches us as a standalone CTerm).
        let key = WithPattern::from(ct.clone());
        if let Some(t) = fenv.term_cache.get_by_right(&key) {
            return Ok(t.clone());
        }
        let t = translate_term_from_cvc5(ct, fenv)?;
        fenv.term_cache.insert(t.clone(), key);
        Ok(t)
    }

    pub(super) fn translate_term_from_cvc5<'tm, Ctx, D: Dialect>(
        ct: &CTerm,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Term>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        let kind: Kind = ct.kind();

        // ── Constants ────────────────────────────────────────────
        if ct.is_boolean_value() {
            let mut rf = fenv.ctx.ref_mut();
            let sort = Some(rf.bool_sort());
            return Ok(rf.allocate_term(ATerm::Constant(
                Constant::Bool(ct.boolean_value().res()?),
                sort,
            )));
        }
        if ct.is_integer_value() {
            let sort = conv_csort(&ct.sort(), fenv)?;
            // cvc5 gives a negative value as a signed string (e.g. "-5"), so parse signed.
            let n: IBig = ct
                .integer_value()
                .res()?
                .parse::<IBig>()
                .map_err(|e| format!("Big integer parse error: {e}"))?;
            return Ok(signed_int_term(&mut fenv.ctx.ref_mut(), n, sort));
        }
        if ct.is_real_value() {
            let sort = conv_csort(&ct.sort(), fenv)?;
            let s = ct.real_value().res()?;
            let mut rf = fenv.ctx.ref_mut();
            // cvc5 returns rationals as "num/den" or just "num"
            if let Some((num_s, den_s)) = s.split_once('/') {
                let num: DBig = format!("{num_s}.0").parse::<DBig>().unwrap();
                let d = Constant::Decimal(format!("{den_s}.0").parse::<DBig>().unwrap());
                let numer = signed_decimal_term(&mut rf, num, sort.clone());
                let denom = rf.allocate_term(ATerm::Constant(d, Some(sort.clone())));
                let sym = rf.allocate_symbol(RDIV);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.app(qid, vec![numer, denom], Some(sort)));
            }
            // No division — parse as a single decimal
            let n: DBig = format!("{s}.0")
                .parse::<DBig>()
                .map_err(|e| format!("{e}"))?;
            return Ok(signed_decimal_term(&mut rf, n, sort));
        }
        if ct.is_string_value() {
            let sort = conv_csort(&ct.sort(), fenv)?;
            let chars = ct.u32string_value().res()?;
            let s: String = chars
                .iter()
                .map(|&c| char::from_u32(c).unwrap_or('\u{FFFD}'))
                .collect();

            let mut rf = fenv.ctx.ref_mut();
            let str_val = rf.allocate_str(&s);
            return Ok(rf.allocate_term(ATerm::Constant(Constant::String(str_val), Some(sort))));
        }
        if ct.is_bv_value() {
            let sort = conv_csort(&ct.sort(), fenv)?;
            let bits: String = ct.bv_value(2).res()?;
            let (bytes, len) = match UntypedAst
                .parse_term_str(&format!("#b{bits}"))
                .map_err(|e| format!("{e}"))?
                .repr()
            {
                ATerm::Constant(alg::Constant::Binary(bytes, len), _) => (bytes.clone(), *len),
                _ => return Err(format!("bit vector literal {bits} cannot be parsed!")),
            };

            return Ok(fenv
                .ctx
                .ref_mut()
                .allocate_term(ATerm::Constant(Constant::Binary(bytes, len), Some(sort))));
        }

        // ── Logical connectives ─────────────────────────────────
        match kind {
            Kind::And => {
                let children = translate_children(ct, fenv)?;
                return Ok(fenv.ctx.ref_mut().and(children));
            }
            Kind::Or => {
                let children = translate_children(ct, fenv)?;
                return Ok(fenv.ctx.ref_mut().or(children));
            }
            Kind::Xor => {
                let children = translate_children(ct, fenv)?;
                return Ok(fenv.ctx.ref_mut().xor(children));
            }
            Kind::Not => {
                let child0 = ct.child(0).res()?;
                let child = conv_cterm(&child0, fenv)?;
                return Ok(fenv.ctx.ref_mut().not(child));
            }
            Kind::Implies => {
                let n: usize = ct.num_children();
                let mut premises = Vec::with_capacity(n - 1);
                for i in 0..n - 1 {
                    let child_i = ct.child(i).res()?;
                    premises.push(conv_cterm(&child_i, fenv)?);
                }
                let child_last = ct.child(n - 1).res()?;
                let concl = conv_cterm(&child_last, fenv)?;

                return Ok(fenv.ctx.ref_mut().implies(premises, concl));
            }
            Kind::Equal => {
                let children = translate_children(ct, fenv)?;
                let mut rf = fenv.ctx.ref_mut();

                if children.len() == 2 {
                    return Ok(rf.eq(children[0].clone(), children[1].clone()));
                }
                // Chain: (= a b c) → (and (= a b) (= b c))
                let mut eqs = Vec::with_capacity(children.len() - 1);
                for i in 0..children.len() - 1 {
                    eqs.push(rf.eq(children[i].clone(), children[i + 1].clone()));
                }
                return Ok(rf.and(eqs));
            }
            Kind::Distinct => {
                let children = translate_children(ct, fenv)?;

                return Ok(fenv.ctx.ref_mut().distinct(children));
            }
            Kind::Ite => {
                let child0 = ct.child(0).res()?;
                let b = conv_cterm(&child0, fenv)?;
                let child1 = ct.child(1).res()?;
                let t = conv_cterm(&child1, fenv)?;
                let child2 = ct.child(2).res()?;
                let e = conv_cterm(&child2, fenv)?;

                return Ok(fenv.ctx.ref_mut().ite(b, t, e));
            }
            // ── Quantifiers ─────────────────────────────────────────
            Kind::Forall | Kind::Exists => {
                let vlist: CTerm = ct.child(0).res()?;
                let body_ct: CTerm = ct.child(1).res()?;
                let mut scope_ids = Vec::new();
                for i in 0..vlist.num_children() {
                    let v: CTerm = vlist.child(i).res()?;
                    let cvc5_id = v.id();
                    let name = v.symbol().res()?.to_string();
                    let vs = conv_csort(&v.sort(), fenv)?;

                    let mut rf = fenv.ctx.ref_mut();
                    let id = rf.new_local();
                    let sym = rf.allocate_symbol(&name);
                    fenv.locals_from.insert(cvc5_id, VarBinding(sym, id, vs));
                    scope_ids.push(cvc5_id);
                }
                fenv.push_scope_from(scope_ids);

                // Collect cvc5 patterns first (without translating to ir Terms yet).
                // This lets us probe the bimap with the `WithPattern` built below on the right side
                // and short-circuit body translation on a hit.
                let mut cvc5_patterns: Vec<Vec<CTerm>> = vec![];
                // each `INST_NO_PATTERN` holds one anti-trigger, as the forward direction writes it
                #[cfg(feature = "no-pattern")]
                let mut cvc5_no_patterns: Vec<CTerm> = vec![];
                if ct.num_children() > 2 {
                    let plist: CTerm = ct.child(2).res()?;
                    for i in 0..plist.num_children() {
                        let pat: CTerm = plist.child(i).res()?;
                        match pat.kind() {
                            Kind::InstPattern => {
                                let mut pat_cterms = Vec::with_capacity(pat.num_children());
                                for j in 0..pat.num_children() {
                                    pat_cterms.push(pat.child(j).res()?);
                                }
                                cvc5_patterns.push(pat_cterms);
                            }
                            #[cfg(feature = "no-pattern")]
                            Kind::InstNoPattern => {
                                for j in 0..pat.num_children() {
                                    cvc5_no_patterns.push(pat.child(j).res()?);
                                }
                            }
                            // anything else in the list, e.g. `INST_ATTRIBUTE`, is a hint the
                            // grammar has no annotation for
                            _ => {}
                        }
                    }
                }

                let probe = WithPattern {
                    term: body_ct,
                    patterns: cvc5_patterns,
                    #[cfg(feature = "no-pattern")]
                    no_patterns: cvc5_no_patterns,
                };
                let result = translate_quantifier_body_from_cvc5(probe, fenv);

                let bindings = fenv.pop_scope_from();
                let body = result?;

                return if kind == Kind::Forall {
                    Ok(fenv.ctx.ref_mut().forall(bindings, body))
                } else {
                    Ok(fenv.ctx.ref_mut().exists(bindings, body))
                };
            }
            // ── Negation (unary minus) ──────────────────────────────
            Kind::Neg => {
                let child0 = ct.child(0).res()?;
                let child = conv_cterm(&child0, fenv)?;
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(SUB);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.app(qid, vec![child], Some(sort)));
            }

            // ── Function application (UF, constructors, selectors, testers) ──
            Kind::Constant => {
                // Uninterpreted constant (declared symbol)
                let name = ct.symbol().res()?.to_string();
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(&name);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.global(qid, Some(sort)));
            }
            Kind::ApplyUf => {
                let head: CTerm = ct.child(0).res()?;
                let name = head.symbol().res()?.to_string();
                let mut args = Vec::with_capacity(ct.num_children() - 1);
                for i in 1..ct.num_children() {
                    let child_i = ct.child(i).res()?;
                    args.push(conv_cterm(&child_i, fenv)?);
                }
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(&name);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.app(qid, args, Some(sort)));
            }
            Kind::ApplyConstructor => {
                let head: CTerm = ct.child(0).res()?;
                let name = if head.has_symbol() {
                    head.symbol().res()?.to_string()
                } else {
                    // Parametric constructor: get name from the sort's datatype
                    let dt: cvc5_14::Datatype = ct.sort().datatype().res()?;
                    let mut found = false;
                    let mut name = String::new();
                    for i in 0..dt.num_constructors() {
                        let ctor = dt.constructor(i).res()?;
                        if ctor.term() == head || ctor.num_selectors() == ct.num_children() - 1 {
                            name = ctor.name().to_string();
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Err(format!(
                            "fatal error: term {head} cannot find a case for its datatype {dt}!"
                        ));
                    }
                    name
                };
                let n: usize = ct.num_children();
                if n == 1 {
                    // Nullary constructor → global
                    let sort = conv_csort(&ct.sort(), fenv)?;

                    let mut rf = fenv.ctx.ref_mut();
                    let sym = rf.allocate_symbol(&name);
                    let qid = if ct.sort().is_dt() && ct.sort().datatype().res()?.is_parametric() {
                        QualifiedIdentifier::simple_sorted(sym, sort.clone())
                    } else {
                        QualifiedIdentifier::simple(sym)
                    };
                    return Ok(rf.global(qid, Some(sort)));
                }
                let mut args = Vec::with_capacity(n - 1);
                for i in 1..n {
                    let child_i = ct.child(i).res()?;
                    args.push(conv_cterm(&child_i, fenv)?);
                }
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(&name);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.app(qid, args, Some(sort)));
            }
            Kind::ApplySelector => {
                let head: CTerm = ct.child(0).res()?;
                let name = if head.has_symbol() {
                    head.symbol().res()?.to_string()
                } else {
                    format!("{head}")
                };
                let child1 = ct.child(1).res()?;
                let arg = conv_cterm(&child1, fenv)?;
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(&name);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.app(qid, vec![arg], Some(sort)));
            }
            Kind::ApplyTester => {
                let head: CTerm = ct.child(0).res()?;
                let tester_name = if head.has_symbol() {
                    head.symbol().res()?.to_string()
                } else {
                    format!("{head}")
                };
                // cvc5 tester names are "is_<ctor>"; extract the constructor name.
                let ctor_name: String = tester_name
                    .strip_prefix("is_")
                    .unwrap_or(&tester_name)
                    .to_string();
                let child1 = ct.child(1).res()?;
                let arg = conv_cterm(&child1, fenv)?;
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let is_sym = rf.allocate_symbol(IS);
                let ctor_sym = rf.allocate_symbol(&ctor_name);
                let id = alg::Identifier {
                    symbol: is_sym,
                    indices: vec![Index::Symbol(ctor_sym)],
                };
                let qid = QualifiedIdentifier::from(id);
                return Ok(rf.app(qid, vec![arg], Some(sort)));
            }

            // ── Variable (bound) ────────────────────────────────────
            Kind::Variable => {
                let cvc5_id = ct.id();
                if let Some(vb) = fenv.locals_from.get(&cvc5_id) {
                    return Ok(fenv.ctx.ref_mut().local(alg::Local {
                        id: vb.1,
                        symbol: vb.0.clone(),
                        sort: vb.2.clone(),
                    }));
                }
                return Err(format!(
                    "unexpected and fatal scope management error: local variable {ct} is not bound!"
                ));
            }
            // ── Nullary regexp constants ───────────────────────────────
            Kind::RegexpNone | Kind::RegexpAll | Kind::RegexpAllchar => {
                let ik = cvc5_kind_to_ident_kind(kind).unwrap();
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(ik.name());
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.global(qid, Some(sort)));
            }

            // ── BitvectorToNat ──────────────────────────────────────
            Kind::BitvectorToNat => {
                let child0 = ct.child(0).res()?;
                let child = conv_cterm(&child0, fenv)?;
                let sort = conv_csort(&ct.sort(), fenv)?;

                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(UBV_TO_INT);
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.app(qid, vec![child], Some(sort)));
            }

            // ── Match expressions ───────────────────────────────────
            Kind::Match => {
                let child0 = ct.child(0).res()?;
                let scrutinee = conv_cterm(&child0, fenv)?;
                let n: usize = ct.num_children();
                let mut arms = Vec::with_capacity(n - 1);
                let mut i: usize = 1;
                while i < n {
                    let case: CTerm = ct.child(i).res()?;
                    arms.push(translate_match_case_from_cvc5(&case, fenv)?);
                    i += 1;
                }

                return Ok(fenv.ctx.ref_mut().matching(scrutinee, arms));
            }
            // ── Const array ──────────────────────────────────────────
            #[cfg(feature = "const-array")]
            Kind::ConstArray => {
                let base = ct.const_array_base().res()?;
                let value = conv_cterm(&base, fenv)?;
                let arr_sort = conv_csort(&ct.sort(), fenv)?;
                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(CONST);
                let qid = QualifiedIdentifier::simple_sorted(sym, arr_sort.clone());
                return Ok(rf.app(qid, vec![value], Some(arr_sort)));
            }
            #[cfg(not(feature = "const-array"))]
            Kind::ConstArray => {
                return Err(format!(
                    "cvc5 constant array {ct} is not supported without the `const-array` feature"
                ));
            }

            // ── Uninterpreted sort value (from models) ──────────────
            Kind::UninterpretedSortValue => {
                let name = ct.uninterpreted_sort_value().res()?;
                let sort = conv_csort(&ct.sort(), fenv)?;
                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(&name);
                fenv.uninterpreted_values.insert(sym.clone());
                let qid = QualifiedIdentifier::simple(sym);
                return Ok(rf.global(qid, Some(sort)));
            }

            // ── Lambda ──────────────────────────────────────────────
            Kind::Lambda => return Err("higher order functions are not supported!".into()),

            // ── Sequences ───────────────────────────────────────────
            Kind::ConstSequence => return Err("sequence operations are not supported!".into()),

            // ── Sets ────────────────────────────────────────────────
            // Nullary set constants need the result sort to emit `(as set.empty …)`
            // / `(as set.universe …)`; the n-ary connectives flow through the
            // generic `cvc5_kind_to_ident_kind` path below.
            #[cfg(feature = "finite-set")]
            Kind::SetEmpty | Kind::SetUniverse => {
                let name = if kind == Kind::SetEmpty {
                    SET_EMPTY
                } else {
                    SET_UNIVERSE
                };
                let sort = conv_csort(&ct.sort(), fenv)?;
                let mut rf = fenv.ctx.ref_mut();
                let sym = rf.allocate_symbol(name);
                let qid = QualifiedIdentifier::simple_sorted(sym, sort.clone());
                return Ok(rf.global(qid, Some(sort)));
            }
            #[cfg(not(feature = "finite-set"))]
            Kind::SetEmpty
            | Kind::SetUniverse
            | Kind::SetSingleton
            | Kind::SetUnion
            | Kind::SetInter
            | Kind::SetMinus
            | Kind::SetMember
            | Kind::SetSubset
            | Kind::SetComplement
            | Kind::SetCard => {
                return Err("set operations are not supported!".into());
            }
            Kind::SetInsert => {
                return Err("the set.insert operation is not supported!".into());
            }

            // ── Floating point ──────────────────────────────────────
            Kind::ConstFloatingpoint | Kind::ConstRoundingmode | Kind::FloatingpointFp => {
                return Err("floating point operations are not supported!".into());
            }

            _ => {}
        }

        // ── Known operator kinds ────────────────────────────────
        if let Some(ik) = cvc5_kind_to_ident_kind(kind) {
            let op_name: &'static str = ik.name();
            let sort = conv_csort(&ct.sort(), fenv)?;
            let children = translate_children(ct, fenv)?;

            let mut rf = fenv.ctx.ref_mut();
            let sym = rf.allocate_symbol(op_name);
            let qid = QualifiedIdentifier::simple(sym);
            return Ok(rf.app(qid, children, Some(sort)));
        }

        // ── Indexed operators ───────────────────────────────────
        if ct.has_op() {
            let op: cvc5_14::Op = ct.op().res()?;
            let indexed = translate_indexed_from_cvc5(ct, &op, fenv)?;
            if let Some(term) = indexed {
                return Ok(term);
            }
        }

        Err(format!("unsupported cvc5 term kind: {kind:?}"))
    }

    pub(super) fn translate_children<'tm, Ctx, D: Dialect>(
        ct: &CTerm,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Vec<Term>>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        let n: usize = ct.num_children();
        let mut children = Vec::with_capacity(n);
        for i in 0..n {
            let c = ct.child(i).res()?;
            children.push(conv_cterm(&c, fenv)?);
        }
        Ok(children)
    }

    pub(super) fn translate_match_case_from_cvc5<'tm, Ctx, D: Dialect>(
        case: &CTerm,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<alg::PatternArm<Str, Term>>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        let case_kind: Kind = case.kind();
        match case_kind {
            Kind::MatchCase => {
                // Children: [pattern (ApplyConstructor), body]
                let pattern_ct: CTerm = case.child(0).res()?;
                // Nullary constructor: ApplyConstructor with just the ctor term
                let ctor_term: CTerm = pattern_ct.child(0).res()?;
                let ctor_name = if ctor_term.has_symbol() {
                    ctor_term.symbol().res()?.to_string()
                } else {
                    // Parametric constructor: the ctor_term is sort-qualified (e.g. `(as nil (List Int))`).
                    // Compare against instantiated constructor terms from the datatype.
                    let dt = pattern_ct.sort().datatype().res()?;
                    let sort = pattern_ct.sort();
                    let mut found = false;
                    let mut name = String::new();
                    for i in 0..dt.num_constructors() {
                        let c = dt.constructor(i).res()?;
                        if c.instantiated_term(sort.clone()).res()? == ctor_term {
                            name = c.name().to_string();
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return Err(format!(
                            "fatal error: term {ctor_term} cannot find a case for its datatype {dt}!"
                        ));
                    }
                    name
                };
                let case_child1 = case.child(1).res()?;
                let body = conv_cterm(&case_child1, fenv)?;

                let sym = fenv.ctx.ref_mut().allocate_symbol(&ctor_name);
                Ok(alg::PatternArm {
                    pattern: Pattern::Ctor(sym),
                    body,
                })
            }
            Kind::MatchBindCase => {
                // Children: [variable_list, pattern, body]
                let vlist = case.child(0).res()?;
                let pattern_ct: CTerm = case.child(1).res()?;
                let body_ct = case.child(2).res()?;

                // Determine if this is a wildcard or an applied constructor pattern
                let pat_kind = pattern_ct.kind();
                if pat_kind == Kind::Variable {
                    // Wildcard pattern: pattern is the same variable as in vlist
                    let v: CTerm = vlist.child(0).res()?;
                    let cvc5_id = v.id();
                    let vs = conv_csort(&v.sort(), fenv)?;

                    if v.has_symbol() {
                        let name = v.symbol().res()?.to_string();
                        let mut rf = fenv.ctx.ref_mut();
                        let id = rf.new_local();
                        let sym = rf.allocate_symbol(&name);
                        drop(rf);
                        let vb = VarBinding(sym.clone(), id, vs);
                        fenv.locals_from.insert(cvc5_id, vb);
                        fenv.push_scope_from(vec![cvc5_id]);

                        let result = conv_cterm(&body_ct, fenv);
                        fenv.pop_scope_from();
                        let body = result?;
                        Ok(alg::PatternArm {
                            pattern: Pattern::Wildcard(Some((sym, id))),
                            body,
                        })
                    } else {
                        // Anonymous wildcard — no variable binding
                        let body = conv_cterm(&body_ct, fenv)?;
                        Ok(alg::PatternArm {
                            pattern: Pattern::Wildcard(None),
                            body,
                        })
                    }
                } else {
                    // Applied constructor pattern: pattern is ApplyConstructor
                    let ctor_term: CTerm = pattern_ct.child(0).res()?;
                    let ctor_name = if ctor_term.has_symbol() {
                        ctor_term.symbol().res()?.to_string()
                    } else {
                        format!("{ctor_term}")
                    };
                    let num_args = pattern_ct.num_children() - 1;

                    let mut scope_ids = Vec::new();
                    let mut arguments = Vec::with_capacity(num_args);

                    for i in 0..num_args {
                        let arg: CTerm = pattern_ct.child(i + 1).res()?;
                        let cvc5_id = arg.id();
                        scope_ids.push(cvc5_id);
                        if arg.has_symbol() {
                            let name = arg.symbol().res()?.to_string();
                            let vs = conv_csort(&arg.sort(), fenv)?;
                            let mut rf = fenv.ctx.ref_mut();
                            let id = rf.new_local();
                            let sym = rf.allocate_symbol(&name);
                            fenv.locals_from
                                .insert(cvc5_id, VarBinding(sym.clone(), id, vs));
                            arguments.push(Some((sym, id)));
                        } else {
                            arguments.push(None);
                        }
                    }
                    fenv.push_scope_from(scope_ids);

                    let result = conv_cterm(&body_ct, fenv);
                    fenv.pop_scope_from();
                    let body = result?;

                    let ctor_sym = fenv.ctx.ref_mut().allocate_symbol(&ctor_name);
                    Ok(alg::PatternArm {
                        pattern: Pattern::Applied {
                            ctor: ctor_sym,
                            arguments,
                        },
                        body,
                    })
                }
            }
            _ => Err(format!("unsupported match case kind: {:?}", case_kind)),
        }
    }

    pub(super) fn translate_indexed_from_cvc5<'tm, Ctx, D: Dialect>(
        ct: &CTerm,
        op: &cvc5_14::Op,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Option<Term>>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        let op_kind: Kind = op.kind();
        let children = translate_children(ct, fenv)?;
        let sort = conv_csort(&ct.sort(), fenv)?;

        let idx_ubig = |i: usize| -> Res<UBig> {
            let idx_term = op.index(i).res()?;
            idx_term
                .integer_value()
                .res()?
                .parse::<UBig>()
                .map_err(|e| format!("Big integer parse error: {e}"))
        };

        let (name, indices) = match op_kind {
            Kind::BitvectorExtract => {
                let hi = idx_ubig(0)?;
                let lo = idx_ubig(1)?;
                (BV_EXTRACT, vec![Index::Numeral(hi), Index::Numeral(lo)])
            }
            Kind::BitvectorRepeat => {
                let i0 = idx_ubig(0)?;
                (BV_REPEAT, vec![Index::Numeral(i0)])
            }
            Kind::BitvectorZeroExtend => {
                let i0 = idx_ubig(0)?;
                (BV_ZERO_EXTEND, vec![Index::Numeral(i0)])
            }
            Kind::BitvectorSignExtend => {
                let i0 = idx_ubig(0)?;
                (BV_SIGN_EXTEND, vec![Index::Numeral(i0)])
            }
            Kind::BitvectorRotateLeft => {
                let i0 = idx_ubig(0)?;
                (BV_ROTATE_LEFT, vec![Index::Numeral(i0)])
            }
            Kind::BitvectorRotateRight => {
                let i0 = idx_ubig(0)?;
                (BV_ROTATE_RIGHT, vec![Index::Numeral(i0)])
            }
            Kind::Divisible => {
                let i0 = idx_ubig(0)?;
                (DIVISIBLE, vec![Index::Numeral(i0)])
            }
            Kind::IntToBitvector => {
                let i0 = idx_ubig(0)?;
                (INT_TO_BV, vec![Index::Numeral(i0)])
            }
            Kind::RegexpRepeat => {
                let i0 = idx_ubig(0)?;
                (RE_POWER, vec![Index::Numeral(i0)])
            }
            Kind::RegexpLoop => {
                let lo = idx_ubig(0)?;
                let hi = idx_ubig(1)?;
                (RE_LOOP, vec![Index::Numeral(lo), Index::Numeral(hi)])
            }
            _ => return Ok(None),
        };

        let mut rf = fenv.ctx.ref_mut();
        let sym = rf.allocate_symbol(name);
        let id = alg::Identifier {
            symbol: sym,
            indices,
        };
        let qid = QualifiedIdentifier::from(id);
        Ok(Some(rf.app(qid, children, Some(sort))))
    }

    /// Translate a quantifier body together with its `:pattern` triggers.
    fn translate_quantifier_body_from_cvc5<'tm, Ctx, D: Dialect>(
        probe: WithPattern,
        fenv: &mut Cvc5Env<'tm, Ctx, D>,
    ) -> Res<Term>
    where
        Ctx: HasMutRef<Context<D>>,
    {
        if let Some(cached) = fenv.term_cache.get_by_right(&probe) {
            return Ok(cached.clone());
        }
        let body_ct: CTerm = probe.term.clone();
        let body = conv_cterm(&body_ct, fenv)?;
        let mut attrs: Vec<Attribute> = Vec::with_capacity(probe.patterns.len());
        let mut pi = 0usize;
        while pi < probe.patterns.len() {
            let mut trigger: Vec<Term> = Vec::with_capacity(probe.patterns[pi].len());
            let mut ti = 0usize;
            while ti < probe.patterns[pi].len() {
                let t: CTerm = probe.patterns[pi][ti].clone();
                trigger.push(conv_cterm(&t, fenv)?);
                ti += 1;
            }
            attrs.push(Attribute::Pattern(trigger));
            pi += 1;
        }
        // an anti-trigger is one term rather than a group of them
        #[cfg(feature = "no-pattern")]
        {
            let mut ni = 0usize;
            while ni < probe.no_patterns.len() {
                let t: CTerm = probe.no_patterns[ni].clone();
                let anti = conv_cterm(&t, fenv)?;
                attrs.push(Attribute::NoPattern(anti));
                ni += 1;
            }
        }
        if attrs.is_empty() {
            return Ok(body);
        }
        let annotated = fenv.ctx.ref_mut().annotated(body, attrs);
        // Mirror the forward-direction shape: `Annotated(body, [:pattern …])` maps to a
        // `WithPattern` whose `term` is the body's CTerm and whose `patterns` carry the pattern
        // triggers, and whose `no_patterns` carry the anti-triggers (later absorbed into
        // `INST_PATTERN_LIST`).
        fenv.term_cache.insert(annotated.clone(), probe);
        Ok(annotated)
    }
}

/// Allocate an integer term for a possibly-negative `IBig`.
///
/// A `Numeral` is non-negative, so a negative value becomes a unary-minus
/// application `(- mag)`, matching [`CheckedApi::integer`](crate::ast::CheckedApi::integer).
fn signed_int_term<D: Dialect>(rf: &mut Context<D>, value: IBig, sort: Sort) -> Term {
    let (sign, mag) = value.into_parts();
    let num = rf.allocate_term(ATerm::Constant(Constant::Numeral(mag), Some(sort.clone())));
    match sign {
        Sign::Negative => {
            let sym = rf.allocate_symbol(SUB);
            let qid = QualifiedIdentifier::simple(sym);
            rf.app(qid, vec![num], Some(sort))
        }
        Sign::Positive => num,
    }
}

/// A similar function to [signed_int_term]
fn signed_decimal_term<D: Dialect>(rf: &mut Context<D>, value: DBig, sort: Sort) -> Term {
    let sign = value.sign();
    let num = rf.allocate_term(ATerm::Constant(
        Constant::Decimal(value.abs()),
        Some(sort.clone()),
    ));
    match sign {
        Sign::Negative => {
            let sym = rf.allocate_symbol(SUB);
            let qid = QualifiedIdentifier::simple(sym);
            rf.app(qid, vec![num], Some(sort))
        }
        Sign::Positive => num,
    }
}

/// Reverse mapping from cvc5 Kind to yaspar-ir IdentifierKind.
fn cvc5_kind_to_ident_kind(kind: Kind) -> Option<IdentifierKind> {
    use alg::IdentifierKind::*;
    Some(match kind {
        Kind::Add => Add,
        Kind::Sub => Sub,
        Kind::Mult => Mul,
        Kind::IntsDivision => Idiv,
        Kind::Division => Rdiv,
        Kind::IntsModulus => Mod,
        Kind::Abs => Abs,
        Kind::Leq => Le,
        Kind::Lt => Lt,
        Kind::Geq => Ge,
        Kind::Gt => Gt,
        Kind::ToReal => ToReal,
        Kind::ToInteger => ToInt,
        Kind::IsInteger => IsInt,
        Kind::Select => Select,
        Kind::Store => Store,
        Kind::StringConcat => StrConcat,
        Kind::StringLength => StrLen,
        Kind::StringLt => StrLt,
        Kind::StringLeq => StrLe,
        Kind::StringCharat => StrAt,
        Kind::StringSubstr => StrSubstr,
        Kind::StringPrefix => StrPrefixof,
        Kind::StringSuffix => StrSuffixof,
        Kind::StringContains => StrContains,
        Kind::StringIndexof => StrIndexof,
        Kind::StringReplace => StrReplace,
        Kind::StringReplaceAll => StrReplaceAll,
        Kind::StringReplaceRe => StrReplaceRe,
        Kind::StringReplaceReAll => StrReplaceReAll,
        Kind::StringToRegexp => StrToRe,
        Kind::StringInRegexp => StrInRe,
        Kind::StringIsDigit => StrIsDigit,
        Kind::StringToCode => StrToCode,
        Kind::StringFromCode => StrFromCode,
        Kind::StringToInt => StrToInt,
        Kind::StringFromInt => StrFromInt,
        Kind::RegexpNone => ReNone,
        Kind::RegexpAll => ReAll,
        Kind::RegexpAllchar => ReAllChar,
        Kind::RegexpConcat => ReConcat,
        Kind::RegexpUnion => ReUnion,
        Kind::RegexpInter => ReInter,
        Kind::RegexpStar => ReStar,
        Kind::RegexpComplement => ReComp,
        Kind::RegexpDiff => ReDiff,
        Kind::RegexpPlus => ReAdd,
        Kind::RegexpOpt => ReOpt,
        Kind::RegexpRange => ReRange,
        Kind::BitvectorConcat => Concat,
        Kind::BitvectorNot => BvNot,
        Kind::BitvectorNeg => BvNeg,
        Kind::BitvectorAnd => BvAnd,
        Kind::BitvectorOr => BvOr,
        Kind::BitvectorAdd => BvAdd,
        Kind::BitvectorMult => BvMul,
        Kind::BitvectorUdiv => BvUdiv,
        Kind::BitvectorUrem => BvUrem,
        Kind::BitvectorShl => BvShl,
        Kind::BitvectorLshr => BvLshr,
        Kind::BitvectorUlt => BvUlt,
        Kind::BitvectorNand => BvNand,
        Kind::BitvectorNor => BvNor,
        Kind::BitvectorXor => BvXor,
        Kind::BitvectorXnor => BvNxor,
        Kind::BitvectorComp => BvComp,
        Kind::BitvectorSub => BvSub,
        Kind::BitvectorSdiv => BvSdiv,
        Kind::BitvectorSrem => BvSrem,
        Kind::BitvectorSmod => BvSmod,
        Kind::BitvectorAshr => BvAShr,
        Kind::BitvectorUle => BvUle,
        Kind::BitvectorUgt => BvUgt,
        Kind::BitvectorUge => BvUge,
        Kind::BitvectorSlt => BvSlt,
        Kind::BitvectorSle => BvSle,
        Kind::BitvectorSgt => BvSgt,
        Kind::BitvectorSge => BvSge,
        Kind::BitvectorNego => BvNego,
        Kind::BitvectorUaddo => BvUaddo,
        Kind::BitvectorSaddo => BvSaddo,
        Kind::BitvectorUmulo => BvUmulo,
        Kind::BitvectorSmulo => BvSmulo,
        Kind::BitvectorUbvToInt => UbvToInt,
        Kind::BitvectorSbvToInt => SbvToInt,
        Kind::BitvectorUsubo => BvUsubo,
        Kind::BitvectorSsubo => BvSsubo,
        Kind::BitvectorSdivo => BvSdivo,
        #[cfg(feature = "finite-set")]
        Kind::SetUnion => SetUnion,
        #[cfg(feature = "finite-set")]
        Kind::SetInter => SetInter,
        #[cfg(feature = "finite-set")]
        Kind::SetMinus => SetMinus,
        #[cfg(feature = "finite-set")]
        Kind::SetMember => SetMember,
        #[cfg(feature = "finite-set")]
        Kind::SetSubset => SetSubset,
        #[cfg(feature = "finite-set")]
        Kind::SetSingleton => SetSingleton,
        #[cfg(feature = "finite-set")]
        Kind::SetCard => SetCard,
        #[cfg(feature = "finite-set")]
        Kind::SetComplement => SetComplement,
        _ => return None,
    })
}

// ── Identifier kind → cvc5 Kind mapping ─────────────────────
fn ident_kind_to_cvc5(k: &IdentifierKind) -> Option<Kind> {
    use alg::IdentifierKind::*;
    Some(match k {
        Add => Kind::Add,
        Sub => Kind::Sub,
        Mul => Kind::Mult,
        Idiv => Kind::IntsDivision,
        Rdiv => Kind::Division,
        Mod => Kind::IntsModulus,
        Abs => Kind::Abs,
        Le => Kind::Leq,
        Lt => Kind::Lt,
        Ge => Kind::Geq,
        Gt => Kind::Gt,
        ToReal => Kind::ToReal,
        ToInt => Kind::ToInteger,
        IsInt => Kind::IsInteger,
        Select => Kind::Select,
        Store => Kind::Store,
        StrConcat => Kind::StringConcat,
        StrLen => Kind::StringLength,
        StrLt => Kind::StringLt,
        StrLe => Kind::StringLeq,
        StrAt => Kind::StringCharat,
        StrSubstr => Kind::StringSubstr,
        StrPrefixof => Kind::StringPrefix,
        StrSuffixof => Kind::StringSuffix,
        StrContains => Kind::StringContains,
        StrIndexof => Kind::StringIndexof,
        StrReplace => Kind::StringReplace,
        StrReplaceAll => Kind::StringReplaceAll,
        StrReplaceRe => Kind::StringReplaceRe,
        StrReplaceReAll => Kind::StringReplaceReAll,
        StrToRe => Kind::StringToRegexp,
        StrInRe => Kind::StringInRegexp,
        StrIsDigit => Kind::StringIsDigit,
        StrToCode => Kind::StringToCode,
        StrFromCode => Kind::StringFromCode,
        StrToInt => Kind::StringToInt,
        StrFromInt => Kind::StringFromInt,
        ReNone => Kind::RegexpNone,
        ReAll => Kind::RegexpAll,
        ReAllChar => Kind::RegexpAllchar,
        ReConcat => Kind::RegexpConcat,
        ReUnion => Kind::RegexpUnion,
        ReInter => Kind::RegexpInter,
        ReStar => Kind::RegexpStar,
        ReComp => Kind::RegexpComplement,
        ReDiff => Kind::RegexpDiff,
        ReAdd => Kind::RegexpPlus,
        ReOpt => Kind::RegexpOpt,
        ReRange => Kind::RegexpRange,
        Concat => Kind::BitvectorConcat,
        BvNot => Kind::BitvectorNot,
        BvNeg => Kind::BitvectorNeg,
        BvAnd => Kind::BitvectorAnd,
        BvOr => Kind::BitvectorOr,
        BvAdd => Kind::BitvectorAdd,
        BvMul => Kind::BitvectorMult,
        BvUdiv => Kind::BitvectorUdiv,
        BvUrem => Kind::BitvectorUrem,
        BvShl => Kind::BitvectorShl,
        BvLshr => Kind::BitvectorLshr,
        BvUlt => Kind::BitvectorUlt,
        BvNand => Kind::BitvectorNand,
        BvNor => Kind::BitvectorNor,
        BvXor => Kind::BitvectorXor,
        BvNxor => Kind::BitvectorXnor,
        BvComp => Kind::BitvectorComp,
        BvSub => Kind::BitvectorSub,
        BvSdiv => Kind::BitvectorSdiv,
        BvSrem => Kind::BitvectorSrem,
        BvSmod => Kind::BitvectorSmod,
        BvAShr => Kind::BitvectorAshr,
        BvUle => Kind::BitvectorUle,
        BvUgt => Kind::BitvectorUgt,
        BvUge => Kind::BitvectorUge,
        BvSlt => Kind::BitvectorSlt,
        BvSle => Kind::BitvectorSle,
        BvSgt => Kind::BitvectorSgt,
        BvSge => Kind::BitvectorSge,
        BvNego => Kind::BitvectorNego,
        BvUaddo => Kind::BitvectorUaddo,
        BvSaddo => Kind::BitvectorSaddo,
        BvUmulo => Kind::BitvectorUmulo,
        BvSmulo => Kind::BitvectorSmulo,
        UbvToInt => Kind::BitvectorUbvToInt,
        SbvToInt => Kind::BitvectorSbvToInt,
        Bv2Nat => Kind::BitvectorSbvToInt,
        Bv2Int => Kind::BitvectorSbvToInt,
        BvUsubo => Kind::BitvectorUsubo,
        BvSsubo => Kind::BitvectorSsubo,
        BvSdivo => Kind::BitvectorSdivo,
        #[cfg(feature = "finite-set")]
        SetUnion => Kind::SetUnion,
        #[cfg(feature = "finite-set")]
        SetInter => Kind::SetInter,
        #[cfg(feature = "finite-set")]
        SetMinus => Kind::SetMinus,
        #[cfg(feature = "finite-set")]
        SetMember => Kind::SetMember,
        #[cfg(feature = "finite-set")]
        SetSubset => Kind::SetSubset,
        #[cfg(feature = "finite-set")]
        SetSingleton => Kind::SetSingleton,
        #[cfg(feature = "finite-set")]
        SetCard => Kind::SetCard,
        #[cfg(feature = "finite-set")]
        SetComplement => Kind::SetComplement,
        _ => return None,
    })
}

// ── Term translation ─────────────────────────────────────────
impl<'tm, Ctx, D: Dialect> ConvertToCvc5<Cvc5Env<'tm, Ctx, D>> for Term {
    type Output = CTerm;

    fn to_cvc5(&self, env: &mut Cvc5Env<'tm, Ctx, D>) -> Res<Self::Output> {
        let mut wrapped = MemoizedRecursion(env);
        MemoizedScheme::term_recursion(&mut wrapped, self).map(|t| t.into())
    }
}

fn to_term_vec(terms: Vec<WithPattern>) -> Vec<CTerm> {
    terms.into_iter().map(|t| t.into()).collect()
}

impl<'tm, Ctx, D: Dialect> TermRecursor<Str, Sort, Term> for Cvc5Env<'tm, Ctx, D> {
    type Out = WithPattern;
    type Attr = PatternAttrs;
    type Binding = (LocalId, WithPattern);
    type Pattern = ();
    type Arm = CTerm;
    type Err = String;

    fn on_constant(
        &mut self,
        _current: &Term,
        constant: &Constant,
        sort: &Option<Sort>,
    ) -> Res<WithPattern> {
        self.translate_constant(constant, sort.as_ref().unwrap())
    }

    fn on_global(
        &mut self,
        _current: &Term,
        id: &QualifiedIdentifier,
        sort: &Option<Sort>,
    ) -> Res<WithPattern> {
        // it's fine due to typed invariant
        let sort = sort.as_ref().unwrap();
        self.translate_global(id, sort)
    }

    fn on_local(&mut self, _current: &Term, id: &Local) -> Res<WithPattern> {
        self.locals
            .get(&id.id)
            .cloned()
            .ok_or_else(|| format!("unbound local: {}", id.symbol))
    }

    fn on_app(
        &mut self,
        _current: &Term,
        id: &QualifiedIdentifier,
        _ts: &[Term],
        s: &Option<Sort>,
        recs: Vec<WithPattern>,
    ) -> Res<WithPattern> {
        self.translate_app(
            id,
            recs.into_iter().map(|t| t.into()).collect(),
            s.as_ref().unwrap(),
        )
    }

    fn on_let_binding(
        &mut self,
        _current: &Term,
        vs: &[VarBinding<Str, Term>],
        _body: &Term,
        binding_idx: usize,
        binding_rec: WithPattern,
    ) -> Res<Self::Binding> {
        let idx = vs[binding_idx].1;
        Ok((idx, binding_rec))
    }
    fn setup_let_scope(
        &mut self,
        _current: &Term,
        _vs: &[VarBinding<Str, Term>],
        _body: &Term,
        vs_rec: &[Self::Binding],
    ) -> Res<()> {
        for (idx, t) in vs_rec {
            self.locals.insert(*idx, t.clone());
        }
        Ok(())
    }
    fn cleanup_let_scope_on_error(
        &mut self,
        _current: &Term,
        _vs: &[VarBinding<Str, Term>],
        _body: &Term,
        vs_rec: Vec<Self::Binding>,
    ) {
        for (idx, _) in vs_rec {
            self.locals.remove(&idx);
        }
    }

    fn on_let(
        &mut self,
        current: &Term,
        vs: &[VarBinding<Str, Term>],
        body: &Term,
        vs_rec: Vec<Self::Binding>,
        body_rec: WithPattern,
    ) -> Res<WithPattern> {
        self.cleanup_let_scope_on_error(current, vs, body, vs_rec);
        Ok(body_rec)
    }

    fn setup_quantifier_scope(
        &mut self,
        _current: &Term,
        vs: &[VarBinding<Str, Sort>],
        _t: &Term,
        _is_forall: bool,
    ) -> Res<()> {
        self.bind_vars(vs)
    }
    fn cleanup_quantifier_scope_on_error(
        &mut self,
        _current: &Term,
        vs: &[VarBinding<Str, Sort>],
        _t: &Term,
        _is_forall: bool,
    ) {
        let _ = self.unbind_vars(vs, |v| &v.1);
    }
    fn on_exists(
        &mut self,
        _current: &Term,
        vs: &[VarBinding<Str, Sort>],
        _t: &Term,
        t_rec: WithPattern,
    ) -> Res<WithPattern> {
        let bound = self.unbind_vars(vs, |v| &v.1)?;
        self.translate_quantifier_body(Kind::Exists, bound, t_rec)
    }

    fn on_forall(
        &mut self,
        _current: &Term,
        vs: &[VarBinding<Str, Sort>],
        _t: &Term,
        t_rec: Self::Out,
    ) -> Res<WithPattern> {
        let bound = self.unbind_vars(vs, |v| &v.1)?;
        self.translate_quantifier_body(Kind::Forall, bound, t_rec)
    }

    fn setup_match_case_scope(
        &mut self,
        _current: &Term,
        scrutinee: &Term,
        cases: &[PatternArm],
        scrutinee_rec: &Self::Out,
        case_idx: usize,
    ) -> Res<Self::Pattern> {
        let scr_sort = scrutinee_rec.term.sort();
        let dt = scr_sort.datatype().res()?;
        if self.sort_subst_map.get(scrutinee).is_none() {
            // For parametric datatypes, selector codomain sorts are uninstantiated (e.g. X).
            // We need to substitute the sort parameters with the actual instantiated parameters.
            let subst: SortSubst = if dt.is_parametric() {
                let params = dt.parameters().res()?;
                let inst_params = scr_sort.instantiated_parameters().res()?;
                Some((params, inst_params))
            } else {
                None
            };
            self.sort_subst_map.insert(scrutinee.clone(), subst);
        }
        // cloned, since the pattern variables are made through `self`
        let subst = self.sort_subst_map.get(scrutinee).unwrap().clone();
        match &cases[case_idx].pattern {
            Pattern::Wildcard(v) => {
                let pv = match v {
                    None => self.tm.mk_anonymous_var(scr_sort.clone()).res()?,
                    Some((name, id)) => {
                        let v = self.binder_var(*id, name, scr_sort.clone())?;
                        self.locals.insert(*id, v.clone().into());
                        v
                    }
                };
                self.scope_stack.push(vec![pv]);
            }
            Pattern::Ctor(_) => {
                self.bind_vars(&[])?;
            }
            Pattern::Applied { ctor, arguments } => {
                let ctor = dt.constructor_by_name(ctor).res()?;
                let mut pattern_args = Vec::new();
                for (i, arg) in arguments.iter().enumerate() {
                    let mut sel_sort = ctor.selector(i).res()?.codomain_sort();
                    if let Some((params, inst)) = &subst {
                        sel_sort = sel_sort.substitute_sorts(params, inst).res()?;
                    }
                    let pv = match arg {
                        Some((name, id)) => {
                            let bv = self.binder_var(*id, name, sel_sort)?;
                            self.locals.insert(*id, bv.clone().into());
                            bv
                        }
                        None => self.tm.mk_anonymous_var(sel_sort).res()?,
                    };
                    pattern_args.push(pv);
                }
                self.scope_stack.push(pattern_args);
            }
        }

        Ok(())
    }
    fn cleanup_match_case_scope_on_error(
        &mut self,
        _current: &Term,
        _scrutinee: &Term,
        cases: &[alg::PatternArm<Str, Term>],
        _scrutinee_rec: Self::Out,
        case_idx: usize,
    ) {
        let _ = self.unbind_vars(&cases[case_idx].pattern.variables_and_ids(), |v| &v.1);
    }

    fn on_match_arm(
        &mut self,
        _current: &Term,
        _scrutinee: &Term,
        cases: &[PatternArm],
        scrutinee_rec: &Self::Out,
        case_idx: usize,
        _current_pattern: Self::Pattern,
        arm: Self::Out,
    ) -> Res<Self::Arm> {
        let scr_sort = scrutinee_rec.term.sort();
        let dt = scr_sort.datatype().res()?;
        let mut args = self.unbind_vars(&cases[case_idx].pattern.variables_and_ids(), |v| &v.1)?;
        match &cases[case_idx].pattern {
            Pattern::Wildcard(_) => {
                // we know there is only one variable
                let pv = args.remove(0);
                let vlist = self
                    .tm
                    .mk_term(Kind::VariableList, std::slice::from_ref(&pv))
                    .res()?;
                Ok(self
                    .tm
                    .mk_term(Kind::MatchBindCase, &[vlist, pv, arm.into()])
                    .res()?)
            }
            Pattern::Ctor(name) => {
                let ctor = dt.constructor_by_name(name).res()?;
                let ctor_term = if dt.is_parametric() {
                    ctor.instantiated_term(scr_sort.clone()).res()?
                } else {
                    ctor.term()
                };
                let ctor_app = self
                    .tm
                    .mk_term(Kind::ApplyConstructor, &[ctor_term])
                    .res()?;
                Ok(self
                    .tm
                    .mk_term(Kind::MatchCase, &[ctor_app, arm.into()])
                    .res()?)
            }
            Pattern::Applied { ctor, .. } => {
                let ctor = dt.constructor_by_name(ctor).res()?;
                let mut pat_children = vec![ctor.term()];
                pat_children.extend(args.clone());
                let pattern = self
                    .tm
                    .mk_term(Kind::ApplyConstructor, &pat_children)
                    .res()?;
                let vlist = self.tm.mk_term(Kind::VariableList, &args).res()?;
                Ok(self
                    .tm
                    .mk_term(Kind::MatchBindCase, &[vlist, pattern, arm.into()])
                    .res()?)
            }
        }
    }

    fn on_match(
        &mut self,
        _current: &Term,
        _scrutinee: &Term,
        _cases: &[PatternArm],
        scrutinee_rec: Self::Out,
        cases_rec: Vec<Self::Arm>,
    ) -> Res<WithPattern> {
        let mut match_children = vec![scrutinee_rec.into()];
        match_children.extend(cases_rec);
        Ok(self.tm.mk_term(Kind::Match, &match_children).res()?.into())
    }

    fn on_annotated(
        &mut self,
        _current: &Term,
        _t: &Term,
        _anns: &[Attribute],
        mut t_rec: WithPattern,
        anns_rec: Vec<PatternAttrs>,
    ) -> Res<WithPattern> {
        for a in anns_rec {
            t_rec.patterns.extend(a.patterns);
            #[cfg(feature = "no-pattern")]
            t_rec.no_patterns.extend(a.no_patterns);
        }
        Ok(t_rec)
    }
    fn on_attribute_keyword(&mut self, _keyword: &Keyword) -> Res<PatternAttrs> {
        Ok(PatternAttrs::default())
    }
    fn on_attribute_constant(
        &mut self,
        _keyword: &Keyword,
        _constant: &Constant,
    ) -> Res<PatternAttrs> {
        Ok(PatternAttrs::default())
    }
    fn on_attribute_symbol(&mut self, _keyword: &Keyword, _symbol: &Str) -> Res<PatternAttrs> {
        Ok(PatternAttrs::default())
    }
    fn on_attribute_named(&mut self, _name: &Str) -> Res<PatternAttrs> {
        Ok(PatternAttrs::default())
    }

    fn on_attribute_pattern(
        &mut self,
        _patterns: &[Term],
        patterns_rec: Vec<WithPattern>,
    ) -> Res<PatternAttrs> {
        Ok(PatternAttrs {
            patterns: vec![to_term_vec(patterns_rec)],
            #[cfg(feature = "no-pattern")]
            no_patterns: vec![],
        })
    }

    #[cfg(feature = "no-pattern")]
    fn on_attribute_no_pattern(
        &mut self,
        _pattern: &Term,
        pattern_rec: WithPattern,
    ) -> Res<PatternAttrs> {
        Ok(PatternAttrs {
            no_patterns: vec![pattern_rec.term],
            ..Default::default()
        })
    }

    fn on_eq(
        &mut self,
        _current: &Term,
        _a: &Term,
        _b: &Term,
        a_rec: WithPattern,
        b_rec: WithPattern,
    ) -> Res<WithPattern> {
        Ok(self
            .tm
            .mk_term(Kind::Equal, &[a_rec.into(), b_rec.into()])
            .res()?
            .into())
    }

    fn on_distinct(
        &mut self,
        _current: &Term,
        _ts: &[Term],
        ts_rec: Vec<WithPattern>,
    ) -> Res<WithPattern> {
        Ok(self
            .tm
            .mk_term(Kind::Distinct, &to_term_vec(ts_rec))
            .res()?
            .into())
    }

    fn on_and(
        &mut self,
        _current: &Term,
        _ts: &[Term],
        ts_rec: Vec<WithPattern>,
    ) -> Res<WithPattern> {
        let mut ts = to_term_vec(ts_rec);
        // `(and b)` is `b`: cvc5 refuses an AND with fewer than two children
        if ts.len() == 1 {
            return Ok(ts.pop().unwrap().into());
        }
        Ok(self.tm.mk_term(Kind::And, &ts).res()?.into())
    }

    fn on_or(
        &mut self,
        _current: &Term,
        _ts: &[Term],
        ts_rec: Vec<WithPattern>,
    ) -> Res<WithPattern> {
        let mut ts = to_term_vec(ts_rec);
        // `(or b)` is `b`: cvc5 refuses an OR with fewer than two children
        if ts.len() == 1 {
            return Ok(ts.pop().unwrap().into());
        }
        Ok(self.tm.mk_term(Kind::Or, &ts).res()?.into())
    }

    fn on_xor(
        &mut self,
        _current: &Term,
        _ts: &[Term],
        ts_rec: Vec<WithPattern>,
    ) -> Res<WithPattern> {
        Ok(self
            .tm
            .mk_term(Kind::Xor, &to_term_vec(ts_rec))
            .res()?
            .into())
    }

    fn on_not(&mut self, _current: &Term, _t: &Term, t_rec: WithPattern) -> Res<WithPattern> {
        Ok(self.tm.mk_term(Kind::Not, &[t_rec.into()]).res()?.into())
    }

    fn on_implies(
        &mut self,
        _current: &Term,
        _ts: &[Term],
        _t: &Term,
        ts_rec: Vec<WithPattern>,
        t_rec: WithPattern,
    ) -> Res<WithPattern> {
        let mut all = ts_rec;
        all.push(t_rec);
        Ok(self
            .tm
            .mk_term(Kind::Implies, &to_term_vec(all))
            .res()?
            .into())
    }

    fn on_ite(
        &mut self,
        _current: &Term,
        _b: &Term,
        _t: &Term,
        _e: &Term,
        b_rec: WithPattern,
        t_rec: WithPattern,
        e_rec: WithPattern,
    ) -> Res<WithPattern> {
        Ok(self
            .tm
            .mk_term(Kind::Ite, &[b_rec.into(), t_rec.into(), e_rec.into()])
            .res()?
            .into())
    }
}

impl<'tm, Ctx, D: Dialect> TypedTermRecursor for Cvc5Env<'tm, Ctx, D> {}

impl<T, Env, E> ConvertToCvc5<Env> for [T]
where
    T: ConvertToCvc5<Env, Output = E>,
{
    type Output = Vec<E>;

    fn to_cvc5(&self, env: &mut Env) -> Res<Self::Output> {
        self.iter().map(|t| t.to_cvc5(env)).collect()
    }
}

/// Test whether a cvc5 term is a constant, as the base value of a constant array must be
#[cfg(feature = "const-array")]
fn is_const(t: &CTerm) -> bool {
    is_const_of(t.clone())
}

/// The body of [`is_const`], which owns the child it descends into rather than borrowing one built
/// at the call site. The arguments are walked by an explicit loop rather than `all`, since the macro
/// cannot see a call inside a closure.
#[cfg(feature = "const-array")]
#[stack_safe]
fn is_const_of(t: CTerm) -> bool {
    // Built-in value types
    if t.is_boolean_value()
        || t.is_integer_value()
        || t.is_real_value()
        || t.is_string_value()
        || t.is_bv_value()
        || t.is_const_array()
        || t.is_ff_value()
        || t.is_uninterpreted_sort_value()
        || t.is_fp_value()
        || t.is_tuple_value()
        || t.is_sequence_value()
    {
        return true;
    }
    // Datatype constructor with all-const args
    if t.kind() != Kind::ApplyConstructor {
        return false;
    }
    let arity = t.num_children();
    let mut i = 0usize;
    while i < arity {
        // `i` is in range, so cvc5 does not fail here
        let c = match t.child(i) {
            Ok(c) => c,
            Err(_) => return false,
        };
        if !is_const_of(c) {
            return false;
        }
        i += 1;
    }
    true
}

impl<'tm, Ctx, D: Dialect> Cvc5Env<'tm, Ctx, D> {
    fn translate_constant(&mut self, c: &Constant, s: &Sort) -> Res<WithPattern> {
        use alg::Constant::*;
        match c {
            Bool(true) => Ok(self.tm.mk_true().into()),
            Bool(false) => Ok(self.tm.mk_false().into()),
            Numeral(n) => {
                if s.is_real() {
                    Ok(self.tm.mk_real_from_str(&n.to_string()).res()?.into())
                } else {
                    Ok(self.tm.mk_integer_from_str(&n.to_string()).res()?.into())
                }
            }
            Decimal(d) => Ok(self.tm.mk_real_from_str(&d.to_string()).res()?.into()),
            String(s) => Ok(self
                .tm
                .mk_string(&crate::cvc5_common::string_literal(s)?, true)
                .into()),
            Binary(bytes, len) => {
                let bits = binary_to_string(bytes, *len);
                let w: u32 = (*len)
                    .try_into()
                    .map_err(|_| format!("binary literal width too large: {len}"))?;
                Ok(self.tm.mk_bv_from_str(w, &bits, 2).res()?.into())
            }
            Hexadecimal(bytes, len) => {
                let hex = hex_to_string(bytes, *len);
                let w: u32 = len
                    .checked_mul(4)
                    .and_then(|n| n.try_into().ok())
                    .ok_or_else(|| format!("hex literal width too large: {len}"))?;
                Ok(self.tm.mk_bv_from_str(w, &hex, 16).res()?.into())
            }
        }
    }

    /// Build `(kind head args...)`.
    fn mk_applied(&mut self, kind: Kind, head: CTerm, mut args: Vec<CTerm>) -> Res<WithPattern> {
        args.insert(0, head);
        Ok(self.tm.mk_term(kind, &args).res()?.into())
    }

    /// Look up a constructor by name in the datatype behind `sort`, returning its
    /// instantiated term if the datatype is parametric. Returns `None` when the sort
    /// is not in the sort table, the datatype is not parametric, or no constructor matches.
    fn resolve_parametric_ctor(&mut self, name: &str, sort: &Sort) -> Res<Option<CTerm>> {
        if let alg::Sort::App(id, _) = sort.repr()
            && let Some(base_sort) = self.sort.get(&id.symbol).cloned()
        {
            let dt = base_sort.datatype().res()?;
            if dt.is_parametric() {
                let crs = sort.to_cvc5(self)?;
                for i in 0..dt.num_constructors() {
                    let ctor = dt.constructor(i).res()?;
                    if ctor.name() == name {
                        return Ok(Some(ctor.instantiated_term(crs).res()?));
                    }
                }
            }
        }
        Ok(None)
    }

    fn translate_global(&mut self, qid: &QualifiedIdentifier, sort: &Sort) -> Res<WithPattern> {
        use alg::IdentifierKind::*;
        let name = qid.id_str();
        match qid.get_kind() {
            Some(Char(hex, _)) => Ok(self
                .tm
                .mk_string(
                    &String::from_utf8(hex).map_err(|err| {
                        format!("symbol {qid} cannot be converted to a String: {err}")
                    })?,
                    false,
                )
                .into()),
            // Sort-ascribed nullary set constants: (as set.empty (Set X)) and
            // (as set.universe (Set X)) need the instantiated set sort to build
            // the corresponding cvc5 constants.
            #[cfg(feature = "finite-set")]
            Some(SetEmpty) => {
                let cs = sort.to_cvc5(self)?;
                Ok(self.tm.mk_empty_set(cs).res()?.into())
            }
            #[cfg(feature = "finite-set")]
            Some(SetUniverse) => {
                let cs = sort.to_cvc5(self)?;
                Ok(self.tm.mk_universe_set(cs).res()?.into())
            }
            Some(ref ik) if let Some(k) = ident_kind_to_cvc5(ik) => {
                Ok(self.tm.mk_term(k, &[]).res()?.into())
            }
            _ => {
                // For sort-ascribed parametric constructors like (as nil (List Int)),
                // resolve via the instantiated sort using instantiated_term
                let t = self
                    .globals
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("unknown global symbol: {name}"))?;
                let is_ctor = t.sort().is_dt_constructor();
                if is_ctor {
                    if let Some(ct) = self.resolve_parametric_ctor(name.as_str(), sort)? {
                        Ok(self.tm.mk_term(Kind::ApplyConstructor, &[ct]).res()?.into())
                    } else {
                        Ok(self.tm.mk_term(Kind::ApplyConstructor, &[t]).res()?.into())
                    }
                } else {
                    Ok(t.into())
                }
            }
        }
    }

    /// The cvc5 variable that binds local `id` at `sort`, made on first use: see `binder_vars`.
    fn binder_var(&mut self, id: LocalId, name: &str, sort: CSort) -> Res<CTerm> {
        let key = (id, sort);
        if let Some(v) = self.binder_vars.get(&key) {
            return Ok(v.clone());
        }
        let v = self.tm.mk_var(key.1.clone(), name).res()?;
        self.binder_vars.insert(key, v.clone());
        Ok(v)
    }

    /// Translate sorted variable bindings into cvc5 bound variables, inserting them into `locals`.
    fn bind_vars(&mut self, vars: &[VarBinding<Str, Sort>]) -> Res<()> {
        let mut bound = Vec::with_capacity(vars.len());
        for v in vars {
            let cs = v.2.to_cvc5(self)?;
            let bv = self.binder_var(v.1, &v.0, cs)?;
            self.locals.insert(v.1, bv.clone().into());
            bound.push(bv);
        }
        self.scope_stack.push(bound);
        Ok(())
    }

    /// Remove variable bindings from `locals`.
    fn unbind_vars<T, F>(&mut self, vars: &[T], f: F) -> Res<Vec<CTerm>>
    where
        F: Fn(&T) -> &LocalId,
    {
        for v in vars {
            self.locals.remove(f(v));
        }
        self.scope_stack
            .pop()
            .ok_or_else(|| "invariance violation: scope management failure".into())
    }

    fn translate_quantifier_body(
        &mut self,
        kind: Kind,
        bound: Vec<CTerm>,
        t_rec: WithPattern,
    ) -> Res<WithPattern> {
        let bvl = self.tm.mk_term(Kind::VariableList, &bound).res()?;

        // Peel off annotations from the body to extract :pattern triggers
        let cbody = t_rec.term;

        // Build INST_PATTERN_LIST from :pattern (and :no-pattern) annotations.
        // The list holds INST_PATTERN entries and, for anti-triggers,
        // INST_NO_PATTERN entries.
        // `mut` is used only under `no-pattern` (to push INST_NO_PATTERN entries).
        let mut pats: Vec<CTerm> = Vec::with_capacity(t_rec.patterns.len());
        for ts in &t_rec.patterns {
            // An empty `:pattern ()` group carries no trigger; cvc5 rejects an empty INST_PATTERN.
            if !ts.is_empty() {
                pats.push(self.tm.mk_term(Kind::InstPattern, ts).res()?);
            }
        }
        #[cfg(feature = "no-pattern")]
        for t in &t_rec.no_patterns {
            pats.push(
                self.tm
                    .mk_term(Kind::InstNoPattern, std::slice::from_ref(t))
                    .res()?,
            );
        }
        if !pats.is_empty() {
            let plist = self.tm.mk_term(Kind::InstPatternList, &pats).res()?;
            return Ok(self.tm.mk_term(kind, &[bvl, cbody, plist]).res()?.into());
        }
        Ok(self.tm.mk_term(kind, &[bvl, cbody]).res()?.into())
    }

    // only the const-array branch below mutates `cargs`
    #[cfg_attr(not(feature = "const-array"), allow(unused_mut))]
    fn translate_app(
        &mut self,
        qid: &QualifiedIdentifier,
        mut cargs: Vec<CTerm>,
        rs: &Sort,
    ) -> Res<WithPattern> {
        let id = &qid.0;
        let kind = id.get_kind();
        // Handle unary minus: (- x) → NEG
        if let Some(IdentifierKind::Sub) = kind
            && cargs.len() == 1
        {
            return Ok(self.tm.mk_term(Kind::Neg, &cargs).res()?.into());
        }
        // Handle const array: ((as const (Array X Y)) v) → ConstArray
        #[cfg(feature = "const-array")]
        if let Some(IdentifierKind::Const) = kind
            && cargs.len() == 1
        {
            let arr_sort = rs.to_cvc5(self)?;
            let arg = cargs.remove(0);
            //
            if is_const(&arg) {
                return Ok(self.tm.mk_const_array(arr_sort, arg).res()?.into());
            } else {
                return Err(format!(
                    "cvc5 kind ConstArray only accepts a constant value but {arg} is given!"
                ));
            }
        }
        if let Some(kind) = kind.as_ref().and_then(ident_kind_to_cvc5) {
            return Ok(self.tm.mk_term(kind, &cargs).res()?.into());
        }
        if let Some(ref ik) = kind {
            return self.translate_indexed_app(ik, cargs);
        }
        let name = &id.symbol;
        if let Some(f) = self.globals.get(name).cloned() {
            let fs = f.sort();
            if fs.is_dt_constructor() {
                if let Some(ct) = self.resolve_parametric_ctor(name.as_str(), rs)? {
                    self.mk_applied(Kind::ApplyConstructor, ct, cargs)
                } else {
                    self.mk_applied(Kind::ApplyConstructor, f, cargs)
                }
            } else if fs.is_dt_selector() {
                self.mk_applied(Kind::ApplySelector, f, cargs)
            } else if fs.is_dt_tester() {
                self.mk_applied(Kind::ApplyTester, f, cargs)
            } else {
                self.mk_applied(Kind::ApplyUf, f, cargs)
            }
        } else {
            Err(format!("unknown function: {name}"))
        }
    }

    fn translate_indexed_app(
        &mut self,
        ik: &IdentifierKind,
        cargs: Vec<CTerm>,
    ) -> Res<WithPattern> {
        use alg::IdentifierKind::*;
        let mk = |tm: &mut TermManager, kind, indices: &[u32]| -> Res<WithPattern> {
            let op = tm.mk_op(kind, indices).res()?;
            Ok(tm.mk_term_from_op(op, &cargs).res()?.into())
        };
        let to_u32 = |n: &dashu::integer::UBig| -> Res<u32> {
            n.try_into().map_err(|_| format!("index too large: {n}"))
        };
        match ik {
            Extract(hi, lo) => mk(self.tm, Kind::BitvectorExtract, &[to_u32(hi)?, to_u32(lo)?]),
            Repeat(n) => mk(self.tm, Kind::BitvectorRepeat, &[to_u32(n)?]),
            ZeroExtend(n) => mk(self.tm, Kind::BitvectorZeroExtend, &[to_u32(n)?]),
            SignExtend(n) => mk(self.tm, Kind::BitvectorSignExtend, &[to_u32(n)?]),
            RotateLeft(n) => mk(self.tm, Kind::BitvectorRotateLeft, &[to_u32(n)?]),
            RotateRight(n) => mk(self.tm, Kind::BitvectorRotateRight, &[to_u32(n)?]),
            IntToBv(n) | Int2Bv(n) | Nat2Bv(n) => mk(self.tm, Kind::IntToBitvector, &[to_u32(n)?]),
            Divisible(n) => mk(self.tm, Kind::Divisible, &[to_u32(n)?]),
            RePower(n) => mk(self.tm, Kind::RegexpRepeat, &[to_u32(n)?]),
            ReLoop(lo, hi) => mk(self.tm, Kind::RegexpLoop, &[to_u32(lo)?, to_u32(hi)?]),
            Is(cname) => {
                // Resolve tester via the argument's sort (works for both mono and parametric)
                if let Some(arg) = cargs.first() {
                    let dt = arg.sort().datatype().res()?;
                    for i in 0..dt.num_constructors() {
                        let ctor = dt.constructor(i).res()?;
                        if ctor.name() == cname.inner().as_str() {
                            return self.mk_applied(Kind::ApplyTester, ctor.tester_term(), cargs);
                        }
                    }
                }
                Err(format!("unknown tester: (_ is {})", cname.inner()))
            }
            _ => Err(format!("unsupported indexed operator: {:?}", ik)),
        }
    }
}

// ── Command translation ──────────────────────────────────────
impl<'p, 'tm, Ctx, D: Dialect> ConvertToCvc5<Cvc5EnvSolver<'p, 'tm, Ctx, D>> for Command
where
    Ctx: HasMutRef<Context<D>>,
{
    type Output = CommandResult;

    fn to_cvc5(&self, es: &mut Cvc5EnvSolver<'p, 'tm, Ctx, D>) -> Res<Self::Output> {
        use alg::Command as AC;
        let env = &mut *es.env;
        let solver = &mut *es.solver;
        match self.inner().repr() {
            AC::SetLogic(l) => {
                solver.set_logic(l).res()?;
                Ok(CommandResult::None)
            }
            AC::SetInfo(attr) => {
                if let Attribute::Symbol(kw, val) = attr {
                    solver.set_info(kw.symbol_of(), val).res()?;
                } else if let Attribute::Constant(kw, Constant::String(s)) = attr {
                    solver.set_info(kw.symbol_of(), s).res()?;
                }
                Ok(CommandResult::None)
            }
            AC::SetOption(attr) => {
                if let Attribute::Constant(Keyword::GlobalDeclarations, Constant::Bool(global)) =
                    attr
                {
                    env.global_declarations = *global;
                }
                if let Attribute::Symbol(kw, val) = attr {
                    solver.set_option(kw.symbol_of(), val).res()?;
                } else if let Attribute::Constant(kw, c) = attr {
                    solver.set_option(kw.symbol_of(), &c.to_string()).res()?;
                }
                Ok(CommandResult::None)
            }
            AC::DeclareConst(name, sort) => {
                let cs = sort.to_cvc5(env)?;
                let ct = env.tm.mk_const(cs, name).res()?;
                env.declare_global(name.clone(), ct);
                Ok(CommandResult::None)
            }
            AC::DeclareFun(name, inp, out) => {
                let co = out.to_cvc5(env)?;
                if inp.is_empty() {
                    let ct = env.tm.mk_const(co, name).res()?;
                    env.declare_global(name.clone(), ct);
                } else {
                    let ci = inp.to_cvc5(env)?;
                    let fs = env.tm.mk_fun_sort(&ci, co).res()?;
                    let ct = env.tm.mk_const(fs, name).res()?;
                    env.declare_global(name.clone(), ct);
                }
                Ok(CommandResult::None)
            }
            AC::DeclareSort(name, arity) => {
                let cs = if *arity == 0 {
                    env.tm.mk_uninterpreted_sort(name)
                } else {
                    env.tm
                        .mk_uninterpreted_sort_constructor_sort(*arity, name)
                        .res()?
                };
                env.declare_sort(name.clone(), cs);
                Ok(CommandResult::None)
            }
            AC::DefineSort(..) => {
                // we don't need to do anything. typechecking will unfold all defined sorts
                Ok(CommandResult::None)
            }
            AC::DefineConst(name, _sort, body) => {
                let cbody = body.to_cvc5(env)?;
                env.declare_global(name.clone(), cbody);
                Ok(CommandResult::None)
            }
            AC::DefineFun(fd) => es.translate_define_fun(fd, false),
            AC::DefineFunRec(fd) => es.translate_define_fun(fd, true),
            AC::DefineFunsRec(fds) => es.translate_define_funs_rec(fds),
            AC::DeclareDatatype(name, dec) => es.translate_declare_datatypes(&[alg::DatatypeDef {
                name: name.clone(),
                dec: dec.clone(),
            }]),
            AC::DeclareDatatypes(defs) => es.translate_declare_datatypes(defs),
            AC::Assert(t) => {
                // Peel outermost :named annotations
                let mut names = Vec::new();
                let mut cur = t;
                while let ATerm::Annotated(inner, attrs) = cur.repr() {
                    for attr in attrs {
                        if let Attribute::Named(name) = attr {
                            names.push(name.clone());
                        }
                    }
                    cur = inner;
                }
                let ct = cur.to_cvc5(env)?;
                for name in names {
                    env.declare_global(name.clone(), ct.clone());
                    env.declare_label(ct.clone(), name);
                }
                solver.assert_formula(ct).res()?;
                Ok(CommandResult::None)
            }
            AC::CheckSat => {
                let r = solver.check_sat().res()?;
                Ok(CommandResult::CheckSat(r))
            }
            AC::CheckSatAssuming(terms) => {
                let cts = terms.to_cvc5(env)?;
                let r = solver.check_sat_assuming(&cts).res()?;
                Ok(CommandResult::CheckSat(r))
            }
            AC::GetValue(terms) => {
                let cts = terms.to_cvc5(env)?;
                let vals = solver.get_values(&cts).res()?;
                let ts: Vec<Term> = vals.as_slice().conv_from_cvc5(env)?;
                Ok(CommandResult::GetValue(ts))
            }
            AC::GetModel => {
                let sorts = env
                    .sort
                    .values()
                    .filter(|s| s.is_uninterpreted_sort())
                    .cloned()
                    .chain(
                        env.sort_cache
                            .right_values()
                            .filter(|s| s.is_uninterpreted_sort())
                            .cloned(),
                    )
                    .collect::<Vec<CSort>>();
                let consts = env
                    .globals
                    .values()
                    .filter(|t| t.kind() == Kind::Constant)
                    .cloned()
                    .collect::<Vec<CTerm>>();

                let m = solver.get_model(&sorts, &consts).res()?;
                Ok(CommandResult::GetModel(m))
            }
            AC::GetAssertions => {
                let cts = solver.get_assertions();
                let ts = env.conv_terms_with_names(&cts)?;
                Ok(CommandResult::Terms(ts))
            }
            AC::GetUnsatCore => {
                let cts = solver.get_unsat_core().res()?;
                let ts = env.conv_terms_with_names(&cts)?;
                Ok(CommandResult::Terms(ts))
            }
            AC::GetUnsatAssumptions => {
                let cts = solver.get_unsat_assumptions().res()?;
                let ts = env.conv_terms_with_names(&cts)?;
                Ok(CommandResult::Terms(ts))
            }
            AC::GetInfo(kw) => {
                let s = solver.get_info(kw.symbol_of()).res()?;
                Ok(CommandResult::Info(s))
            }
            AC::GetOption(kw) => {
                let s = solver.get_option(kw.symbol_of()).res()?;
                Ok(CommandResult::Info(s))
            }
            AC::Push(n) => {
                let lvl = u32::try_from(n).map_err(|_| format!("cannot push {n} levels!"))?;
                // the solver first: if it fails, the environment keeps its levels
                solver.push(lvl).res()?;
                env.push_levels(lvl as usize);
                Ok(CommandResult::None)
            }
            AC::Pop(n) => {
                let lvl = u32::try_from(n).map_err(|_| format!("cannot pop {n} levels!"))?;
                env.pop_levels(lvl as usize)?;
                solver.pop(lvl).res()?;
                Ok(CommandResult::None)
            }
            AC::Reset => Err(
                "reset is not supported: cvc5 cannot reset a solver in place; call \
                 `Cvc5Env::reset_env` and continue with a fresh solver instead"
                    .into(),
            ),
            AC::ResetAssertions => {
                env.reset_assertion_stack();
                solver.reset_assertions();
                Ok(CommandResult::None)
            }
            AC::Echo(_) | AC::Exit | AC::GetAssignment => Ok(CommandResult::None),
            AC::GetProof => {
                let proofs = solver.get_proof(ProofComponent::Full).res()?;
                Ok(CommandResult::GetProof(proofs))
            }
        }
    }
}

// ── Command helper methods ───────────────────────────────────
impl<'p, 'tm, Ctx, D: Dialect> Cvc5EnvSolver<'p, 'tm, Ctx, D>
where
    Ctx: HasMutRef<Context<D>>,
{
    fn translate_define_fun(
        &mut self,
        fd: &alg::FunctionDef<Str, Sort, Term>,
        recursive: bool,
    ) -> Res<CommandResult> {
        let env = &mut *self.env;
        let out = fd.out_sort.to_cvc5(env)?;
        env.bind_vars(&fd.vars)?;
        let body = fd.body.to_cvc5(env);
        let vars = env.unbind_vars(&fd.vars, |v| &v.1)?;
        let body = body?;
        let ct = if recursive {
            self.solver
                .define_fun_rec(&fd.name, &vars, out, body, true)
                .res()?
        } else {
            self.solver
                .define_fun(&fd.name, &vars, out, body, true)
                .res()?
        };
        self.env.declare_global(fd.name.clone(), ct);
        Ok(CommandResult::None)
    }

    fn translate_define_funs_rec(
        &mut self,
        fds: &[alg::FunctionDef<Str, Sort, Term>],
    ) -> Res<CommandResult> {
        let env = &mut *self.env;
        // First pass: declare all function constants so they can reference each other
        let mut funs = Vec::with_capacity(fds.len());
        let mut out_sorts = Vec::with_capacity(fds.len());
        for fd in fds {
            let mut inp = Vec::with_capacity(fd.vars.len());
            for v in &fd.vars {
                inp.push(v.2.to_cvc5(env)?);
            }
            let out = fd.out_sort.to_cvc5(env)?;
            out_sorts.push(out.clone());
            let fs = if inp.is_empty() {
                out.clone()
            } else {
                env.tm.mk_fun_sort(&inp, out).res()?
            };
            let ct = env.tm.mk_const(fs, &fd.name).res()?;
            env.declare_global(fd.name.clone(), ct.clone());
            funs.push(ct);
        }
        // Second pass: translate bodies
        let mut all_vars = Vec::with_capacity(fds.len());
        let mut bodies = Vec::with_capacity(fds.len());
        for fd in fds {
            env.bind_vars(&fd.vars)?;
            let body = fd.body.to_cvc5(env);
            let vars = env.unbind_vars(&fd.vars, |v| &v.1)?;
            all_vars.push(vars);
            bodies.push(body?);
        }
        let var_refs: Vec<&[CTerm]> = all_vars.iter().map(|v| v.as_slice()).collect();
        self.solver
            .define_funs_rec(&funs, &var_refs, &bodies, true)
            .res()?;
        Ok(CommandResult::None)
    }

    fn translate_declare_datatypes(
        &mut self,
        defs: &[alg::DatatypeDef<Str, Sort>],
    ) -> Res<CommandResult> {
        let env = &mut *self.env;
        // the datatypes being declared, as placeholders so that they can refer to themselves and to
        // each other; the cache entries translated against them are evicted with them
        let level = env.sort.level();
        let cache_level = env.sort_cache.level();
        env.sort.push(1);
        env.sort_cache.push(1);
        for def in defs {
            let arity = def.dec.params.len();
            let us = env.tm.mk_unresolved_dt_sort(&def.name, arity);
            env.sort.insert(def.name.clone(), us);
        }
        let result = Self::build_dt_decls(env, defs);
        // and the parameter scopes an error left behind
        env.sort_cache.pop(env.sort_cache.level() - cache_level);
        env.sort.pop(env.sort.level() - level);
        let decls = result?;
        if decls.len() == 1 {
            let cs = env.tm.mk_dt_sort(&decls[0]).res()?;
            env.declare_sort(defs[0].name.clone(), cs.clone());
            Self::register_dt_functions(env, cs, &defs[0].dec)?;
        } else {
            let sorts = env.tm.mk_dt_sorts(&decls).res()?;
            for (def, cs) in defs.iter().zip(sorts) {
                env.declare_sort(def.name.clone(), cs.clone());
                Self::register_dt_functions(env, cs, &def.dec)?;
            }
        }
        Ok(CommandResult::None)
    }

    fn build_dt_decls(
        env: &mut Cvc5Env<'tm, Ctx, D>,
        defs: &[alg::DatatypeDef<Str, Sort>],
    ) -> Res<Vec<cvc5_14::DatatypeDecl>> {
        let mut decls = Vec::with_capacity(defs.len());
        for def in defs {
            let params = &def.dec.params;
            let cvc5_params: Vec<CSort> = params.iter().map(|p| env.tm.mk_param_sort(p)).collect();
            // the sorts translated against this datatype's parameters leave the cache with them, so
            // that a parameter of the same name in another datatype of the group is not taken for
            // one of these
            env.sort.push(1);
            env.sort_cache.push(1);
            for (p, cs) in params.iter().zip(&cvc5_params) {
                env.sort.insert(p.clone(), cs.clone());
            }
            let mut dt_decl = if cvc5_params.is_empty() {
                env.tm.mk_dt_decl(&def.name, false)
            } else {
                env.tm
                    .mk_dt_decl_with_params(&def.name, &cvc5_params, false)
                    .res()?
            };
            for ctor in &def.dec.constructors {
                let mut ctor_decl = env.tm.mk_dt_cons_decl(&ctor.ctor);
                for sel in &ctor.args {
                    let ss = sel.2.to_cvc5(env)?;
                    ctor_decl.add_selector(&sel.0, ss).res()?;
                }
                dt_decl.add_constructor(&ctor_decl).res()?;
            }
            env.sort_cache.pop(1);
            env.sort.pop(1);
            decls.push(dt_decl);
        }
        Ok(decls)
    }

    fn register_dt_functions(
        env: &mut Cvc5Env<'tm, Ctx, D>,
        sort: CSort,
        dec: &DatatypeDec,
    ) -> Res<()> {
        let dt = sort.datatype().res()?;
        for (i, ctor_dec) in dec.constructors.iter().enumerate() {
            let ctor = dt.constructor(i).res()?;
            env.declare_global(ctor_dec.ctor.clone(), ctor.term());
            // `is-X`, with `is-x-tester`
            #[cfg(feature = "is-x-tester")]
            {
                let tester = ctor.tester_term();
                let sym = env
                    .ctx
                    .ref_mut()
                    .allocate_symbol(&format!("is-{}", ctor.name()));
                env.declare_global(sym, tester);
            }
            for (j, sel_dec) in ctor_dec.args.iter().enumerate() {
                let sel = ctor.selector(j).res()?;
                env.declare_global(sel_dec.0.clone(), sel.term());
            }
        }
        Ok(())
    }
}
