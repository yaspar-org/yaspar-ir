// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The global context and builder context types for constructing well-formed SMTLib objects.
//!
//! The central type is [`Context`], which tracks the current logic, declared sorts, and the
//! symbol table. It implements [`CheckedApi`] and [`ScopedSortApi`] for building terms and sorts
//! with automatic well-formedness validation.
//!
//! Scoped constructs are built through *builder contexts* — temporary environments that extend
//! the parent with local bindings:
//!
//! | Builder | Created by | Finalized by | Purpose |
//! |---|---|---|---|
//! | [`QuantifierContext`] | `build_quantifier()` | `typed_forall()` / `typed_exists()` | `forall` / `exists` |
//! | [`LetContext`] | `build_let(bindings)` | `typed_let(body)` | `let` bindings |
//! | [`MatchContext`] | `build_matching(scrutinee)` | `typed_matching()` | `match` expressions |
//! | [`FunctionContext`] | `build_fun()` / `build_fun_out_sort()` | `typed_define_fun(body)` | `define-fun` |
//! | [`RecFunsContext`] | `build_rec_funs(sigs)` | `typed_define_funs_rec()` | `define-fun-rec` / `define-funs-rec` |
//! | [`DatatypeContext`] | `build_datatypes(names)` | `typed_declare_datatypes()` | `declare-datatype(s)` |
//! | [`DefSortContext`] | `build_sort_alias(name, params)` | `typed_define_sort(sort)` | `define-sort` |

mod bindings;
mod checked;
mod dialect;
mod ds;
mod dt;
mod fun;
mod init;
mod local;
mod matching;
mod named;
mod quantifier;
mod recs;
mod stack;
pub mod utils;

#[cfg(feature = "implicant-generation")]
use crate::ast::implicant::{ImplicantEnumerator, ImplicantIterator};
use crate::containers::{LocEnv, sanitize_bindings, valid_symbol_char};
pub use crate::raw::alg::{
    Command as ACommand, Constant as AConstant, Index as AIndex, Sort as ASort,
    SortDef as ASortDef, StrQuote, SymbolQuote, Term as ATerm,
};
pub use crate::raw::instance::*;
use crate::raw::tc::{TC, TCEnv, TCEnvGen, TCLocal, no_reglan};
pub(crate) use checked::TermContext;
pub use checked::{CheckedApi, ScopedSortApi};
pub(crate) use dialect::HasDialect;
use lazy_static::lazy_static;
#[cfg(feature = "cache")]
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::fmt::{Debug, Formatter};
use std::marker::PhantomData;
use yaspar::tokens::Command as CommandName;

#[cfg(feature = "cnf")]
use crate::ast::cnf::{CNFCache, CNFEnv};
#[cfg(feature = "cnf")]
pub use crate::ast::cnf::{CNFConversion, partition_nnfs};
pub use crate::ast::ctx::dialect::{AtsLib, DefaultDialect, Dialect, IsAtsLib, IsSmtLib, SmtLib};
use crate::statics::{AND, BITVEC, BV_RE, DISTINCT, EQ, IMPLIES, IS, ITE, NOT, OR, XOR};
use crate::traits::AllocatableString;
pub use crate::traits::Contains;
pub use crate::traits::Repr;
pub use bindings::*;
pub use ds::*;
pub use dt::*;
pub use fun::*;
pub use matching::*;
pub use quantifier::*;
pub use recs::*;
#[cfg(feature = "cnf")]
use sat_interface::Formula;
#[cfg(feature = "implicant-generation")]
use sat_interface::SatSolver;
pub(crate) use stack::{ContextFrame, ContextStack};

// See: https://smt-lib.org/logics.shtml and https://zenodo.org/records/15493090
lazy_static! {
    static ref LOGICS: HashMap<&'static str, HashSet<Theory>> = {
        #[allow(unused_mut)]
        let mut m = HashMap::from([
            ("IDL", HashSet::from([Theory::Quantifiers, Theory::Ints])),
            ("LIA", HashSet::from([Theory::Quantifiers, Theory::Ints])),
            ("LRA", HashSet::from([Theory::Quantifiers, Theory::Reals])),
            ("LIRA", HashSet::from([Theory::Quantifiers, Theory::RealInts])),
            ("NIA", HashSet::from([Theory::Quantifiers, Theory::Ints])),
            ("NRA", HashSet::from([Theory::Quantifiers, Theory::Reals])),
            ("NIRA", HashSet::from([Theory::Quantifiers, Theory::RealInts])),
            (
                "AUFLIA",
                HashSet::from([Theory::Quantifiers, Theory::Ints, Theory::ArrayEx])
            ),
            (
                "AUFLIRA",
                HashSet::from([Theory::Quantifiers, Theory::RealInts, Theory::ArrayEx])
            ),
            (
                "AUFNIRA",
                HashSet::from([Theory::Quantifiers, Theory::RealInts, Theory::ArrayEx])
            ),
            // Note: there are no SMT Comp benchmarks as of 2025 for AUFLRA, AUFNRA
            ("QF_BV", HashSet::from([Theory::Bitvectors])),
            ("QF_IDL", HashSet::from([Theory::Ints])),
            ("QF_LIA", HashSet::from([Theory::Ints])),
            ("QF_LRA", HashSet::from([Theory::Reals])),
            ("QF_LIRA", HashSet::from([Theory::RealInts])),
            ("QF_NIA", HashSet::from([Theory::Ints])),
            ("QF_NRA", HashSet::from([Theory::Reals])),
            ("QF_NIRA", HashSet::from([Theory::RealInts])),
            ("QF_RDL", HashSet::from([Theory::Reals])),
            ("QF_UF", HashSet::from([])),
            ("QF_UFIDL", HashSet::from([Theory::Ints])),
            ("QF_UFLIA", HashSet::from([Theory::Ints])),
            ("QF_UFLRA", HashSet::from([Theory::Reals])),
            ("QF_UFNRA", HashSet::from([Theory::Reals])),
            ("QF_S", HashSet::from([Theory::Strings])),
            ("QF_SLIA", HashSet::from([Theory::Ints, Theory::Strings])),
            ("QF_SNIA", HashSet::from([Theory::Ints, Theory::Strings])),
            ("QF_AUFLIA", HashSet::from([Theory::Ints, Theory::ArrayEx])),
            ("QF_AX", HashSet::from([Theory::ArrayEx])),
            ("UFLRA", HashSet::from([Theory::Quantifiers, Theory::Reals])),
            ("UFNIA", HashSet::from([Theory::Quantifiers, Theory::Ints])),
            ("UFLIA", HashSet::from([Theory::Quantifiers, Theory::Ints])),
            (
                "UFDTLIA",
                HashSet::from([Theory::Quantifiers, Theory::Ints, Theory::Datatypes])
            ),
            (
                "UFDTNIA",
                HashSet::from([Theory::Quantifiers, Theory::Ints, Theory::Datatypes])
            ),
            (
                "UFBVDTLIA",
                HashSet::from([Theory::Quantifiers, Theory::Ints, Theory::Bitvectors, Theory::Datatypes])
            ),
            (
                "UFBVDTNIA",
                HashSet::from([Theory::Quantifiers, Theory::Ints, Theory::Bitvectors, Theory::Datatypes])
            ),
            (
                "ALL",
                HashSet::from([
                    Theory::Quantifiers,
                    Theory::RealInts,
                    Theory::Strings,
                    Theory::ArrayEx,
                    Theory::Bitvectors,
                    Theory::Datatypes,
                    #[cfg(feature = "finite-set")]
                    Theory::FiniteSets,
                ])
            ),
        ]);
        #[cfg(feature = "finite-set")]
        {
            m.insert("QF_FS", HashSet::from([Theory::Ints, Theory::FiniteSets]));
            m.insert("QF_UFFS", HashSet::from([Theory::Ints, Theory::FiniteSets]));
            m.insert("QF_LIAFS", HashSet::from([Theory::Ints, Theory::FiniteSets]));
            m.insert("QF_UFLIAFS", HashSet::from([Theory::Ints, Theory::FiniteSets]));
            m.insert("QF_BVFS", HashSet::from([Theory::Ints, Theory::Bitvectors, Theory::FiniteSets]));
        }
        m
    };
    pub(crate) static ref ALL_LOGICS: Vec<&'static str> = LOGICS.keys().cloned().collect();
    static ref EMP_SET: HashSet<Theory> = HashSet::from([]);
    static ref SPECIAL_SYMBOLS: HashSet<&'static str> = {
      let mut set = yaspar::tokens::SPECIAL_SYMBOLS.keys().cloned().collect::<HashSet<_>>();
        set.extend([AND, OR, XOR, NOT, ITE, IMPLIES, DISTINCT, EQ].iter());
        set
    };
}

#[cfg(feature = "cache")]
pub struct Caches {
    pub(crate) global_def_cache: HashMap<Str, FunctionDef>,
    /// Memoized [`Context::defined_symbols`], cleared by [`Context::touch_symbol_table`] whenever
    /// the symbol table is written to.
    ///
    /// Resolving this set costs a scan of the whole symbol table, so it is proportional to the
    /// number of *declared* symbols even when hardly any are defined. Recomputing it per call
    /// makes expanding the assertions of one script one at a time quadratic in script size.
    ///
    /// [`RefCell`] because [`Context::defined_symbols`] takes `&self`; the borrow never escapes
    /// that method, so it cannot be held across anything that would re-enter it.
    pub(crate) defined_symbols: RefCell<Option<HashSet<Str>>>,
    #[cfg(feature = "cnf")]
    pub cnf_cache: CNFCache,
}

/// Meta-data for a defined function
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FunctionMetaDefined {
    /// The dependent names if the function is defined recursively
    pub rec_deps: HashSet<Str>,
    /// The definition of the function
    pub def: FunctionDef,
}

/// The kinds of a function related to a datatype
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DatatypeFunction {
    Constructor,
    Selector,
    /// Tester in the following form,
    /// ```text
    /// (_ is X)
    /// ```
    Tester,
    /// Tester defined in terms of `(_ is X)`; typically it is `is-X`.
    TesterDefined(FunctionMetaDefined),
}

/// Meta-data for functions
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FunctionMeta {
    /// An opaque builtin function
    Opaque,
    /// An opaque declared function
    OpaqueDeclared,
    /// A defined function via define-fun, define-const, define-fun-rec or define-funs-rec
    Defined(FunctionMetaDefined),
    /// A generated function related to a datatype
    Datatype {
        /// The name of the datatype
        dt_name: Str,
        /// The kind of this function
        kind: DatatypeFunction,
    },
}

impl FunctionMeta {
    /// Returns true if this function is a builtin function (not user-declared or defined)
    pub fn is_builtin(&self) -> bool {
        *self == FunctionMeta::Opaque
    }

    /// Returns true if this function was declared or defined by the user
    pub fn is_from_user(&self) -> bool {
        matches!(
            self,
            FunctionMeta::OpaqueDeclared | FunctionMeta::Defined(_)
        )
    }
}

/// Read-only metadata about the current logic and its associated theories.
///
/// This is separated from [`ContextFrame`] so that it can be borrowed independently
/// of the mutable declaration state.
pub(crate) struct ContextMeta<D: Dialect = DefaultDialect> {
    /// The name of the active logic (e.g. `"QF_LIA"`, `"ALL"`), or `None` if unset.
    pub(crate) logic: Option<String>,
    /// The set of theories enabled by the current logic (e.g. `Ints`, `Reals`, `Datatypes`).
    pub(crate) theories: &'static HashSet<Theory>,
    /// The dialect, which is only a type: nothing of it is stored.
    pub(crate) dialect: PhantomData<D>,
}

/// The checks on a symbol about to be declared, which depend on the logic only.
impl<D: Dialect> ContextMeta<D> {
    pub(crate) fn check_sym_chars(&self, sym: &Str) -> Result<()> {
        if sym.inner().contains(|c| !valid_symbol_char(c)) {
            Err(format!(
                "Symbols can only contain printable chars and white spaces, but not `\\` or `|`: {sym}!"
            ))
        } else {
            Ok(())
        }
    }

    pub(crate) fn check_special_symbols(&self, sym: &Str) -> Result<()> {
        if SPECIAL_SYMBOLS.contains(sym.as_str()) {
            Err("Special symbols cannot be declared!".to_string())
        } else {
            Ok(())
        }
    }

    /// Symbols beginning with `@` or `.` are reserved for solver-generated names (§3.1). The check is
    /// on the unquoted name, since `|@x|` and `@x` are the same symbol.
    pub(crate) fn check_reserved_prefix(&self, sym: &Str) -> Result<()> {
        if sym.inner().starts_with(['@', '.']) {
            Err(format!(
                "Symbols beginning with `@` or `.` are reserved for solvers: {}!",
                sym.sym_quote()
            ))
        } else {
            Ok(())
        }
    }

    pub(crate) fn check_bv_sym(&self, sym: &Str) -> Result<()> {
        if self.theories.contains(&Theory::Bitvectors) && BV_RE.is_match(sym) {
            Err("Symbols of the form bvX cannot be declared!".to_string())
        } else {
            Ok(())
        }
    }

    fn check_is_sym(&self, sym: &Str) -> Result<()> {
        if self.theories.contains(&Theory::Datatypes) && sym.inner() == IS {
            Err("`is` cannot be used as a symbol!".into())
        } else {
            Ok(())
        }
    }

    fn check_symbol_length(&self, sym: &Str) -> Result<()> {
        if D::SYMBOL_LIMIT.is_some_and(|limit| sym.len() >= limit) {
            Err(format!("Symbol length {} is too long: {sym}", sym.len()))
        } else {
            Ok(())
        }
    }

    /// Check the validity of a given symbol
    pub(crate) fn check_sym_validity(&self, sym: &Str) -> Result<()> {
        self.check_sym_validity_impl(sym, false)
    }

    fn check_sym_validity_impl(&self, sym: &Str, allow_reserved_prefix: bool) -> Result<()> {
        self.check_symbol_length(sym)?;
        self.check_sym_chars(sym)?;
        if !allow_reserved_prefix {
            self.check_reserved_prefix(sym)?;
        }
        self.check_special_symbols(sym)?;
        self.check_bv_sym(sym)?;
        self.check_is_sym(sym)
    }

    /// Check the validity of a given sort name, including that of a sort parameter
    pub(crate) fn check_sort_validity(&self, sort: &Str) -> Result<()> {
        self.check_sym_chars(sort)?;
        self.check_reserved_prefix(sort)?;
        self.check_special_symbols(sort)?;
        if sort.inner() == BITVEC && self.theories.contains(&Theory::Bitvectors) {
            Err("BitVec cannot be redeclared!".to_string())
        } else {
            Ok(())
        }
    }

    /// Check the names `vars` bind: each must be a valid symbol, and no two the same.
    pub(crate) fn check_bindings<T>(&self, vars: &[T], name: impl Fn(&T) -> Str) -> Result<()> {
        self.check_bindings_impl(vars, name, false)
    }

    fn check_bindings_impl<T>(
        &self,
        vars: &[T],
        name: impl Fn(&T) -> Str,
        allow_reserved_prefix: bool,
    ) -> Result<()> {
        for v in vars {
            self.check_sym_validity_impl(&name(v), allow_reserved_prefix)?;
        }
        sanitize_bindings(vars, name)
    }

    /// Check the sort parameters `params` bind: each must be a valid sort name, and no two the
    /// same.
    pub(crate) fn check_sort_params<T>(
        &self,
        params: &[T],
        name: impl Fn(&T) -> Str,
    ) -> Result<()> {
        for p in params {
            self.check_sort_validity(&name(p))?;
        }
        sanitize_bindings(params, name)
    }
}

/// Global context for the current session
pub struct Context<D: Dialect = DefaultDialect> {
    /// The memory arena for hash-consed allocation.
    pub(crate) arena: Arena,
    /// Logic metadata (logic name and enabled theories).
    pub(crate) meta: ContextMeta<D>,
    /// The mutable declaration state: sorts and symbols, one frame per assertion level.
    ///
    /// This is separated from [`ContextMeta`] so that the arena can be mutably borrowed
    /// while the stack is shared-borrowed (e.g. during type-checking).
    pub(crate) stack: ContextStack,
    /// Caches for various algorithms
    #[cfg(feature = "cache")]
    pub caches: Caches,
}

pub(crate) type Result<T> = std::result::Result<T, String>;

impl<D: Dialect> Context<D> {
    /// Return the name of the logic; need to make sure the logic is set
    pub fn get_logic(&self) -> &str {
        self.meta.logic.as_ref().unwrap()
    }

    /// Return the theories
    pub fn get_theories(&self) -> &'static HashSet<Theory> {
        match &self.meta.logic {
            None => &EMP_SET,
            Some(l) => LOGICS.get(l.as_str()).unwrap(),
        }
    }

    /// Check whether a given sort name can be added to the sort table
    pub fn can_add_sort(&self, symbol: &Str) -> Result<()> {
        self.meta.check_sort_validity(symbol)?;
        if self.stack.contains_sort(symbol) {
            Err(format!("sort {} is already defined!", symbol.sym_quote()))
        } else {
            Ok(())
        }
    }

    /// Extend the given context with a custom sort with its arity
    pub fn add_sort<S>(&mut self, sort: S, arity: usize) -> Result<()>
    where
        S: AllocatableString<Arena>,
    {
        let sort = sort.allocate(self.arena());
        self.can_add_sort(&sort)?;
        self.stack.insert_sort(sort, SortDef::OpaqueDeclared(arity));
        Ok(())
    }

    /// Remove a sort from the sort table
    pub fn remove_sort<S>(&mut self, sort: S)
    where
        S: AllocatableString<Arena>,
    {
        let sort = sort.allocate(self.arena());
        self.stack.remove_sort(&sort);
    }

    /// Extend the given context with a custom sort with its definition
    pub fn def_sort<S>(
        &mut self,
        sort: S,
        params: impl IntoIterator<Item = S>,
        s: Sort,
    ) -> Result<()>
    where
        S: AllocatableString<Arena>,
    {
        let sort = sort.allocate(self.arena());
        self.can_add_sort(&sort)?;
        let params = params
            .into_iter()
            .map(|p| p.allocate(self.arena()))
            .collect();
        self.stack
            .insert_sort(sort, SortDef::Transparent { params, sort: s });
        Ok(())
    }

    pub(crate) fn add_dt_sort<S>(&mut self, sort: S, dt: DatatypeDec) -> Result<()>
    where
        S: AllocatableString<Arena>,
    {
        let sort = sort.allocate(self.arena());
        self.can_add_sort(&sort)?;
        self.stack.insert_sort(sort, SortDef::Datatype(dt));
        Ok(())
    }

    /// Check the validity of a given symbol
    pub(crate) fn check_sym_validity(&self, sym: &Str) -> Result<()> {
        self.meta.check_sym_validity(sym)
    }

    /// Check whether a symbol is contained in the symbol table
    pub fn contain_symbol(&self, sym: &Str) -> bool {
        self.stack.contains_symbol(sym)
    }

    /// Check whether a given symbol can be added to the symbol table
    pub fn can_add_symbol(&self, symbol: &Str) -> Result<()> {
        self.check_sym_validity(symbol)?;
        if self.stack.contains_symbol(symbol) {
            Err(format!("symbol {} is already defined!", symbol.sym_quote()))
        } else {
            Ok(())
        }
    }

    /// Record that the symbol table has changed, invalidating every cache derived from it.
    ///
    /// EVERY write to a frame's `symbol_table` must go through a method that calls this, or a derived
    /// cache can go stale. Without the `cache` feature there is nothing to invalidate, so this
    /// compiles away.
    #[inline]
    pub(crate) fn touch_symbol_table(&mut self) {
        #[cfg(feature = "cache")]
        {
            *self.caches.defined_symbols.get_mut() = None;
        }
    }

    /// Insert the symbol to the table without any checks. Use it only when invariance is known
    /// to have been maintained.
    pub(crate) fn insert_symbol(&mut self, symbol: Str, sig: Sig, meta: FunctionMeta) {
        self.touch_symbol_table();
        self.stack.insert_symbol(symbol, vec![(sig, meta)]);
    }

    /// Insert the symbol to the table with its definition without any checks. Use it only when
    /// invariance is known to have been maintained.
    pub(crate) fn insert_symbol_with_def(&mut self, rec_deps: HashSet<Str>, def: FunctionDef) {
        self.touch_symbol_table();
        self.stack.insert_symbol(
            def.name.clone(),
            vec![(
                Sig::func(
                    def.vars.iter().map(|v| v.2.clone()).collect(),
                    def.out_sort.clone(),
                ),
                FunctionMeta::Defined(FunctionMetaDefined { rec_deps, def }),
            )],
        );
    }

    /// Add a declared symbol to the symbol table and reject duplicated definitions.
    pub fn add_symbol<S>(&mut self, symbol: S, sig: Sig) -> Result<()>
    where
        S: AllocatableString<Arena>,
    {
        let symbol = symbol.allocate(self.arena());
        self.can_add_symbol(&symbol)?;
        if let Sig::ParFunc(_, _, inputs, output) = &sig {
            for s in inputs.iter().chain([output]) {
                no_reglan(s, format!("symbol {}", symbol.sym_quote()))?;
            }
        }
        self.insert_symbol(symbol, sig, FunctionMeta::OpaqueDeclared);
        Ok(())
    }

    /// Add a symbol with its definition to the symbol table and reject duplicated definitions.
    pub fn def_symbol(&mut self, def: FunctionDef) -> Result<()> {
        self.can_add_symbol(&def.name)?;
        self.insert_symbol_with_def(HashSet::new(), def);
        Ok(())
    }

    /// Push the symbol to the table without any checks. Use it only when invariance is known
    /// to have been maintained.
    pub(crate) fn push_symbol(&mut self, symbol: Str, sig: Sig, meta: FunctionMeta) {
        self.touch_symbol_table();
        self.stack.push_symbol(symbol, (sig, meta));
    }

    /// Extend a symbol to the symbol table
    ///
    /// It overloads the given symbol if it has been defined, c.f. [Self::add_symbol]
    pub fn extend_symbol<S>(&mut self, symbol: S, sig: Sig) -> Result<()>
    where
        S: AllocatableString<Arena>,
    {
        let symbol = symbol.allocate(self.arena());
        self.meta.check_special_symbols(&symbol)?;
        self.meta.check_bv_sym(&symbol)?;
        self.push_symbol(symbol, sig, FunctionMeta::OpaqueDeclared);
        Ok(())
    }

    /// Remove a symbol from the symbol table
    pub fn remove_symbol<S>(&mut self, symbol: S)
    where
        S: AllocatableString<Arena>,
    {
        let symbol = symbol.allocate(self.arena());
        self.touch_symbol_table();
        self.stack.remove_symbol(&symbol);
    }

    /// Return the number of symbols; overloaded symbols are considered multiple times
    pub fn symbol_count(&self) -> usize {
        self.stack
            .symbols()
            .fold(0, |acc, (_, sigs)| acc + sigs.len())
    }

    /// Return the number of symbols in the symbol table without considering overloading
    pub fn symbol_count_no_dup(&self) -> usize {
        self.stack.symbols().count()
    }

    /// Check that the dialect has the command `name`.
    pub(crate) fn check_command(&self, name: CommandName) -> Result<()> {
        if D::REJECTED_COMMANDS.contains(&name) {
            Err(format!("TC: {name} is not supported in this dialect!"))
        } else {
            Ok(())
        }
    }

    /// Return the number of defined sorts
    pub fn sort_count(&self) -> usize {
        self.stack.sorts().count()
    }

    /// Return the number of assertion levels pushed on top of the first one
    pub fn assertion_level(&self) -> usize {
        self.stack.level()
    }

    /// Push `n` new assertion levels; sorts and symbols declared afterwards are discarded by the
    /// matching [Self::pop_levels].
    pub fn push_levels(&mut self, n: usize) {
        self.stack.push(n);
    }

    /// Pop the top `n` assertion levels, discarding all sorts and symbols declared in them;
    /// error if fewer than `n` levels have been pushed.
    pub fn pop_levels(&mut self, n: usize) -> Result<()> {
        let level = self.assertion_level();
        if n > level {
            return Err(format!(
                "cannot pop {n} assertion levels; only {level} have been pushed!"
            ));
        }
        if n > 0 {
            let levels = self.stack.pop(n);
            self.forget_levels(levels);
        }
        Ok(())
    }

    /// Pop all assertion levels and empty the first one, i.e. drop the declarations and
    /// definitions made in them, while the logic, its builtins and the global declarations stay;
    /// return the [`reset-assertions`](Command) command.
    ///
    /// This is the effect of `reset-assertions`; declarations made under `:global-declarations`
    /// are kept.
    pub fn reset_assertion_stack(&mut self) -> Command {
        let levels = self.stack.reset_assertions();
        self.forget_levels(levels);
        self.arena.reset_assertions()
    }

    /// Invalidate what is derived from the sorts and symbols of dropped assertion levels.
    fn forget_levels(&mut self, #[allow(unused)] levels: Vec<ContextFrame>) {
        #[cfg(feature = "cache")]
        for f in &levels {
            // dropped definitions must not be expanded anymore; the cache of the remaining ones
            // stays valid as they cannot refer to dropped symbols
            for name in f.symbol_table.keys() {
                self.caches.global_def_cache.remove(name);
            }
        }
        self.touch_symbol_table();
    }

    /// Given a SAT solver, produce an iterator that iterates through the implicants of given assertions.
    ///
    /// When the iterator produces an [Err], it means the SAT solver returns unknown and the iteration
    /// terminates, even if theoretically there could be more implicants.
    #[cfg(feature = "implicant-generation")]
    pub fn iter_implicants<'a, 'b, Solver: SatSolver>(
        &'a mut self,
        solver: &'b mut Solver,
        asserts: &Vec<Term>,
    ) -> impl ImplicantIterator<Vec<Term>> + use<'a, 'b, Solver, D> {
        let formula = asserts.cnf(&mut *self);
        solver.insert(&formula);
        let nnfs = asserts.nnf(&mut *self);
        ImplicantEnumerator {
            arena: &mut self.arena,
            solver,
            cache: &mut self.caches.cnf_cache,
            nnf: nnfs,
            finished: false,
        }
    }

    /// Convert an arena `id` into a sat variables.
    #[cfg(feature = "cnf")]
    pub fn sat_var(&self, id: u64) -> Option<i32> {
        self.caches.cnf_cache.var_map.get(&id).copied()
    }

    /// Convert a slice of arena `ids` into a vector of sat variables.
    #[cfg(feature = "cnf")]
    pub fn sat_vars(&self, ids: &[u64], negate: bool) -> Vec<i32> {
        let factor = if negate { -1 } else { 1 };
        ids.iter()
            .map(
                |id| match self.caches.cnf_cache.var_map.get(id).map(|n| *n * factor) {
                    Some(n) => n,
                    None => panic!("var {} not found!", id),
                },
            )
            .collect()
    }

    /// Return an iterable for all visible symbols and their signatures across assertion levels
    pub fn expose_symbol_table(&self) -> impl Iterator<Item = (&Str, &Vec<(Sig, FunctionMeta)>)> {
        self.stack.symbols()
    }

    /// Return an iterable for all visible sorts and their definitions across assertion levels
    pub fn expose_sorts(&self) -> impl Iterator<Item = (&Str, &SortDef)> {
        self.stack.sorts()
    }

    /// Return an iterable for all symbols
    pub fn all_symbols(&self) -> impl Iterator<Item = &Str> {
        self.stack.symbols().map(|(n, _)| n)
    }

    /// Return an iterable for all sorts
    pub fn all_sorts(&self) -> impl Iterator<Item = &Str> {
        self.stack.sorts().map(|(n, _)| n)
    }

    /// Get the binding associated with the given symbol in the symbol table
    pub fn get_symbol_binding(&self, symbol: &Str) -> Option<&[(Sig, FunctionMeta)]> {
        self.stack.get_symbol(symbol).map(|sigs| sigs.as_slice())
    }

    /// Get the signature and definition associated with the given name
    pub fn get_sig_and_definition(&self, symbol: &Str) -> Option<(&Sig, &FunctionMetaDefined)> {
        self.get_symbol_binding(symbol).and_then(|sigs| {
            sigs.iter().find_map(|(sig, m)| match m {
                FunctionMeta::Defined(d)
                | FunctionMeta::Datatype {
                    kind: DatatypeFunction::TesterDefined(d),
                    ..
                } => Some((sig, d)),
                _ => None,
            })
        })
    }

    /// Get the definition associated with the given name
    pub fn get_definition(&self, symbol: &Str) -> Option<&FunctionMetaDefined> {
        self.get_sig_and_definition(symbol).map(|(_, d)| d)
    }

    /// Return the definition of the sort bound to a given name
    pub fn get_sort_def(&self, name: &Str) -> Option<&SortDef> {
        self.stack.get_sort(name)
    }

    /// Get all the symbols with a definition body
    ///
    /// This function is different from [Self::user_defined_symbols] in that it only returns the symbols
    /// defined through `define-const` or `define-fun` or datatype testers of the form `is-X`.
    ///
    /// Computing this costs a scan of the whole symbol table, so it is proportional to the number
    /// of *declared* symbols however few of them are defined. Callers that expand definitions one
    /// term at a time would pay that scan per term, which is quadratic in the size of the script.
    /// With the `cache` feature the scan is therefore memoized until the symbol table is next
    /// written to, leaving repeat calls with only the cost of cloning the set out; without it
    /// every call rescans.
    pub fn defined_symbols(&self) -> HashSet<Str> {
        #[cfg(feature = "cache")]
        {
            // cloned out of the borrow, so nothing is held when the cache is written below
            if let Some(names) = self.caches.defined_symbols.borrow().clone() {
                return names;
            }
            let names = self.compute_defined_symbols();
            *self.caches.defined_symbols.borrow_mut() = Some(names.clone());
            names
        }
        #[cfg(not(feature = "cache"))]
        self.compute_defined_symbols()
    }

    /// Scan the symbol table for every symbol carrying a definition body.
    ///
    /// This is the uncached worker behind [`Self::defined_symbols`]; prefer that.
    fn compute_defined_symbols(&self) -> HashSet<Str> {
        self.stack
            .symbols()
            .filter_map(|(name, sigs)| {
                // scan all signatures for one that has a defined body
                sigs.iter()
                    .filter_map(|(_, def)| {
                        if matches!(
                            def,
                            FunctionMeta::Defined { .. }
                                | FunctionMeta::Datatype {
                                    kind: DatatypeFunction::TesterDefined(_),
                                    ..
                                }
                        ) {
                            Some(name.clone())
                        } else {
                            None
                        }
                    })
                    .next()
            })
            .collect()
    }

    /// Returns the set of all builtin symbols in the current context
    pub fn builtin_symbols(&self) -> HashSet<Str> {
        self.stack
            .symbols()
            .filter_map(|(name, sigs)| {
                if sigs.iter().any(|(_, meta)| meta.is_builtin()) {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Returns the set of all user defined symbols in the current context
    ///
    /// This function returns all from [Self::defined_symbols], and also symbols with a defined body
    /// due to user commands, e.g. `is-X` testers due to `declare-datatype`.
    pub fn user_defined_symbols(&self) -> HashSet<Str> {
        self.stack
            .symbols()
            .filter_map(|(name, sigs)| {
                if sigs.iter().any(|(_, meta)| meta.is_from_user()) {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Returns the set of all builtin sorts
    pub fn builtin_sorts(&self) -> HashSet<Str> {
        self.stack
            .sorts()
            .filter_map(|(name, def)| {
                if def.is_builtin() {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Returns the set of all user-defined sorts
    pub fn user_defined_sorts(&self) -> HashSet<Str> {
        self.stack
            .sorts()
            .filter_map(|(name, def)| {
                if def.is_from_user() {
                    Some(name.clone())
                } else {
                    None
                }
            })
            .collect()
    }

    /// Test only
    ///
    /// Used to access signatures
    #[cfg(test)]
    pub fn get_symbol_str(
        &mut self,
        symbol: &str,
    ) -> Option<(QualifiedIdentifier, &Vec<(Sig, FunctionMeta)>)> {
        let symbol = self.allocate_symbol(symbol);
        self.stack
            .get_symbol(&symbol)
            .map(|sigs| (QualifiedIdentifier::simple(symbol.clone()), sigs))
    }
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl<D: Dialect> Debug for Context<D> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "Context")
    }
}

impl<D: Dialect> HasArena for Context<D> {
    #[inline]
    fn arena(&mut self) -> &mut Arena {
        &mut self.arena
    }
}

impl<D: Dialect> HasDialect for Context<D> {
    type D = D;
}

impl<D: Dialect> TermContext for Context<D> {}

impl<D: Dialect> CheckedApi<D> for Context<D> {
    fn get_tcenv(&mut self) -> TCEnv<'_, '_, Sort, D> {
        TCEnvGen::new(self, Default::default())
    }

    fn build_quantifier(&mut self) -> TC<QuantifierContext<'_, '_, D>> {
        QuantifierContext::new(self, LocEnv::Nil)
    }

    fn build_let<T, S>(&mut self, bindings: T) -> TC<LetContext<'_, '_, D>>
    where
        T: IntoIterator<Item = (S, Term)>,
        S: AllocatableString<Arena>,
    {
        LetContext::new_with_bindings(self, LocEnv::Nil, bindings)
    }

    fn build_matching(&mut self, scrutinee: Term) -> TC<MatchContext<'_, '_, D>> {
        MatchContext::new(self, LocEnv::Nil, scrutinee)
    }
}

#[cfg(feature = "cnf")]
impl<T, D: Dialect> CNFConversion<&mut Context<D>> for T
where
    T: for<'a, 'b> CNFConversion<&'b mut CNFEnv<'a>>,
{
    fn cnf(&self, env: &mut Context<D>) -> Formula {
        let mut env = CNFEnv {
            arena: &mut env.arena,
            cache: &mut env.caches.cnf_cache,
        };
        self.cnf(&mut env)
    }

    fn cnf_tseitin(&self, env: &mut Context<D>) -> Formula {
        let mut env = CNFEnv {
            arena: &mut env.arena,
            cache: &mut env.caches.cnf_cache,
        };
        self.cnf_tseitin(&mut env)
    }

    fn nnf(&self, env: &mut Context<D>) -> Self {
        let mut env = CNFEnv {
            arena: &mut env.arena,
            cache: &mut env.caches.cnf_cache,
        };
        self.nnf(&mut env)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{LetElim, Typecheck, u};
    use crate::statics::{ADD, LT, MUL, SUB};
    use crate::untyped::UntypedAst;
    use dashu::integer::IBig;

    fn do_tc_let_elim(context: &mut Context, cmds: Vec<u::Command>) -> Option<Term> {
        for cmd in &cmds {
            let cmd = cmd.type_check(context).unwrap();
            if let ACommand::Assert(t) = cmd.repr() {
                return Some(t.let_elim(context));
            }
        }
        None
    }

    #[test]
    fn test_script1() {
        let script: String = r"(declare-sort S1 0)
(declare-fun f1 () S1)
(declare-fun f2 () S1)
(declare-fun f3 () Int)
(declare-fun f4 (Int Int) Int)
(assert (not (= f1 f2)))
"
        .into();
        let cmds = UntypedAst.parse_script_str(&script).unwrap();
        let mut context = Context::new();
        context.ensure_logic();
        let t = do_tc_let_elim(&mut context, cmds).unwrap();
        assert_eq!(t.to_string(), "(not (= f1 f2))");
        let s1_str = context.allocate_symbol("S1");
        let s1 = context.sort0(s1_str);
        let f1 = context.simple_sorted_symbol("f1", s1.clone());
        let f2 = context.simple_sorted_symbol("f2", s1.clone());
        let eq = context.eq(f1, f2);
        assert_eq!(t, context.not(eq));

        // check context
        match context.get_symbol_str("f1") {
            None => panic!("symbol not found!"),
            Some((qid, sigs)) => {
                assert_eq!(qid.id_str().as_str(), "f1");
                assert_eq!(sigs.len(), 1);
                assert_eq!(sigs[0].0, Sig::sort(s1.clone()));
            }
        }

        match context.get_symbol_str("f2") {
            None => panic!("symbol not found!"),
            Some((qid, sigs)) => {
                assert_eq!(qid.id_str().as_str(), "f2");
                assert_eq!(sigs.len(), 1);
                assert_eq!(sigs[0].0, Sig::sort(s1));
            }
        }

        let int_sort = context.int_sort();
        match context.get_symbol_str("f3") {
            None => panic!("symbol not found!"),
            Some((qid, sigs)) => {
                assert_eq!(qid.id_str().as_str(), "f3");
                assert_eq!(sigs.len(), 1);
                assert_eq!(sigs[0].0, Sig::sort(int_sort.clone()).clone());
            }
        }

        match context.get_symbol_str("f4") {
            None => panic!("symbol not found!"),
            Some((qid, sigs)) => {
                assert_eq!(qid.id_str().as_str(), "f4");
                assert_eq!(sigs.len(), 1);
                assert_eq!(
                    sigs[0].0,
                    Sig::func(vec![int_sort.clone(), int_sort.clone()], int_sort.clone())
                );
            }
        }
    }

    #[test]
    fn test_script2() {
        let script: String = r"(declare-sort S1 0)
(declare-fun f1 () S1)
(declare-fun f2 () S1)
(declare-fun f3 () Int)
(declare-fun f4 (Int Int) Int)
(assert (not (< (+ (* 4 f3) 1) 2)))
"
        .into();
        let cmds = UntypedAst.parse_script_str(&script).unwrap();
        let mut context = Context::new();
        context.ensure_logic();
        let tct = do_tc_let_elim(&mut context, cmds).unwrap();

        let int_sort = context.int_sort();
        let bool_sort = context.bool_sort();
        let f3 = context.simple_sorted_symbol("f3", int_sort.clone());

        let times = context.get_symbol_str(MUL).unwrap().0;
        let four = context.integer(IBig::from(4)).unwrap();
        let t1 = context.app(times, vec![four, f3], Some(int_sort.clone()));
        let plus = context.get_symbol_str(ADD).unwrap().0;
        let one = context.integer(IBig::from(1)).unwrap();
        let t2 = context.app(plus, vec![t1, one], Some(int_sort.clone()));
        let lt = context.get_symbol_str(LT).unwrap().0;
        let two = context.integer(IBig::from(2)).unwrap();
        let t3 = context.app(lt, vec![t2, two], Some(bool_sort.clone()));
        let nt3 = context.not(t3);
        assert_eq!(tct, nt3);
    }

    #[test]
    fn test_script3() {
        let script: String = r"(declare-sort S1 0)
(declare-fun f1 () S1)
(declare-fun f2 () S1)
(declare-fun f3 () Int)
(declare-fun f4 (Int Int) Int)
(assert (let ((?v_0 (+ (* 4 f3) 1))) (let ((?v_1 (f4 ?v_0 (- ?v_0 1)))) (< ?v_1 (+ (- ?v_1 ?v_0) 2)))))
".into();
        let cmds = UntypedAst.parse_script_str(&script).unwrap();
        let mut context = Context::new();
        context.ensure_logic();
        let tct = do_tc_let_elim(&mut context, cmds).unwrap();
        let int_sort = context.int_sort();
        let bool_sort = context.bool_sort();
        let f3 = context.simple_sorted_symbol("f3", int_sort.clone());
        let f4 = context.get_symbol_str("f4").unwrap().0;

        let times = context.get_symbol_str(MUL).unwrap().0;
        let four = context.integer(IBig::from(4)).unwrap();
        let t1 = context.app(times, vec![four, f3], Some(int_sort.clone()));
        let plus = context.get_symbol_str(ADD).unwrap().0;
        let one = context.integer(IBig::from(1)).unwrap();
        let v0 = context.app(plus.clone(), vec![t1, one.clone()], Some(int_sort.clone()));

        let minus = context.get_symbol_str(SUB).unwrap().0;
        let t2 = context.app(minus.clone(), vec![v0.clone(), one], Some(int_sort.clone()));
        let v1 = context.app(f4, vec![v0.clone(), t2], Some(int_sort.clone()));

        let t3 = context.app(minus, vec![v1.clone(), v0], Some(int_sort.clone()));
        let two = context.integer(IBig::from(2)).unwrap();
        let t4 = context.app(plus, vec![t3, two], Some(int_sort.clone()));
        let lt = context.get_symbol_str(LT).unwrap().0;
        let t5 = context.app(lt, vec![v1, t4], Some(bool_sort.clone()));

        assert_eq!(tct, t5);
    }

    #[test]
    fn test_script4() {
        let mut context = Context::new();
        let cmd = UntypedAst
            .parse_command_str("(set-info :smt-lib-version 2.6)")
            .unwrap();
        // 2.6 in set-info shouldn't matter
        cmd.type_check(&mut context).unwrap();
    }

    #[test]
    fn test_is_builtin() {
        assert!(FunctionMeta::Opaque.is_builtin());
        assert!(!FunctionMeta::OpaqueDeclared.is_builtin());
    }

    #[test]
    fn test_builtin_symbols() {
        let mut context = Context::new();
        UntypedAst
            .parse_script_str(
                r#"
            (set-logic QF_LIA)
            (declare-const x Int)
            (declare-fun f (Int) Int)
        "#,
            )
            .unwrap()
            .type_check(&mut context)
            .unwrap();

        let builtins = context.builtin_symbols();
        assert!(builtins.contains(&context.allocate_symbol(ADD)));
        assert!(builtins.contains(&context.allocate_symbol(SUB)));
        assert!(!builtins.contains(&context.allocate_symbol("x")));
        assert!(!builtins.contains(&context.allocate_symbol("f")));
    }
}
