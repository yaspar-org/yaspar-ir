// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::allocator::{CommandAllocator, ObjectAllocatorExt, SortAllocator, StrAllocator};
use crate::ast::alg::{SigIndex, VarBinding};
use crate::ast::ctx::HasDialect;
use crate::ast::ctx::checked::ScopedSortApi;
use crate::ast::ctx::{
    Arena, Command, ConstructorDec, Context, DatatypeDec, DatatypeDef, Sig, Sort, Str, TC, TCEnv,
    Theory,
};
use crate::ast::ctx::{DefaultDialect, Dialect};
use crate::ast::{DatatypeFunction, FunctionMeta, SymbolQuote, Typecheck, alg};
use crate::containers::LocEnv;
#[cfg(feature = "full-datatypes")]
use crate::containers::Mapping;
use crate::raw::alg::Sort as ASort;
use crate::raw::instance::HasArena;
use crate::raw::tc::no_reglan;
use crate::statics::IS;
use crate::traits::Repr;
use crate::traits::{AllocatableString, HasMutRef};
use std::borrow::Borrow;
use std::collections::{HashMap, HashSet};
#[cfg(feature = "full-datatypes")]
use yaspar_macros::stack_safe;

struct DatatypeDefs {
    /// The names of datatypes to be defined
    new_dts: Vec<Str>,
    dt_defs: HashMap<Str, DatatypeDef>,
}

/// A builder context for declaring one or more datatypes (`declare-datatype(s)`).
///
/// Created via [`Context::build_datatypes`]. Datatype names and their sort parameters are
/// declared upfront. For each datatype, call [`build_datatype`](Self::build_datatype) to obtain
/// a [`DtDeclContext`], add constructors inside it, and finalize with
/// [`DtDeclContext::typed_datatype`]. Once all datatypes are defined, call
/// [`typed_declare_datatypes`](Self::typed_declare_datatypes) to produce the command.
///
/// The context validates non-emptiness (every datatype must have at least one non-recursive
/// constructor path), constructor/selector name uniqueness, and sort parameter scoping.
///
/// If the context is dropped without calling `typed_declare_datatypes`, no changes are made to
/// the global context (the operation is transactional).
///
/// For simple enums without fields, use [`Context::typed_enum`] as a shorthand.
pub struct DatatypeContext<'a, D: Dialect = DefaultDialect> {
    context: &'a mut Context<D>,
    /// Invariant: almost always Some; it is only None when we confirm we have managed to build
    /// datatypes properly
    defs: Option<DatatypeDefs>,
    undefined_dts: HashSet<Str>,
    additional_symbols: HashSet<Str>,
}

/// A builder context for declaring the constructors of a single datatype within a [`DatatypeContext`].
///
/// Created via [`DatatypeContext::build_datatype`]. Sort parameters (e.g. `X` in `List X`) are
/// in scope and can be referenced via [`ScopedSortApi::wf_sort`]. Add constructors with
/// [`build_datatype_constructor`](Self::build_datatype_constructor) or
/// [`build_datatype_constructor_nullary`](Self::build_datatype_constructor_nullary), then
/// finalize with [`typed_datatype`](Self::typed_datatype).
pub struct DtDeclContext<'a, 'b, D: Dialect = DefaultDialect> {
    parent: &'b mut DatatypeContext<'a, D>,
    params: Vec<VarBinding<Str, ()>>,
    current: Str,
    ctors: Vec<ConstructorDec>,
    additional_symbols: HashSet<Str>,
}

impl DatatypeDefs {
    fn get_datatype_defs(mut self) -> Vec<DatatypeDef> {
        let mut dt_defs = vec![];
        for name in self.new_dts {
            dt_defs.push(self.dt_defs.remove(&name).unwrap());
        }
        dt_defs
    }

    fn find_empty_dt_name(&self) -> Option<Str> {
        check_dt_emptiness(&self.dt_defs)
    }
}

impl<'a, D: Dialect> DatatypeContext<'a, D> {
    pub(crate) fn new<T, P, S>(context: &'a mut Context<D>, dt_names_and_sorts: T) -> TC<Self>
    where
        T: IntoIterator<Item = (S, P)>,
        P: IntoIterator<Item = S>,
        S: AllocatableString<Arena>,
    {
        context.check_logic()?;
        context.check_support_theory(Theory::Datatypes)?;
        let mut new_dts = vec![];
        let mut dt_defs = HashMap::new();
        for (name, sort_names) in dt_names_and_sorts {
            let symbol = name.allocate(context.arena());
            context.can_add_sort(&symbol).map_err(|_| {
                format!(
                    "sort {}{} cannot be added to the sort table!",
                    symbol.sym_quote(),
                    name.display_meta_data()
                )
            })?;
            new_dts.push(symbol.clone());
            let params = sort_names
                .into_iter()
                .map(|x| x.allocate(context.arena()))
                .collect::<Vec<_>>();
            context.meta.check_sort_params(&params, |v| v.clone())?;
            dt_defs.insert(
                symbol.clone(),
                DatatypeDef {
                    name: symbol,
                    dec: DatatypeDec {
                        params,
                        constructors: vec![],
                    },
                },
            );
        }
        if new_dts.is_empty() {
            return Err("TC: should define at least one datatype!".into());
        }

        let undefined_dts = new_dts.iter().cloned().collect::<HashSet<_>>();
        Self {
            context,
            defs: Some(DatatypeDefs { new_dts, dt_defs }),
            undefined_dts,
            additional_symbols: Default::default(),
        }
        .initial_insert_sorts()
    }

    fn initial_insert_sorts(self) -> TC<Self> {
        for (name, df) in self.defs.as_ref().map(|ds| ds.dt_defs.iter()).unwrap() {
            self.context.add_sort(name.clone(), df.dec.params.len())?;
        }
        Ok(self)
    }

    fn remove_sorts(&mut self) {
        if let Some(ds) = &self.defs {
            for name in &ds.new_dts {
                self.context.remove_sort(name)
            }
        }
    }

    fn insert_dt_sorts(&mut self) {
        for (name, df) in self.defs.as_ref().map(|ds| ds.dt_defs.iter()).unwrap() {
            // we know the insertion will be successful as it happens after initial_insert_sorts
            self.context
                .add_dt_sort(name.clone(), df.dec.clone())
                .unwrap();
        }
    }

    /// Return the undefined datatypes
    pub fn undefined_datatypes(&self) -> &HashSet<Str> {
        &self.undefined_dts
    }

    /// Create a context to build an individual datatype
    pub fn build_datatype<'b, S>(&'b mut self, name: S) -> TC<DtDeclContext<'a, 'b, D>>
    where
        S: AllocatableString<Arena>,
    {
        DtDeclContext::new(self, name)
    }

    /// Invoke this method if all datatypes are built.
    ///
    /// If all datatypes are well-formed, then return a command for building the datatypes.
    //noinspection RsUnwrap
    pub fn typed_declare_datatypes(mut self) -> TC<Command> {
        if !self.undefined_dts.is_empty() {
            return Err(format!(
                "TC: remaining undefined datatypes: {}",
                self.undefined_dts
                    .iter()
                    .map(|s| s.sym_quote())
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
        if let Some(s) = self.defs.as_ref().and_then(|ds| ds.find_empty_dt_name()) {
            return Err(format!(
                "TC: datatype {} could be an empty sort! a base case is required!",
                s.sym_quote()
            ));
        }
        // at this point, there is no empty datatype; everything is good
        // we first remove the corresponding temporary uninterpreted sorts to insert the right sorts
        // to the context.
        self.remove_sorts();
        // we insert the datatype sorts
        self.insert_dt_sorts();
        let defs = std::mem::take(&mut self.defs).unwrap();
        // self.defs has been replaced with None, so Drop is a noop.
        let mut dt_defs = defs.get_datatype_defs();

        extend_symbols_about_datatypes(&dt_defs, self.context);
        if dt_defs.len() == 1 {
            let df = dt_defs.pop().unwrap();
            Ok(self.context.declare_datatype(df.name, df.dec))
        } else {
            Ok(self.context.declare_datatypes(dt_defs))
        }
    }
}

// if the datatype creation is not successful, we should clean up the [Context]
impl<D: Dialect> Drop for DatatypeContext<'_, D> {
    fn drop(&mut self) {
        self.remove_sorts();
    }
}

impl<D: Dialect> HasArena for DatatypeContext<'_, D> {
    #[inline]
    fn arena(&mut self) -> &mut Arena {
        self.context.arena()
    }
}

impl<D: Dialect> HasMutRef<Context<D>> for DatatypeContext<'_, D> {
    type RefMut<'a>
        = &'a mut Context<D>
    where
        Self: 'a;

    #[inline]
    fn ref_mut(&mut self) -> Self::RefMut<'_> {
        self.context
    }
}

impl<'a, 'b, D: Dialect> DtDeclContext<'a, 'b, D> {
    fn new<S>(parent: &'b mut DatatypeContext<'a, D>, s: S) -> TC<Self>
    where
        S: AllocatableString<Arena>,
    {
        let sym = s.allocate(parent.arena());
        if !parent.undefined_dts.contains(&sym) {
            return Err(format!(
                "TC: {}{} is not a remaining datatype to be defined!",
                sym.sym_quote(),
                s.display_meta_data()
            ));
        }
        let dt = parent
            .defs
            .as_ref()
            .map(|ds| ds.dt_defs.get(&sym).unwrap())
            .unwrap();
        let params = dt
            .dec
            .params
            .iter()
            .map(|s| VarBinding(s.clone(), 0, ()))
            .collect::<Vec<_>>();
        Ok(Self {
            parent,
            params,
            current: sym,
            ctors: vec![],
            additional_symbols: Default::default(),
        })
    }

    fn check_name<S>(&mut self, name: S, additional: &mut HashSet<Str>) -> TC<Str>
    where
        S: AllocatableString<Arena>,
    {
        let symbol = name.allocate(self.arena());
        self.parent.context.can_add_symbol(&symbol)?;
        if self.additional_symbols.contains(&symbol)
            || self.parent.additional_symbols.contains(&symbol)
            || additional.contains(&symbol)
        {
            Err(format!(
                "symbol {}{} is already defined!",
                symbol.sym_quote(),
                name.display_meta_data()
            ))
        } else {
            additional.insert(symbol.clone());
            Ok(symbol)
        }
    }

    /// Create a constructor with a given list of arguments
    pub fn build_datatype_constructor<T, S>(&mut self, ctor: S, args: T) -> TC<()>
    where
        T: IntoIterator<Item = (S, Sort)>,
        S: AllocatableString<Arena>,
    {
        let mut added_names = HashSet::new();
        let ctor = self.check_name(ctor, &mut added_names)?;
        #[cfg(feature = "is-x-tester")]
        {
            let is_sym = is_x::tester_name(self, &ctor);
            self.check_name(is_sym, &mut added_names)?;
        }
        let mut new_args = vec![];
        for (name, sort) in args {
            let name = self.check_name(name, &mut added_names)?;
            let mut env = self
                .parent
                .context
                .get_sort_tcenv()
                .convert_to_new_local(LocEnv::Cons {
                    car: &self.params,
                    cdr: &LocEnv::Nil,
                });
            if !wf_sort(
                &self.parent.defs.as_ref().unwrap().new_dts,
                &sort,
                &mut env,
                true,
            ) {
                return Err(format!(
                    "TC: sort {sort} is not well-formed in datatype {}.",
                    self.current.sym_quote(),
                ));
            }
            no_reglan(&sort, format!("selector {}", name.sym_quote()))?;
            new_args.push(VarBinding(name, 0, sort));
        }
        self.ctors.push(ConstructorDec {
            ctor,
            args: new_args,
        });
        self.additional_symbols.extend(added_names);
        Ok(())
    }

    /// c.f. [Self::build_datatype_constructor]
    pub fn build_datatype_constructor_nullary<S>(&mut self, ctor: S) -> TC<()>
    where
        S: AllocatableString<Arena>,
    {
        self.build_datatype_constructor::<[_; 0], S>(ctor, [])
    }

    /// Build a constructor given a declaration
    pub fn build_datatype_constructor_declaration<S, So>(
        &mut self,
        dec: &alg::ConstructorDec<S, So>,
    ) -> TC<()>
    where
        S: AllocatableString<Arena>,
        So: Typecheck<Self, Out = Sort>,
    {
        let args = dec
            .args
            .iter()
            .map(|a| {
                let so = a.2.type_check(self)?;
                Ok((&a.0, so))
            })
            .collect::<TC<Vec<_>>>()?;
        self.build_datatype_constructor(&dec.ctor, args)
    }

    /// Build all constructors when given a sequence of constructors
    pub fn build_datatype_constructor_declarations<S, So>(
        &mut self,
        decs: impl IntoIterator<Item: Borrow<alg::ConstructorDec<S, So>>>,
    ) -> TC<()>
    where
        S: AllocatableString<Arena>,
        So: Typecheck<Self, Out = Sort>,
    {
        for dec in decs {
            self.build_datatype_constructor_declaration(dec.borrow())?;
        }
        Ok(())
    }

    /// Define the current datatype
    pub fn typed_datatype(self) -> TC<()> {
        if self.ctors.is_empty() {
            return Err(format!(
                "TC: datatype {} has no constructor!",
                self.current.sym_quote()
            ));
        }
        self.parent
            .additional_symbols
            .extend(self.additional_symbols);
        self.parent.undefined_dts.remove(&self.current);
        self.parent
            .defs
            .as_mut()
            .and_then(|ds| ds.dt_defs.get_mut(&self.current))
            .unwrap()
            .dec
            .constructors = self.ctors;
        Ok(())
    }
}

impl<D: Dialect> HasArena for DtDeclContext<'_, '_, D> {
    #[inline]
    fn arena(&mut self) -> &mut Arena {
        self.parent.context.arena()
    }
}

impl<D: Dialect> HasMutRef<Context<D>> for DtDeclContext<'_, '_, D> {
    type RefMut<'a>
        = &'a mut Context<D>
    where
        Self: 'a;

    #[inline]
    fn ref_mut(&mut self) -> Self::RefMut<'_> {
        self.parent.context
    }
}

impl<D: Dialect> HasDialect for DtDeclContext<'_, '_, D> {
    type D = D;
}

impl<D: Dialect> ScopedSortApi<D> for DtDeclContext<'_, '_, D> {
    #[inline]
    fn get_sort_tcenv(&mut self) -> TCEnv<'_, '_, (), D> {
        self.parent
            .context
            .get_sort_tcenv()
            .convert_to_new_local(LocEnv::Cons {
                car: &self.params,
                cdr: &LocEnv::Nil,
            })
    }
}

/// Check whether a given sort is well-formed in a data type definition, without `full-datatypes`
///
/// Sorts in `names` can only appear as the top symbol, applied to sort parameters or to closed
/// sorts that mention none of them (#205).
#[cfg(not(feature = "full-datatypes"))]
pub(crate) fn wf_sort<D: Dialect>(
    names: &[Str],
    sort: &Sort,
    _env: &mut TCEnv<'_, '_, (), D>,
    _top: bool,
) -> bool {
    match sort.repr() {
        ASort::App(id, args) if names.contains(&id.symbol) => args
            .iter()
            .all(|a| a.is_var().is_some() || free_of(names, a, true)),
        _ => free_of(names, sort, false),
    }
}

/// Whether `sort` mentions none of `names`, nor, if `closed`, a sort parameter. A work list, so
/// that a deep sort takes no stack.
#[cfg(not(feature = "full-datatypes"))]
fn free_of(names: &[Str], sort: &Sort, closed: bool) -> bool {
    let mut todo = vec![sort];
    let mut seen = HashSet::new();
    while let Some(s) = todo.pop() {
        if !seen.insert(s) {
            continue;
        }
        match s.repr() {
            ASort::Var(_) if closed => return false,
            ASort::App(id, _) if names.contains(&id.symbol) => return false,
            _ => todo.extend(s.args()),
        }
    }
    true
}

/// Check whether a given sort is well-formed in a data type definition, with `full-datatypes`
///
/// Well-formedness condition requires that sorts in `names` can only appear as `top` symbols.
///
/// * names: the names of the datatypes being defined.
/// * top: whether the given sort is a top symbol
#[cfg(feature = "full-datatypes")]
#[stack_safe]
pub(crate) fn wf_sort<D: Dialect>(
    names: &[Str],
    sort: &Sort,
    env: &mut TCEnv<'_, '_, (), D>,
    top: bool,
) -> bool {
    let ASort::App(id, _) = sort.repr() else {
        // a sort parameter, a bit-vector sort, or RegLan mentions no other sort
        return true;
    };
    let name = &id.symbol;
    if env.local.lookup(name).is_some() {
        // if the sort is a locally bound sort variable, then it's well-formed.
        true
    } else {
        // otherwise, we know sort name is globally bound.
        if names.contains(name) && !top {
            // now we are checking a sort that is being defined
            // a datatype can only appear as a top symbol
            false
        } else {
            // the current sort is a top symbol; it could be an existing symbol or a datatype
            // we must check the well-formedness of all sub-symbols
            for sub in sort.args() {
                if !wf_sort(names, sub, env, false) {
                    return false;
                }
            }
            true
        }
    }
}

/// Check the (non-)emptiness of given datatype definitions.
///
/// The well-foundness condition for datatypes requires that datatypes must inductively have a
/// base case: a datatype is inhabited once one of its constructors has only inhabited fields. A
/// field is inhabited if its sort is a sort parameter, a sort from outside `def_map`, or a
/// datatype of `def_map` already known to be inhabited.
///
/// The inhabited datatypes are computed with a work list. Every constructor counts its fields
/// whose sort is a datatype of `def_map`; a datatype found inhabited decrements the count of every
/// field of its sort, and a constructor whose count reaches 0 makes its datatype inhabited.
///
/// Return the name of the empty datatype, if exists.
///
/// Linear in the size of the definitions: every datatype enters the work list at most once, and
/// every field is counted and decremented at most once.
pub(crate) fn check_dt_emptiness<D: Borrow<DatatypeDef>>(def_map: &HashMap<Str, D>) -> Option<Str> {
    // for every constructor, its datatype and its number of fields not known to be inhabited
    let mut ctors: Vec<(&Str, usize)> = vec![];
    // for every datatype of `def_map`, the constructors with a field of its sort, once per field
    let mut uses: HashMap<&Str, Vec<usize>> = HashMap::new();
    let mut nonempty: HashSet<&Str> = HashSet::new();
    let mut todo: Vec<&Str> = vec![];
    for (name, d) in def_map {
        let def: &DatatypeDef = d.borrow();
        for ctor in &def.dec.constructors {
            let c = ctors.len();
            let mut pending = 0;
            for x in &ctor.args {
                // a datatype of `def_map`; any other sort (a sort parameter, a built-in or a
                // previously declared sort) is inhabited
                if let ASort::App(id, _) = x.2.repr()
                    && let Some((dt, _)) = def_map.get_key_value(&id.symbol)
                {
                    pending += 1;
                    uses.entry(dt).or_default().push(c);
                }
            }
            ctors.push((name, pending));
            if pending == 0 && nonempty.insert(name) {
                todo.push(name);
            }
        }
    }
    while let Some(dt) = todo.pop() {
        for &c in uses.get(dt).into_iter().flatten() {
            let (owner, pending) = &mut ctors[c];
            *pending -= 1;
            if *pending == 0 && nonempty.insert(*owner) {
                todo.push(*owner);
            }
        }
    }
    def_map
        .keys()
        .find(|name| !nonempty.contains(*name))
        .cloned()
}

/// Assuming correct datatypes, extend the symbol table
///
/// Sorts have been inserted, so we only insert symbols
pub(crate) fn extend_symbols_about_datatypes<D: Dialect>(
    defs: &[DatatypeDef],
    env: &mut Context<D>,
) {
    let bool_sort = env.bool_sort();
    let is_symb = env.allocate_symbol(IS);
    for def in defs {
        let current_sort = env.sort_n_params(def.name.clone(), def.dec.params.clone());

        // 0. insert the (_ is X) testers of this datatype as a *single* overload
        //    all of them share the same signature apart from the symbolic index, so they are
        //    collapsed into one entry whose index admits any constructor of this datatype. this
        //    keeps the overload list of `is` proportional to the number of datatypes rather than
        //    to the total number of constructors.
        if !def.dec.constructors.is_empty() {
            let sig = Sig::ParFunc(
                vec![SigIndex::symbols(
                    def.dec.constructors.iter().map(|c| c.ctor.clone()),
                )],
                def.dec.params.clone(),
                vec![current_sort.clone()],
                bool_sort.clone(),
            );
            env.push_symbol(
                is_symb.clone(),
                sig,
                FunctionMeta::Datatype {
                    dt_name: def.name.clone(),
                    kind: DatatypeFunction::Tester,
                },
            );
        }

        for ctor in &def.dec.constructors {
            // 1. insert constructor
            let sig = Sig::ParFunc(
                vec![],
                def.dec.params.clone(),
                ctor.args.iter().map(|v| v.2.clone()).collect(),
                current_sort.clone(),
            );
            env.insert_symbol(
                ctor.ctor.clone(),
                sig,
                FunctionMeta::Datatype {
                    dt_name: def.name.clone(),
                    kind: DatatypeFunction::Constructor,
                },
            );

            // 2. insert selectors
            for sel in &ctor.args {
                let sig = Sig::ParFunc(
                    vec![],
                    def.dec.params.clone(),
                    vec![current_sort.clone()],
                    sel.2.clone(),
                );
                env.insert_symbol(
                    sel.0.clone(),
                    sig,
                    FunctionMeta::Datatype {
                        dt_name: def.name.clone(),
                        kind: DatatypeFunction::Selector,
                    },
                );
            }

            // 3. insert is-X testers
            #[cfg(feature = "is-x-tester")]
            is_x::insert_tester(env, def, ctor, &current_sort, &bool_sort, &is_symb);
        }
    }
}

/// `is-X` testers, a common extension: `(is-X t)` is defined as `((_ is X) t)`.
#[cfg(feature = "is-x-tester")]
mod is_x {
    use super::*;
    use crate::allocator::{LocalVarAllocator, TermAllocator};
    use crate::ast::{FunctionDef, FunctionMetaDefined, Identifier, Index, Local};
    use crate::statics::IS_DASH;
    use crate::traits::Contains;

    /// `is-X`, the name of the tester of the constructor `ctor`
    pub(super) fn tester_name(arena: &mut impl HasArena, ctor: &Str) -> Str {
        arena
            .arena()
            .allocate_symbol(&format!("{IS_DASH}{}", ctor.inner()))
    }

    /// Define the tester `is-X` of the constructor `ctor` of `def`, whose sort is `current_sort`,
    /// in terms of `(_ is X)`.
    pub(super) fn insert_tester<D: Dialect>(
        env: &mut Context<D>,
        def: &DatatypeDef,
        ctor: &ConstructorDec,
        current_sort: &Sort,
        bool_sort: &Sort,
        is_symb: &Str,
    ) {
        let x_var = env.allocate_symbol("x");

        let is_sym = tester_name(env, &ctor.ctor);
        let sig = Sig::ParFunc(
            vec![],
            def.dec.params.clone(),
            vec![current_sort.clone()],
            bool_sort.clone(),
        );
        let qid = Identifier {
            symbol: is_symb.clone(),
            indices: vec![Index::Symbol(ctor.ctor.clone())],
        }
        .into();
        let id = env.new_local();
        let x_loc = env.local(Local {
            id,
            symbol: x_var.clone(),
            sort: current_sort.clone(),
        });
        let body = env.app(qid, vec![x_loc], Some(bool_sort.clone()));
        env.insert_symbol(
            is_sym.clone(),
            sig,
            FunctionMeta::Datatype {
                dt_name: def.name.clone(),
                kind: DatatypeFunction::TesterDefined(FunctionMetaDefined {
                    rec_deps: Default::default(),
                    def: FunctionDef {
                        name: is_sym.clone(),
                        sort_params: def.dec.params.clone(),
                        vars: vec![VarBinding(x_var.clone(), id, current_sort.clone())],
                        out_sort: bool_sort.clone(),
                        body,
                    },
                }),
            },
        );
    }
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::allocator::ObjectAllocatorExt;

    /// `Array Int (Array Int (… Int))`, nested `depth` deep.
    fn deep_array(ctx: &mut Context, depth: usize) -> Sort {
        let mut s = ctx.int_sort();
        for _ in 0..depth {
            let idx = ctx.int_sort();
            s = ctx.array_sort(idx, s);
        }
        s
    }

    #[test]
    fn wf_sort_is_flat() {
        let ok = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut ctx = Context::new();
                ctx.ensure_logic();
                let s = deep_array(&mut ctx, 100_000);
                let mut env = ctx.get_sort_tcenv();
                let r = wf_sort(&[], &s, &mut env, true);
                std::mem::forget(s);
                r
            })
            .expect("spawn")
            .join();
        assert_eq!(ok.ok(), Some(true));
    }
}
