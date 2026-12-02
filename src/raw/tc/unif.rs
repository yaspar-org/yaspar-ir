// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use crate::allocator::SortAllocator;
use crate::ast::{HasArenaAlt, Sort, Str, TC};
use crate::raw::alg::Sort as ASort;
use crate::traits::Repr;
use std::collections::{HashMap, HashSet};
use yaspar_macros::stack_safe;

/// A [SortSubst] is a partial substitution from sort variables to ground sorts (sorts with no open sort variables)
///
/// If a variable does not map to a ground sort, it maps to [None].
pub type SortSubst = HashMap<Str, Option<Sort>>;

/// Unify a ground sort with an expected sort with potential open sort variables; update the
/// substitution if necessary
///
/// Sorts are hash-consed, so a sort can share a subsort along many paths, e.g. `(Array S S)`;
/// each pair of subsorts is unified once, not once per path.
pub fn sort_unification(subst: &mut SortSubst, expected: &Sort, ground: &Sort) -> TC<bool> {
    sort_unification_shared(subst, expected, ground, &mut HashSet::new())
}

/// [sort_unification], skipping the pairs in `seen`, which have been unified already. A pair
/// is added when its arguments are unified; had that failed, the whole unification would have
/// returned, so a pair found in `seen` unified, and unifying it again binds nothing new.
#[stack_safe]
fn sort_unification_shared(
    subst: &mut SortSubst,
    expected: &Sort,
    ground: &Sort,
    seen: &mut HashSet<(Sort, Sort)>,
) -> TC<bool> {
    // 1. if [expected] has arity > 0, then it's not possible for [expected] itself to be parametric
    let (es, gs) = (expected.args(), ground.args());
    if es.is_empty() {
        // 2. in this case, it is possible for expected to be a variable, so we must check it
        if let Some(name) = expected.is_var()
            && let Some(v) = subst.get_mut(name)
        {
            // 3. then it is a variable,
            match v {
                None => {
                    // 3.1. but this variable is not unified, so we unify it with a ground type
                    *v = Some(ground.clone());
                    Ok(true)
                }
                Some(v) => Ok(*v == *ground), // otherwise, we must make sure the unified sort matches with [ground]
            }
        } else {
            // 3. then expected and ground must be equal
            Ok(*expected == *ground)
        }
    } else if es.len() != gs.len() {
        Err(format!(
            "TC: sort mismatch: {} and {} cannot be unified!",
            ground, expected,
        ))
    } else if !seen.insert((expected.clone(), ground.clone())) {
        // this pair is unified already
        Ok(true)
    } else {
        // 2. [expected] and [ground]'s sort parameters are recursively unified
        let mut i = 0usize;
        while i < es.len() {
            if !sort_unification_shared(subst, &expected.args()[i], &ground.args()[i], seen)? {
                return Ok(false);
            }
            i += 1;
        }
        // 3. in this case, we know all sort parameters match up, so sorts are unified
        Ok(true)
    }
}

pub fn empty_subst(vs: &[Str]) -> SortSubst {
    vs.iter().map(|s| (s.clone(), None)).collect()
}

/// Return variables in a substitutions that have not determined a sort
pub fn subst_missed_vars(subst: &SortSubst) -> Vec<Str> {
    subst
        .iter()
        .filter_map(|(k, v)| if v.is_none() { Some(k.clone()) } else { None })
        .collect()
}

/// Apply a substitution to a sort.
///
/// Each shared subsort is rebuilt once, not once per path, and a substitution that maps nothing
/// returns the sort itself.
pub(crate) fn apply_subst<A: HasArenaAlt>(arena: &mut A, subst: &SortSubst, s: &Sort) -> Sort {
    if subst.values().all(Option::is_none) {
        // every variable is left as it is, so hash-consing would rebuild every subsort as itself
        return s.clone();
    }
    apply_subst_shared(arena, subst, s, &mut HashMap::new())
}

/// [apply_subst], with the sorts rebuilt so far in `done`.
#[stack_safe]
fn apply_subst_shared<A: HasArenaAlt>(
    arena: &mut A,
    subst: &SortSubst,
    s: &Sort,
    done: &mut HashMap<Sort, Sort>,
) -> Sort {
    match s.repr() {
        ASort::Var(name) => match subst.get(name) {
            Some(Some(v)) => v.clone(),
            _ => s.clone(),
        },
        ASort::BitVec(_) | ASort::RegLan => s.clone(),
        ASort::App(id, args) => {
            if let Some(rebuilt) = done.get(s) {
                rebuilt.clone()
            } else {
                let mut ss: Vec<Sort> = Vec::with_capacity(args.len());
                let mut i = 0usize;
                while i < s.args().len() {
                    ss.push(apply_subst_shared(arena, subst, &s.args()[i], done));
                    i += 1;
                }
                let rebuilt = arena.arena_alt().sort(id.clone(), ss);
                done.insert(s.clone(), rebuilt.clone());
                rebuilt
            }
        }
    }
}

/// instantiate a given sort substitution with a sequence of (expected, ground) sort pairs
pub fn instantiate_subst<'a, 'b>(
    subst: &mut SortSubst,
    eg_pairs: impl IntoIterator<Item = (&'a Sort, &'b Sort)>,
) -> TC<bool> {
    for (expected, ground) in eg_pairs {
        if !sort_unification(subst, expected, ground)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub fn format_subst(subst: &SortSubst) -> String {
    subst
        .iter()
        .map(|(k, v)| match v {
            None => {
                format!("?/{}", k)
            }
            Some(v) => {
                format!("{}/{}", v, k)
            }
        })
        .collect::<Vec<_>>()
        .join(", ")
}

#[cfg(test)]
mod stack_safety {
    use super::*;
    use crate::allocator::ObjectAllocatorExt;
    use crate::ast::Context;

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
    fn unification_is_flat() {
        let ok = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut ctx = Context::new();
                ctx.ensure_logic();
                let s = deep_array(&mut ctx, 100_000);
                let mut subst = empty_subst(&[]);
                let unified = sort_unification(&mut subst, &s, &s).unwrap();
                let applied = apply_subst(&mut ctx, &subst, &s);
                let r = unified && applied == s;
                std::mem::forget((s, applied));
                r
            })
            .expect("spawn")
            .join();
        assert_eq!(ok.ok(), Some(true));
    }
}

#[cfg(test)]
mod shared_sorts {
    use super::*;
    use crate::allocator::{ObjectAllocatorExt, StrAllocator};
    use crate::ast::Context;

    /// `(Array s s)` over `leaf`, `levels` deep: `levels + 1` sorts, but 2^`levels` paths, which
    /// a walk per path does not finish.
    fn shared(ctx: &mut Context, leaf: Sort, levels: usize) -> Sort {
        let mut s = leaf;
        for _ in 0..levels {
            s = ctx.array_sort(s.clone(), s);
        }
        s
    }

    #[test]
    fn substitution_rebuilds_each_shared_sort_once() {
        let mut ctx = Context::new();
        ctx.ensure_logic();
        let int = ctx.int_sort();
        let ints = shared(&mut ctx, int.clone(), 40);
        let t_sym = ctx.allocate_symbol("T");
        let t = ctx.sort_var(t_sym.clone());
        let ts = shared(&mut ctx, t, 40);
        // nothing mapped: the sort itself
        assert_eq!(
            apply_subst(&mut ctx, &empty_subst(std::slice::from_ref(&t_sym)), &ts),
            ts
        );
        // T mapped to Int: the same shape over Int
        let subst: SortSubst = [(t_sym, Some(int))].into_iter().collect();
        assert_eq!(apply_subst(&mut ctx, &subst, &ts), ints);
    }

    #[test]
    fn unification_visits_each_shared_pair_once() {
        let mut ctx = Context::new();
        ctx.ensure_logic();
        let int = ctx.int_sort();
        let ints = shared(&mut ctx, int.clone(), 40);
        let t_sym = ctx.allocate_symbol("T");
        let t = ctx.sort_var(t_sym.clone());
        let ts = shared(&mut ctx, t, 40);
        let mut subst = empty_subst(std::slice::from_ref(&t_sym));
        assert_eq!(sort_unification(&mut subst, &ts, &ints), Ok(true));
        assert_eq!(subst.get(&t_sym), Some(&Some(int)));
        // T is Int on the left and Real on the right: still a mismatch, found after the left
        // side's pairs are unified
        let real = ctx.real_sort();
        let reals = shared(&mut ctx, real, 40);
        let mixed = ctx.array_sort(ints, reals);
        let both = ctx.array_sort(ts.clone(), ts);
        let mut subst = empty_subst(&[t_sym]);
        assert_eq!(sort_unification(&mut subst, &both, &mixed), Ok(false));
    }
}
