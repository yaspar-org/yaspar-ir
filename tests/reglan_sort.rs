// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use yaspar_ir::ast::{
    AtsLib, Context, Dialect, ObjectAllocatorExt, ScopedSortApi, Sig, SmtLib, Typecheck,
};
use yaspar_ir::untyped::UntypedAst;

fn canonical_reglan<D: Dialect>() {
    let mut context = Context::<D>::new_dialect();
    context.ensure_logic();

    let checked = context.wf_sort("RegLan").unwrap();
    let parsed = UntypedAst
        .parse_sort_str("RegLan")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let canonical = context.reglan_sort();
    assert!(checked.is_reglan());
    assert_eq!(checked, parsed);
    assert_eq!(checked, canonical);

    context.def_sort("Regex", [], checked).unwrap();
    assert_eq!(context.wf_sort("Regex").unwrap(), canonical);

    let int = context.int_sort();
    assert!(context.wf_sort_n("RegLan", [int]).is_err());
}

fn checked_reglan_cannot_be_declared<D: Dialect>() {
    let mut context = Context::<D>::new_dialect();
    context.ensure_logic();
    let reglan = context.wf_sort("RegLan").unwrap();
    let int = context.int_sort();
    let array = context.array_sort(int.clone(), reglan.clone());

    for (name, signature) in [
        ("constant", Sig::sort(reglan.clone())),
        ("argument", Sig::func(vec![reglan], int)),
        ("nested_result", Sig::sort(array)),
    ] {
        let error = context.add_symbol(name, signature).unwrap_err();
        assert!(error.contains("RegLan"), "{error}");
        assert!(error.contains("cannot be bound"), "{error}");
    }
}

#[test]
fn smtlib_reglan_is_canonical() {
    canonical_reglan::<SmtLib>();
}

#[test]
fn atslib_reglan_is_canonical() {
    canonical_reglan::<AtsLib>();
}

#[test]
fn smtlib_checked_sort_preserves_reglan_restrictions() {
    checked_reglan_cannot_be_declared::<SmtLib>();
}

#[test]
fn atslib_checked_sort_preserves_reglan_restrictions() {
    checked_reglan_cannot_be_declared::<AtsLib>();
}
