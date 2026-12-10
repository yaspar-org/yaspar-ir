// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! The (non-)emptiness check of `declare-datatype(s)`: which batches are accepted, and that it
//! takes time linear in the length of a batch.

use std::time::{Duration, Instant};
use yaspar_ir::ast::{Context, ScopedSortApi, Typecheck};
use yaspar_ir::untyped::UntypedAst;

fn check(script: &str) -> Result<(), String> {
    let mut context = Context::new();
    UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut context)
        .map(|_| ())
}

/// `script` is refused because one of `dts` is empty. The message ends with the location of the
/// command.
fn assert_empty(script: &str, dts: &[&str]) {
    let err = check(script).unwrap_err();
    assert!(
        dts.iter().any(|dt| err.starts_with(&format!(
            "TC: datatype {dt} could be an empty sort! a base case is required! "
        ))),
        "{err}"
    );
}

#[test]
fn recursive_without_base_case() {
    assert_empty(
        "(set-logic ALL) (declare-datatype Foo ((bar (x Foo))))",
        &["Foo"],
    );
    assert_empty(
        "(set-logic ALL) (declare-datatype S (par (X) ((scons (hd X) (tl (S X))))))",
        &["S"],
    );
}

#[test]
fn base_case_through_other_sorts() {
    check(
        "(set-logic ALL) (declare-sort U 0)
         (declare-datatype Foo ((a (x Int) (y (_ BitVec 8)) (z U) (w (Array Int Int)))))",
    )
    .unwrap();
    check("(set-logic ALL) (declare-datatype L (par (X) ((nil) (cons (hd X) (tl (L X))))))")
        .unwrap();
    check("(set-logic ALL) (declare-datatype W (par (X) ((w (x X)))))").unwrap();
}

#[test]
fn mutual_groups() {
    check(
        "(set-logic ALL)
         (declare-datatypes ((Tree 1) (TreeList 1))
           ((par (X) ((node (value X) (children (TreeList X)))))
            (par (Y) ((empty) (insert (head (Tree Y)) (tail (TreeList Y)))))))",
    )
    .unwrap();
    // a constructor that needs both members of the group, with a field repeated
    check(
        "(set-logic ALL)
         (declare-datatypes ((A 0) (B 0))
           (((a0) (a (x B) (y A) (y2 B))) ((b (z A) (z2 A)))))",
    )
    .unwrap();
    // only a refers to b and b only to a
    assert_empty(
        "(set-logic ALL) (declare-datatypes ((A 0) (B 0)) (((a (x B))) ((b (y A)))))",
        &["A", "B"],
    );
    // A is inhabited, B is not
    assert_empty(
        "(set-logic ALL) (declare-datatypes ((A 0) (B 0)) (((a0) (a (x B))) ((b (y A) (z B)))))",
        &["B"],
    );
}

/// `D0 … D(n-1)` in one batch, `D(i)` with one selector of sort `D(i-1)` and `D0` with a nullary
/// constructor, or, if `empty_base`, only a selector of sort `D0`. Returns the result of
/// `typed_declare_datatypes` and the time it took.
fn chain(n: usize, empty_base: bool) -> (Result<(), String>, Duration) {
    let mut context = Context::new();
    context.ensure_logic();
    let names: Vec<String> = (0..n).map(|i| format!("D{i}")).collect();
    let ctors: Vec<String> = (0..n).map(|i| format!("c{i}")).collect();
    let sels: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
    let mut d_ctx = context
        .build_datatypes(names.iter().map(|s| (s.as_str(), Vec::<&str>::new())))
        .unwrap();
    for i in 0..n {
        let mut c_ctx = d_ctx.build_datatype(names[i].as_str()).unwrap();
        if i == 0 && !empty_base {
            c_ctx
                .build_datatype_constructor_nullary(ctors[i].as_str())
                .unwrap();
        } else {
            let prev = c_ctx.wf_sort(names[i.max(1) - 1].as_str()).unwrap();
            c_ctx
                .build_datatype_constructor(ctors[i].as_str(), [(sels[i].as_str(), prev)])
                .unwrap();
        }
        c_ctx.typed_datatype().unwrap();
    }
    let start = Instant::now();
    let res = d_ctx.typed_declare_datatypes().map(|_| ());
    (res, start.elapsed())
}

#[test]
fn chain_with_empty_base() {
    let (res, _) = chain(1000, true);
    let err = res.unwrap_err();
    assert!(err.contains("could be an empty sort"), "{err}");
    let (res, _) = chain(1000, false);
    res.unwrap();
}

/// The check takes time linear in the length of a chain: with 16 times the members it takes about
/// 16 to 20 times as long. A check that rescans the batch for every member takes over 250 times as
/// long.
#[test]
fn chain_is_linear() {
    let time = |n| {
        (0..3)
            .map(|_| {
                let (res, t) = chain(n, false);
                res.unwrap();
                t
            })
            .min()
            .unwrap()
    };
    let small = time(500);
    let large = time(8000);
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    assert!(
        ratio < 64.0,
        "500: {small:?}, 8000: {large:?}, ratio {ratio:.1}"
    );
}
