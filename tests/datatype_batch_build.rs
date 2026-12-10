// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Building the datatypes of a `declare-datatypes` batch: which field sorts are refused, and that
//! building a batch takes time linear in its length.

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

#[test]
fn unknown_field_sort() {
    assert_eq!(
        check("(set-logic ALL) (declare-datatype A ((a (x Nope))))").unwrap_err(),
        "TC: sort Nope 0:43-0:47 is not declared! 0:16-0:51"
    );
    assert_eq!(
        check(
            "(set-logic ALL) (declare-datatypes ((A 0) (B 0)) (((a (x Nope)) (a0)) ((b (y A)))))"
        )
        .unwrap_err(),
        "TC: sort Nope 0:57-0:61 is not declared! 0:16-0:83"
    );
    assert_eq!(
        check(
            "(set-logic ALL) (declare-datatypes ((A 0) (B 0)) (((a (x (Array Int Nope))) (a0)) ((b))))"
        )
        .unwrap_err(),
        "TC: sort Nope 0:68-0:72 is not declared! 0:16-0:89"
    );
}

/// A datatype of the batch may be the sort of a field, but not appear inside another sort.
#[test]
fn batch_member_inside_another_sort() {
    check("(set-logic ALL) (declare-datatypes ((A 0) (B 0)) (((a (x B)) (a0)) ((b (y A)))))")
        .unwrap();
    check(
        "(set-logic ALL)
         (declare-datatypes ((A 1) (B 0)) ((par (X) ((a (x (A Int))) (a0))) ((b (y (A Int))))))",
    )
    .unwrap();
    assert_eq!(
        check("(set-logic ALL) (declare-datatype A ((a (x (Array Int A))) (a0)))").unwrap_err(),
        "TC: sort (Array Int A) is not well-formed in datatype A. 0:16-0:65"
    );
    assert_eq!(
        check(
            "(set-logic ALL) (declare-datatypes ((A 0) (B 0)) (((a (x (Array Int B))) (a0)) ((b))))"
        )
        .unwrap_err(),
        "TC: sort (Array Int B) is not well-formed in datatype A. 0:16-0:86"
    );
    assert_eq!(
        check("(set-logic ALL) (declare-datatypes ((A 1) (B 0)) ((par (X) ((a (x (A B))) (a0))) ((b))))")
            .unwrap_err(),
        "TC: sort (A B) is not well-formed in datatype A. 0:16-0:88"
    );
}

/// The time to build `D0 … D(n-1)` in one batch, `D(i)` with one selector of sort `D(i-1)` and
/// `D0` with a nullary constructor: from `build_datatypes` to the last `typed_datatype`, before
/// `typed_declare_datatypes`.
fn build_chain(n: usize) -> Duration {
    let mut context = Context::new();
    context.ensure_logic();
    let names: Vec<String> = (0..n).map(|i| format!("D{i}")).collect();
    let ctors: Vec<String> = (0..n).map(|i| format!("c{i}")).collect();
    let sels: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
    let start = Instant::now();
    let mut d_ctx = context
        .build_datatypes(names.iter().map(|s| (s.as_str(), Vec::<&str>::new())))
        .unwrap();
    for i in 0..n {
        let mut c_ctx = d_ctx.build_datatype(names[i].as_str()).unwrap();
        if i == 0 {
            c_ctx
                .build_datatype_constructor_nullary(ctors[i].as_str())
                .unwrap();
        } else {
            let prev = c_ctx.wf_sort(names[i - 1].as_str()).unwrap();
            c_ctx
                .build_datatype_constructor(ctors[i].as_str(), [(sels[i].as_str(), prev)])
                .unwrap();
        }
        c_ctx.typed_datatype().unwrap();
    }
    let elapsed = start.elapsed();
    assert!(d_ctx.undefined_datatypes().is_empty());
    elapsed
}

/// Building a chain takes time linear in its length: with 64 times the members it takes about
/// 80 times as long. Looking every field sort up in a list of the batch's names takes 200 to 400
/// times as long.
#[test]
fn chain_build_is_linear() {
    let time = |n| (0..3).map(|_| build_chain(n)).min().unwrap();
    let small = time(500);
    let large = time(32000);
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    assert!(
        ratio < 160.0,
        "500: {small:?}, 32000: {large:?}, ratio {ratio:.1}"
    );
}
