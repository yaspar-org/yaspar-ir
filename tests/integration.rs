// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use dashu::integer::UBig;
use yaspar_ir::ast::*;
use yaspar_ir::untyped::UntypedAst;

#[test]
fn test_parse() {
    let script = r#"(forall (($generated@@18 Int)) (! (= ($generated ($generated@@8 $generated@@18)) $generated@@18) :pattern (($generated@@8 $generated@@18))))"#;
    let mut context = Context::new();
    context.ensure_logic();
    let int_sort = context.int_sort();
    let name = context.allocate_symbol("$generated@@8");
    context
        .add_symbol(name, Sig::func(vec![int_sort.clone()], int_sort.clone()))
        .unwrap();
    let name = context.allocate_symbol("$generated");
    context
        .add_symbol(name, Sig::func(vec![int_sort.clone()], int_sort))
        .unwrap();
    let term = UntypedAst.parse_term_str(script).unwrap();
    term.type_check(&mut context).unwrap();
}

#[test]
fn test_real_int_comparison() {
    let script = r"
(set-logic QF_LIRA)
(declare-const x Real)
(assert (< x (/ 1 3)))
(check-sat)
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());

    let script = r"
(set-logic QF_LIRA)
(declare-const x Real)
(assert (< x (/ 1.0 3.0)))
(check-sat)
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());
}

#[test]
fn test_true() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmd = UntypedAst
        .parse_command_str("(assert true)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let t = match cmd.repr() {
        ACommand::Assert(t) => t.clone(),
        _ => panic!(),
    };
    assert_eq!(t, context.get_true());
    assert_eq!(t.to_string(), "true");
}

#[test]
fn test_false() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmd = UntypedAst
        .parse_command_str("(assert false)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let t = match cmd.repr() {
        ACommand::Assert(t) => t.clone(),
        _ => panic!(),
    };
    assert_eq!(t, context.get_false());
    assert_eq!(t.to_string(), "false");
}

#[test]
fn test_xor_parsing() {
    let mut context = Context::new();
    context.ensure_logic();
    let xor = UntypedAst
        .parse_term_str("(xor true false)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(xor.to_string(), "(xor true false)");
}

#[test]
fn test_xor() {
    let script = r"
(set-logic ALL)
(declare-const p Bool)
(declare-const q Bool)
(declare-const r Bool)
(assert (xor p q))
(assert (xor p q r))
(assert (xor (and p q) (or p q)))
(assert (= (xor p q) (not (= p q))))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());

    let script = r"
(set-logic QF_LIA)
(declare-const x Int)
(assert (xor x true))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());

    let script = "(assert (xor true))";
    let mut ctx = Context::new();
    ctx.ensure_logic();
    assert!(UntypedAst.parse_script_str(script).is_err());
}

#[test]
fn test_int_div() {
    // int division operator is `div`
    let script: String = r"
(set-logic QF_LIA)
(declare-const a Int)
(declare-const b Int)
(assert (= a (div b 2)))    ; a = b/2
(assert (= a (div b 2 a)))  ; a = (b/2)/a"
        .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    // type checking succeeds on all commands
    assert!(cs.type_check(&mut ctx).is_ok());

    // / is not defined for Ints
    let script: String = r"
(set-logic QF_LIA)
(declare-const a Int)
(declare-const b Int)
(assert (= a (/ b 2)))  ; undefined symbol"
        .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());
}

#[test]
fn test_real_division() {
    // Real division operator is /
    let script: String = r"
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(assert (= x (/ y (/ 1 2))))  ; / applied to pairs of NUMERALS and pairs of Real variables
(assert (< 0.0 (/ y 3)))      ; / applied to a Real and a NUMERAL
(assert (= 1.0 (/ x y x)))    ; / can be applied to two or more arguments (left-assoc)"
        .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    // type checking succeeds on all commands
    assert!(cs.type_check(&mut ctx).is_ok());

    // div is not defined on Reals
    let script: String = r"
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)
(assert (= x (div y 2)))  ; undefined symbol"
        .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());
}

#[test]
fn test_real_int_division() {
    // Real division operator is `/`, Int division is `div`, and NUMERALS type as Ints
    let script: String = r"
(set-logic QF_LIRA)
(declare-const a Int)
(declare-const b Int)
(declare-const x Real)
(declare-const y Real)
(assert (= x (/ y (/ (to_real 1) (to_real 2)))))  ; / applied to pairs of NUMERALS and pairs of Real variables
(assert (< 0.0 (/ y (to_real 3))))                ; / applied to a Real and a NUMERAL
(assert (< 0.0 (/ (- (to_real 4)) (to_real 3))))  ; / applied to a negative NUMERAL and a non-zero NUMERAL
(assert (= 1.0 (/ x y x)))                        ; / can be applied to two or more arguments (left-assoc)
(assert (= 42 (div a b a)))                       ; div can be applied to two or more arguments (left-assoc)
"
    .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    // type checking succeeds on all commands; leaving as a loop to aid in test debugging
    for c in &cs {
        assert!(
            c.type_check(&mut ctx).is_ok(),
            "unexpected type error {}",
            c
        );
    }

    // Negative type checking tests
    //
    // Note: basically all solvers allow `(/ NUMERAL NUMERAL)` directly, overloading for
    // Ints. We test here that this is not allowed.
    let script: String = r"
(set-logic QF_LIRA)
(declare-const a Int)
(declare-const b Int)
(declare-const x Real)
(declare-const y Real)
(assert (= x (div y 2)))  ; div is not overloaded for Reals
"
    .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    // there is a type error in the assertion
    let ts: Vec<_> = cs.iter().map(|c| c.type_check(&mut ctx)).collect();
    assert_eq!(ts.len(), 6);
    for (i, t) in ts.iter().take(5).enumerate() {
        assert!(t.is_ok(), "is_ok assertion {i} failed");
    }
    assert!(ts[5].is_err(), "is_err assertion 5 failed");
}

#[test]
fn test_real_int_implicit_conversion() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    let t1 = UntypedAst
        .parse_term_str("(/ 1 2)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let t2 = UntypedAst
        .parse_term_str("(/ (to_real 1) (to_real 2))")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    // `to_real` is implicitly inserted.
    assert_eq!(t1, t2);
}

#[test]
fn test_minus() {
    // Int minus operator takes one or more arguments (left-associative)
    let script: String = r"
(set-logic QF_LIA)
(declare-const a Int)
(assert (= 0 (- a)))
(assert (= 0 (- a a)))
(assert (= 0 (- a a a)))
"
    .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());

    // same with Real minus
    let script: String = r"
(set-logic QF_LRA)
(declare-const a Real)
(assert (= 0.0 (- a)))
(assert (= 0.0 (- a a)))
(assert (= 0.0 (- a a a)))
"
    .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());
}

#[test]
fn test_is_int() {
    // signature of is_int : Real -> Bool
    let script: String = r"
(set-logic QF_LIRA)
(declare-const a Real)
(assert (= (* (to_real 6) a) (to_real 12)))
(assert (is_int a))
(check-sat)
"
    .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());
}

#[test]
fn test_comparison() {
    let term = "(forall ((m Int) (n Int))
      (and (<= 0 m n) (< 0 m n) (>= 0 m n) (> 0 m n)))";
    let t = UntypedAst.parse_term_str(term).unwrap();

    let mut ctx = Context::new();
    ctx.set_ctx_logic("ALL").unwrap();
    assert!(t.type_check(&mut ctx).is_ok());
    assert!(
        UntypedAst
            .parse_term_str("(< 0)")
            .unwrap()
            .type_check(&mut ctx)
            .is_err()
    );

    let mut ctx = Context::new();
    ctx.set_ctx_logic("LIA").unwrap();
    assert!(t.type_check(&mut ctx).is_ok());
    assert!(
        UntypedAst
            .parse_term_str("(< 0)")
            .unwrap()
            .type_check(&mut ctx)
            .is_err()
    );
}

#[test]
fn test_string1() {
    let term = UntypedAst.parse_term_str("((_ re.^ 10) re.none)").unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("QF_S").unwrap();
    let term = term.type_check(&mut context).unwrap();
    let s = term.get_sort(&mut context);
    assert_eq!(s, context.reglan_sort())
}

#[test]
fn test_string2() {
    let term = UntypedAst
        .parse_term_str("((_ re.loop 2 10) re.none)")
        .unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("QF_S").unwrap();
    let term = term.type_check(&mut context).unwrap();
    let s = term.get_sort(&mut context);
    assert_eq!(s, context.reglan_sort())
}

#[test]
fn test_string3() {
    let term = UntypedAst.parse_term_str("(re.^ re.none)").unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("QF_S").unwrap();
    let r = term.type_check(&mut context);
    assert!(r.is_err());
}

#[test]
fn test_string4() {
    let term = UntypedAst
        .parse_term_str("((_ re.loop 2) re.none)")
        .unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("QF_S").unwrap();
    let r = term.type_check(&mut context);
    assert!(r.is_err());
}

#[test]
fn test_string5() {
    let term = UntypedAst
        .parse_term_str(r#"(str.< "a" "aardvark" "aardwolf" "zygomorphic" "zygotic")"#)
        .unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("QF_S").unwrap();
    assert!(term.type_check(&mut context).is_ok());
    assert!(
        UntypedAst
            .parse_term_str(r#"(str.< "")"#)
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    let term = UntypedAst
        .parse_term_str(r#"(str.<= "a" "aardvark" "aardwolf" "zygomorphic" "zygotic")"#)
        .unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("QF_S").unwrap();
    assert!(term.type_check(&mut context).is_ok());
    assert!(
        UntypedAst
            .parse_term_str(r#"(str.<= "")"#)
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );
}

#[test]
fn test_array1() {
    let script = "(declare-fun a1 () (Array Int Int))";
    let cmds = UntypedAst.parse_script_str(script).unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("AUFLIA").unwrap();
    cmds.type_check(&mut context).unwrap();
    let term = UntypedAst.parse_term_str("(select a1 3)").unwrap();
    let term = term.type_check(&mut context).unwrap();
    let s = term.get_sort(&mut context);
    assert_eq!(s, context.int_sort())
}

#[test]
fn test_array2() {
    let script = "(declare-fun a1 () (Array Bool Int))";
    let cmds = UntypedAst.parse_script_str(script).unwrap();
    let mut context = Context::new();
    context.set_ctx_logic("AUFLIA").unwrap();
    cmds.type_check(&mut context).unwrap();
    let term = UntypedAst.parse_term_str("(select a1 3)").unwrap();
    let r = term.type_check(&mut context);
    assert!(r.is_err());
}

#[test]
fn test_array3() {
    let mut context = Context::new();
    context.ensure_logic();
    let term = UntypedAst
        .parse_term_str("(forall ((a1 (Array Int Bool))) (and (select a1 3) false))")
        .unwrap();
    let term = term.type_check(&mut context).unwrap();
    let s = term.get_sort(&mut context);
    assert_eq!(s, context.bool_sort())
}

#[test]
fn test_array4() {
    let mut context = Context::new();
    context.ensure_logic();
    let term = UntypedAst
        .parse_term_str("(forall ((a1 (Array Bool))) (and (select a1 3) false))")
        .unwrap();
    let r = term.type_check(&mut context);
    assert!(r.is_err());
}

#[test]
fn test_array5() {
    let mut context = Context::new();
    context.ensure_logic();
    let _term = UntypedAst
        .parse_script_str(
            "\
    (declare-const m (Array Int (Array Int Int)))
    (declare-const v Int)
    (assert (= v (select (select m 0) 1)))",
        )
        .unwrap();
}

#[test]
fn test_datatype1() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmd = UntypedAst.parse_command_str("(declare-datatype Foo () )");
    assert!(cmd.is_err());
}

#[test]
#[cfg(feature = "is-x-tester")]
fn test_datatype2() {
    let mut context = Context::new();
    context.ensure_logic();
    let begin = context.symbol_count();
    let cmd = UntypedAst
        .parse_command_str("(declare-datatype Foo ( (Baz) ) )")
        .unwrap();
    cmd.type_check(&mut context).unwrap();
    assert_eq!(begin + 3, context.symbol_count());
}

#[test]
#[cfg(feature = "is-x-tester")]
fn test_datatype3() {
    let mut context = Context::new();
    context.ensure_logic();
    let begin = context.symbol_count();
    let cmd = UntypedAst
        .parse_command_str("(declare-datatype Foo ( (Baz) (Bar (x Foo) ) ))")
        .unwrap();
    cmd.type_check(&mut context).unwrap();
    // 2 constructors + 1 selector + 1 shared `(_ is _)` tester + 2 `is-X` testers
    assert_eq!(begin + 6, context.symbol_count());
}

#[test]
fn test_datatype4() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmd = UntypedAst
        .parse_command_str(
            "(declare-datatype Foo ( (Baz) (Bar (x Foo) ) (Barr (y (Array Int Foo))) ) )",
        )
        .unwrap();
    assert!(cmd.type_check(&mut context).is_err());
}
#[test]
fn test_datatype5() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmd = UntypedAst
        .parse_command_str(
            "(declare-datatype Foo ( (Baz) (Bar (x Foo) ) (Barr (y (Array Foo Int))) ) )",
        )
        .unwrap();
    assert!(cmd.type_check(&mut context).is_err());
}

#[test]
fn test_datatype6() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmd = UntypedAst
        .parse_command_str("(declare-datatype Foo ( (Bar (x Foo) ) ) )")
        .unwrap();
    assert!(cmd.type_check(&mut context).is_err());
}

#[test]
#[cfg(feature = "is-x-tester")]
fn test_datatype7() {
    let mut context = Context::new();
    context.ensure_logic();
    let begin = context.symbol_count();
    let cmd = UntypedAst
        .parse_command_str(
            "(declare-datatypes ( (Color 0) ) (
                    ( ( red ) ( green ) ( blue ) ))
                )",
        )
        .unwrap();
    cmd.type_check(&mut context).unwrap();
    // 3 constructors + 1 shared `(_ is _)` tester + 3 `is-X` testers
    assert_eq!(begin + 7, context.symbol_count());
    UntypedAst
        .parse_term_str(
            "(forall ((x Color)) (exists ((y Int)) \
    (= y (match x ((red 1) (green 2) (blue 3) )))\
    ))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();
}

#[test]
#[cfg(feature = "is-x-tester")]
fn test_datatype8() {
    let mut context = Context::new();
    context.ensure_logic();
    let begin = context.symbol_count();
    let cmd = UntypedAst
        .parse_command_str(
            "(declare-datatypes ((Tree 1) (TreeList 1)) (
                    ; Tree
                    ( par ( X ) ( ( node ( value X ) ( children ( TreeList X )) )))
                    ; TreeList
                    ( par ( Y ) ( ( empty )
                    ( insert ( head ( Tree Y )) ( tail ( TreeList Y ))) ))))",
        )
        .unwrap();
    cmd.type_check(&mut context).unwrap();
    // Tree: 1 constructor + 2 selectors + 1 tester + 1 `is-X`;
    // TreeList: 2 constructors + 2 selectors + 1 tester + 2 `is-X`
    assert_eq!(begin + 12, context.symbol_count());
}

#[test]
fn test_datatype9() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmds = UntypedAst
        .parse_script_str(
            "
  		          (declare-datatype Color ((Blue) (Red)))
  		          (declare-const X Color)
  		          (assert (= X Blue))
  		          ",
        )
        .unwrap();
    cmds.type_check(&mut context).unwrap();
}

#[test]
fn test_datatype10() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmds = UntypedAst
        .parse_script_str(
            "
  		          (declare-datatype List (par (X) ( (nil) (cons (car X) (cdr (List X))) ) ))
  		          (declare-const foo (List Int))
  		          (assert (= foo (as nil (List Int))))
  		          ",
        )
        .unwrap();
    cmds.type_check(&mut context).unwrap();
}

#[test]
fn test_datatype11() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmds = UntypedAst
        .parse_script_str(
            "(declare-datatype List (par (X) ( (nil) (cons (car X) (cdr (List X))) ) ))
                (declare-fun append ((List Int) (List Int)) (List Int))
            ",
        )
        .unwrap();
    cmds.type_check(&mut context).unwrap();

    // tests from the spec, p29
    let t = UntypedAst
        .parse_term_str(
            "
    ( forall (( l1 ( List Int )) ( l2 ( List Int )))
        (= (append l1 l2)
           (match l1 (
             ( nil l2 )
             (( cons h t ) ( cons h ( append t l2 )))))))",
        )
        .unwrap();
    t.type_check(&mut context).unwrap();

    let t = UntypedAst
        .parse_term_str(
            "
    ( forall (( l1 ( List Int )) ( l2 ( List Int )))
        (= (append l1 l2)
           (match l1 (
             (( cons h t ) ( cons h ( append t l2 )))
              ( x l2 )))))",
        )
        .unwrap();
    t.type_check(&mut context).unwrap();

    UntypedAst
        .parse_script_str(
            "(declare-fun head ( (List Int) ) Int)

        (declare-fun tail ( (List Int) ) (List Int))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    UntypedAst
        .parse_term_str(
            "
    ( forall (( l ( List Int )))
        (= (head l)
           (match l (
             (( cons h _ ) h)
              ( _ 0 )))))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    UntypedAst
        .parse_term_str(
            "
    ( forall (( l ( List Int )))
        (= (tail l)
           (match l (
             (( cons _ t ) t)
              ( _ (as nil (List Int)) )))))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();
}

#[test]
fn test_datatype12() {
    let mut context = Context::new();
    context.ensure_logic();
    let cmds = UntypedAst
        .parse_script_str(
            "(declare-datatype List (par (X) ( (nil) (cons (car X) (cdr (List X))) ) ))
                (declare-const foo (List Int))
                (declare-const bar Int)",
        )
        .unwrap();
    cmds.type_check(&mut context).unwrap();

    // negative tests
    // 1. nested patterns don't parse
    assert!(
        UntypedAst
            .parse_term_str("(match foo ( ((cons h1 (cons h2 t)) true) (x false) ))")
            .is_err()
    );

    // 2. not enough arguments
    let t = UntypedAst
        .parse_term_str("(match foo ( ((cons h) true) (nil false) ))")
        .unwrap();
    assert!(t.type_check(&mut context).is_err());

    // 3. too many arguments
    let t = UntypedAst
        .parse_term_str("(match foo ( ((cons h t x) true) (nil false) ))")
        .unwrap();
    assert!(t.type_check(&mut context).is_err());

    // 4. undefined constructor
    let t = UntypedAst
        .parse_term_str("(match foo ( ((cons h t) true) ((foo x) false) ))")
        .unwrap();
    assert!(t.type_check(&mut context).is_err());

    // 5. uncovered branches
    let t = UntypedAst
        .parse_term_str("(match foo ( ((cons h t) true) ))")
        .unwrap();
    assert!(t.type_check(&mut context).is_err());

    // 6. bad match on non-datatype
    let t = UntypedAst
        .parse_term_str("(match bar ( (x true) ))")
        .unwrap();
    assert!(t.type_check(&mut context).is_err());
}

#[test]
fn test_datatype13() {
    let mut context = Context::new();
    context.ensure_logic();
    assert!(
        UntypedAst
            .parse_script_str(
                "\
        (declare-datatype Option-int ((none) (some (value Int))))
        (declare-datatype Option-bool ((none) (some (value Bool))))
    ",
            )
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );
}

#[test]
fn test_bv1() {
    let mut context = Context::new();
    context.set_ctx_logic("QF_BV").unwrap();
    let cmd = UntypedAst
        .parse_command_str("(define-fun foo () (_ BitVec 2) (_ bv3 2))")
        .unwrap();
    cmd.type_check(&mut context).unwrap();
}

#[test]
fn test_bv2() {
    let mut context = Context::new();
    context.set_ctx_logic("QF_BV").unwrap();
    let cmd = UntypedAst
        .parse_command_str("(define-fun foo () (_ BitVec 10) (_ bv3 10))")
        .unwrap();
    cmd.type_check(&mut context).unwrap();
}

#[test]
fn test_bv3() {
    let mut context = Context::new();
    context.set_ctx_logic("QF_BV").unwrap();
    let cmd = UntypedAst
        .parse_command_str("(define-fun foo () (_ BitVec 2) (_ bv4 2))")
        .unwrap();
    // 4 cannot be fit into 2 bits
    assert!(cmd.type_check(&mut context).is_err());
}

#[test]
fn test_bv5() {
    let mut context = Context::new();
    context.set_ctx_logic("QF_BV").unwrap();
    let cmd = UntypedAst
        .parse_command_str("(declare-const foo (_ BitVec 0))")
        .unwrap();
    // bit vector cannot be 0 bit
    assert!(cmd.type_check(&mut context).is_err());
}

#[test]
fn test_bv6() {
    let mut context = Context::new();
    context.set_ctx_logic("QF_BV").unwrap();
    let cmd = UntypedAst
        .parse_command_str("(define-fun foo () (_ BitVec 2) (_ bv4 0))")
        .unwrap();
    // bit length mismatch
    assert!(cmd.type_check(&mut context).is_err());
}

#[test]
fn test_bv7() {
    let mut context = Context::new();
    context.set_ctx_logic("QF_BV").unwrap();
    let cmd = UntypedAst
        .parse_command_str("(define-fun foo () (_ BitVec 2) (_ bv4 3))")
        .unwrap();
    // bit length mismatch
    assert!(cmd.type_check(&mut context).is_err());
}

#[test]
fn test_bv8() {
    let mut context = Context::new();
    context.ensure_logic();
    UntypedAst
        .parse_script_str(
            "
    (declare-const foo (_ BitVec 20))
    (declare-const bar (_ BitVec 2))
    (declare-const baz (_ BitVec 20))
    ",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    let bv22 = context.bv_sort(UBig::from(22u8));
    let foo = context.typed_symbol("foo").unwrap();
    let bar = context.typed_symbol("bar").unwrap();
    let bv20 = foo.get_sort(&mut context);
    let bv2 = bar.get_sort(&mut context);
    let bv1 = context.bv_sort(UBig::from(1u8));
    let bool = context.bool_sort();
    let int = context.int_sort();

    // concat is special: it accumulates the lengths, and takes two arguments at least
    assert!(
        UntypedAst
            .parse_term_str("(concat foo)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    let t = UntypedAst
        .parse_term_str("(concat foo bar)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv22);

    let t = UntypedAst
        .parse_term_str("(concat foo bar baz)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let bv42 = context.bv_sort(UBig::from(42u8));
    assert_eq!(t.get_sort(&mut context), bv42);

    assert!(
        UntypedAst
            .parse_term_str("(concat foo bar 1 baz)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    let t = UntypedAst
        .parse_term_str("((_ extract 10 2) foo)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let bv9 = context.bv_sort(UBig::from(9u8));
    assert_eq!(t.get_sort(&mut context), bv9);

    assert!(
        UntypedAst
            .parse_term_str("((_ extract 10 2) bar)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // unsigned integer underflow during TC!
    assert!(
        UntypedAst
            .parse_term_str("((_ extract 2 10) foo)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // marginally safe
    let t = UntypedAst
        .parse_term_str("((_ extract 10 10) foo)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv1);

    // create bit vector size 0!
    assert!(
        UntypedAst
            .parse_term_str("((_ extract 10 11) foo)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    let t = UntypedAst
        .parse_term_str("(bvnot foo)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv20);

    // wrong number of arguments
    assert!(
        UntypedAst
            .parse_term_str("(bvnot foo bar)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // bvand is chainable
    let t = UntypedAst
        .parse_term_str("(bvand bar bar bar bar)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv2);
    assert!(
        UntypedAst
            .parse_term_str("(bvadd foo bar)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // bv length mismatch
    assert!(
        UntypedAst
            .parse_term_str("(bvshl foo bar)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    let t = UntypedAst
        .parse_term_str("(bvshl foo baz)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv20);

    // wrong number of arguments
    assert!(
        UntypedAst
            .parse_term_str("(bvshl foo)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    assert!(
        UntypedAst
            .parse_term_str("(bvshl foo baz baz)")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    let t = UntypedAst
        .parse_term_str("(bvnego foo)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bool);

    let t = UntypedAst
        .parse_term_str("(bvsaddo foo baz)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bool);

    let t = UntypedAst
        .parse_term_str("(ubv_to_int foo)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), int);
    let t = UntypedAst
        .parse_term_str("(bv2int foo)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), int);

    let t = UntypedAst
        .parse_term_str("((_ int_to_bv 20) 1000)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv20);

    let t = UntypedAst
        .parse_term_str("(bvcomp foo baz)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv1);

    let t = UntypedAst
        .parse_term_str("((_ repeat 10) bar)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv20);

    let t = UntypedAst
        .parse_term_str("((_ zero_extend 18) bar)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv20);

    let t = UntypedAst
        .parse_term_str("((_ zero_extend 19) bar)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_ne!(t.get_sort(&mut context), bv20);

    let t = UntypedAst
        .parse_term_str("((_ rotate_left 10) bar)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv2);

    let t = UntypedAst
        .parse_term_str("((_ rotate_left 100) baz)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    assert_eq!(t.get_sort(&mut context), bv20);
}

#[test]
fn test_rejected_2_7_features() {
    assert!(
        UntypedAst
            .parse_term_str("(lambda ((x Int)) (and (<= 0 x) (<= x 9)))")
            .is_err()
    );
    assert!(
        UntypedAst
            .parse_command_str("(declare-sort-parameter foobar)")
            .is_err()
    );
}

#[test]
fn test_fresh_vars() {
    let mut context = Context::new();
    context.ensure_logic();

    let x = context.fresh_x();
    assert_eq!(x.inner(), "x-0");
    // counter should be 0; not incremented

    UntypedAst
        .parse_script_str("(declare-const y-0 Int)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let y = context.fresh_var("y");
    assert_eq!(y.inner(), "y-1");
    // y0 has been declared, so y-1 is returned, counter is 1

    let y = context.fresh_var("y");
    assert_eq!(y.inner(), "y-2");
    // now the counter is 2.

    UntypedAst
        .parse_term_str("(forall ((z-2 Int)) (exists ((z-3 Real)) (= (to_real z-2) z-3)))")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    // now z2 and z3 are used, so the next is z4
    let z = context.fresh_var("z");
    assert_eq!(z.inner(), "z-4");
}

#[test]
fn test_check_sat_assuming() {
    let mut context = Context::new();
    context.ensure_logic();

    // negative; 1 is not a boolean
    assert!(
        UntypedAst
            .parse_command_str("(check-sat-assuming ( 1 ))")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // positive cases; two booleans
    UntypedAst
        .parse_command_str("(check-sat-assuming ( true ))")
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    UntypedAst
        .parse_command_str("(check-sat-assuming ( false ))")
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    UntypedAst
        .parse_script_str(
            "
        (declare-const x Real)
        (declare-const y Real)",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    // (+ x 1) is not boolean
    assert!(
        UntypedAst
            .parse_command_str("(check-sat-assuming ( (+ x 1) ))")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // all terms must be boolean
    assert!(
        UntypedAst
            .parse_command_str("(check-sat-assuming ( false (+ x 1) ))")
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // all boolean; good
    UntypedAst
        .parse_command_str("(check-sat-assuming ( (= (+ x 1) y) ))")
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    UntypedAst
        .parse_command_str("(check-sat-assuming ( (= (+ x 1) y) (< y x) ))")
        .unwrap()
        .type_check(&mut context)
        .unwrap();
}

#[test]
fn test_named_annotations() {
    let mut context = Context::new();
    context.ensure_logic();

    UntypedAst
        .parse_script_str(
            "
        (declare-const x Real)
        (declare-const y Real)",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    UntypedAst
        .parse_script_str(
            "
        (assert (! (> x y) :named foo))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    let t = context.typed_symbol("foo").unwrap();
    assert!(t.get_sort(&mut context).is_bool());

    // foo is used
    assert!(
        UntypedAst
            .parse_script_str(
                "
        (assert (! (>= x y) :named foo))",
            )
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // two named in one annotation are rejected
    assert!(
        UntypedAst
            .parse_script_str(
                "
        (assert (! (< x y) :named bar :named baz))",
            )
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );

    // nested also works
    UntypedAst
        .parse_script_str(
            "
        (assert (! (! (= x y) :named bar1) :named baz1))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    let t = context.typed_symbol("bar1").unwrap();
    assert!(t.get_sort(&mut context).is_bool());
    let t = context.typed_symbol("baz1").unwrap();
    assert!(t.get_sort(&mut context).is_bool());

    // not top level :named is rejected
    assert!(
        UntypedAst
            .parse_script_str(
                "
        (assert (distinct (! x :named xxx) y))",
            )
            .unwrap()
            .type_check(&mut context)
            .is_err()
    );
    assert!(context.typed_symbol("xxx").is_err());
}

fn test_main() -> TC<()> {
    let mut context = Context::new();
    context.set_ctx_logic("ALL").unwrap();

    UntypedAst
        .parse_script_str("(declare-const foo Int) (declare-const bar Int)")
        .unwrap()
        .type_check(&mut context)?;

    let var = context.typed_symbol("foo")?;
    let int_sort = context.wf_sort("Int")?;
    assert_eq!(var.to_string(), "foo");
    assert_eq!(var.get_sort(&mut context), int_sort);

    let mut q_ctx = context.build_quantifier()?;
    q_ctx
        .extend("x", int_sort.clone())?
        .extend("y", int_sort.clone())?;
    // commutativity of addition
    let xy = UntypedAst
        .parse_term_str("(+ x y)")
        .unwrap()
        .type_check(&mut q_ctx)?;
    assert_eq!(xy.to_string(), "(+ x y)");
    let x = q_ctx.typed_symbol("x")?;
    let y = q_ctx.typed_symbol("y")?;
    let yx = q_ctx.typed_simp_app("+", [y, x])?;
    assert_eq!(yx.to_string(), "(+ y x)");
    let eq = q_ctx.typed_eq(xy, yx)?;
    let comm = q_ctx.typed_forall(eq)?;
    assert_eq!(
        comm.to_string(),
        "(forall ((x Int) (y Int)) (= (+ x y) (+ y x)))"
    );
    Ok(())
}

#[test]
fn do_test() {
    test_main().unwrap()
}

fn cannot_add_symbol(context: &mut Context, sym: &str) {
    let sym = context.allocate_symbol(sym);
    assert!(context.can_add_symbol(&sym).is_err());
}

#[test]
fn test_special_symbols() {
    let mut context = Context::new();
    for sym in yaspar::tokens::SPECIAL_SYMBOLS.keys() {
        cannot_add_symbol(&mut context, sym);
    }
    cannot_add_symbol(&mut context, "and");
    cannot_add_symbol(&mut context, "or");
    cannot_add_symbol(&mut context, "not");
    cannot_add_symbol(&mut context, "=>");
    cannot_add_symbol(&mut context, "=");
    cannot_add_symbol(&mut context, "ite");
    cannot_add_symbol(&mut context, "distinct");
}

#[test]
fn test_build_fun_context() {
    let mut ctx = Context::new();
    ctx.ensure_logic();

    let int = ctx.int_sort();
    let mut f_ctx = ctx
        .build_fun_out_sort("add", [("x", int.clone()), ("y", int.clone())], int)
        .unwrap();
    let x = f_ctx.typed_symbol("x").unwrap();
    let y = f_ctx.typed_symbol("y").unwrap();
    let body = f_ctx.typed_simp_app("+", [x, y]).unwrap();
    let cmd = f_ctx.typed_define_fun(body).unwrap();

    assert_eq!(
        cmd.to_string(),
        "(define-fun add ((x Int) (y Int)) Int (+ x y))"
    );
}

#[test]
fn test_build_fun_with_quantifier() {
    let mut ctx = Context::new();
    ctx.ensure_logic();

    let int = ctx.int_sort();
    let bool = ctx.bool_sort();
    let mut f_ctx = ctx
        .build_fun_out_sort("is_positive", [("x", int)], bool)
        .unwrap();
    let body = UntypedAst
        .parse_term_str("(> x 0)")
        .unwrap()
        .type_check(&mut f_ctx)
        .unwrap();
    let cmd = f_ctx.typed_define_fun(body).unwrap();

    assert_eq!(
        cmd.to_string(),
        "(define-fun is_positive ((x Int)) Bool (> x 0))"
    );
}

#[test]
fn test_build_matching_context() {
    let mut ctx = Context::new();
    UntypedAst
        .parse_script_str(
            r#"
        (set-logic ALL)
        (declare-datatype Option ((none) (some (value Int))))
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let option = ctx.wf_sort("Option").unwrap();
    let mut q_ctx = ctx.build_quantifier_with_domain([("o", option)]).unwrap();
    let o = q_ctx.typed_symbol("o").unwrap();
    let zero = q_ctx.numeral(UBig::from(0u8)).unwrap();
    let mut m_ctx = q_ctx.build_matching(o).unwrap();

    let none_ctx = m_ctx.build_arm_nullary("none").unwrap();
    none_ctx.typed_arm(zero.clone()).unwrap();

    let mut some_ctx = m_ctx.build_arm("some", [Some("v")]).unwrap();
    let v = some_ctx.typed_symbol("v").unwrap();
    some_ctx.typed_arm(v).unwrap();

    let match_term = m_ctx.typed_matching().unwrap();
    let eq = q_ctx.typed_eq(match_term, zero).unwrap();
    let forall = q_ctx.typed_forall(eq).unwrap();

    assert_eq!(
        forall.to_string(),
        "(forall ((o Option)) (= (match o ((none 0) ((some v) v))) 0))"
    );
}

#[test]
fn test_matching_get_constructors() {
    let mut ctx = Context::new();
    UntypedAst
        .parse_script_str(
            r#"
        (set-logic ALL)
        (declare-datatype Color ((red) (green) (blue)))
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let color = ctx.wf_sort("Color").unwrap();
    let mut q_ctx = ctx.build_quantifier_with_domain([("c", color)]).unwrap();
    let c = q_ctx.typed_symbol("c").unwrap();
    let mut m_ctx = q_ctx.build_matching(c).unwrap();

    let ctors = m_ctx.get_constructors();
    assert_eq!(ctors.len(), 3);

    assert!(m_ctx.is_constructor(&"red"));
    assert!(m_ctx.is_constructor(&"green"));
    assert!(m_ctx.is_constructor(&"blue"));
    assert!(!m_ctx.is_constructor(&"yellow"));
}

#[test]
fn test_fun_context_with_let() {
    let mut ctx = Context::new();
    ctx.ensure_logic();

    let int = ctx.int_sort();
    let mut f_ctx = ctx
        .build_fun_out_sort("compute", [("x", int.clone()), ("y", int.clone())], int)
        .unwrap();
    let x = f_ctx.typed_symbol("x").unwrap();
    let y = f_ctx.typed_symbol("y").unwrap();
    let sum = f_ctx.typed_simp_app("+", [x.clone(), y.clone()]).unwrap();
    let mut let_ctx = f_ctx.build_let([("z", sum)]).unwrap();
    let z = let_ctx.typed_symbol("z").unwrap();
    let body = let_ctx.typed_simp_app("*", [z, x]).unwrap();
    let let_term = let_ctx.typed_let(body);
    let cmd = f_ctx.typed_define_fun(let_term).unwrap();

    assert_eq!(
        cmd.to_string(),
        "(define-fun compute ((x Int) (y Int)) Int (let ((z (+ x y))) (* z x)))"
    );
}

#[test]
fn test_fun_context_with_quantifier() {
    let mut ctx = Context::new();
    ctx.ensure_logic();

    let int = ctx.int_sort();
    let bool = ctx.bool_sort();
    let mut f_ctx = ctx
        .build_fun_out_sort("all_positive", [("x", int)], bool)
        .unwrap();
    let mut q_ctx = f_ctx.build_quantifier().unwrap();
    let cmp = UntypedAst
        .parse_term_str("(> x 0)")
        .unwrap()
        .type_check(&mut q_ctx)
        .unwrap();
    let forall = q_ctx.typed_forall(cmp).unwrap();
    let cmd = f_ctx.typed_define_fun(forall).unwrap();

    assert_eq!(
        cmd.to_string(),
        "(define-fun all_positive ((x Int)) Bool (forall () (> x 0)))"
    );
}

#[test]
fn test_fun_context_with_matching() {
    let mut ctx = Context::new();
    UntypedAst
        .parse_script_str(
            r#"
        (set-logic ALL)
        (declare-datatype Bool2 ((true2) (false2)))
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let bool2 = ctx.wf_sort("Bool2").unwrap();
    let int = ctx.int_sort();
    let mut f_ctx = ctx
        .build_fun_out_sort("bool2_to_int", [("b", bool2)], int)
        .unwrap();
    let b = f_ctx.typed_symbol("b").unwrap();
    let one = f_ctx.numeral(UBig::from(1u8)).unwrap();
    let zero = f_ctx.numeral(UBig::from(0u8)).unwrap();
    let mut m_ctx = f_ctx.build_matching(b).unwrap();

    let true_ctx = m_ctx.build_arm_nullary("true2").unwrap();
    true_ctx.typed_arm(one).unwrap();

    let false_ctx = m_ctx.build_arm_nullary("false2").unwrap();
    false_ctx.typed_arm(zero).unwrap();

    let match_term = m_ctx.typed_matching().unwrap();
    let cmd = f_ctx.typed_define_fun(match_term).unwrap();

    assert_eq!(
        cmd.to_string(),
        "(define-fun bool2_to_int ((b Bool2)) Int (match b ((true2 1) (false2 0))))"
    );
}

#[test]
fn test_matching_scrutinee_sort() {
    let mut ctx = Context::new();
    UntypedAst
        .parse_script_str(
            r#"
        (set-logic ALL)
        (declare-datatype Color ((red) (green)))
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let color = ctx.wf_sort("Color").unwrap();
    let mut q_ctx = ctx
        .build_quantifier_with_domain([("c", color.clone())])
        .unwrap();
    let c = q_ctx.typed_symbol("c").unwrap();
    let mut m_ctx = q_ctx.build_matching(c).unwrap();

    let sort = m_ctx.scrutinee_sort();
    assert_eq!(sort.to_string(), "Color");
}

#[test]
fn test_matching_is_covered() {
    let mut ctx = Context::new();
    UntypedAst
        .parse_script_str(
            r#"
        (set-logic ALL)
        (declare-datatype Bit ((zero) (one)))
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let bit = ctx.wf_sort("Bit").unwrap();
    let mut q_ctx = ctx.build_quantifier_with_domain([("b", bit)]).unwrap();
    let b = q_ctx.typed_symbol("b").unwrap();
    let val = q_ctx.numeral(UBig::from(0u8)).unwrap();
    let mut m_ctx = q_ctx.build_matching(b).unwrap();

    assert!(!m_ctx.is_covered());

    let zero_ctx = m_ctx.build_arm_nullary("zero").unwrap();
    zero_ctx.typed_arm(val.clone()).unwrap();

    assert!(!m_ctx.is_covered());

    let one_ctx = m_ctx.build_arm_nullary("one").unwrap();
    one_ctx.typed_arm(val).unwrap();

    assert!(m_ctx.is_covered());
}

#[test]
fn test_matching_get_unseen_constructors() {
    let mut ctx = Context::new();
    UntypedAst
        .parse_script_str(
            r#"
        (set-logic ALL)
        (declare-datatype Tri ((a) (b) (c)))
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let tri = ctx.wf_sort("Tri").unwrap();
    let a_sym = ctx.allocate_symbol("a");
    let mut q_ctx = ctx.build_quantifier_with_domain([("t", tri)]).unwrap();
    let t = q_ctx.typed_symbol("t").unwrap();
    let val = q_ctx.numeral(UBig::from(0u8)).unwrap();
    let mut m_ctx = q_ctx.build_matching(t).unwrap();

    assert_eq!(m_ctx.get_unseen_constructors().len(), 3);

    let a_ctx = m_ctx.build_arm_nullary("a").unwrap();
    a_ctx.typed_arm(val).unwrap();

    let unseen = m_ctx.get_unseen_constructors();
    assert_eq!(unseen.len(), 2);
    assert!(!unseen.contains(&a_sym));
}

#[test]
fn test_get_value_empty() {
    let script = r"
(set-logic QF_LIA)
(get-value ())
";
    assert!(UntypedAst.parse_script_str(script).is_err());
}

#[test]
fn test_get_value_basic() {
    let script = r"
(set-logic QF_LIA)
(declare-const x Int)
(get-value (x))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());
}

#[test]
fn test_get_value_quantified_var() {
    let script = r"
(set-logic LIA)
(declare-const x Int)
(assert (forall ((y Int)) (> (+ x y) 0)))
(get-value (y))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());
}

#[test]
fn test_get_value_quantified_term() {
    let script = r"
(set-logic LIA)
(declare-const x Int)
(get-value ((forall ((y Int)) (> y x))))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());
}

#[test]
fn test_get_value_exists_term() {
    let script = r"
(set-logic LIA)
(declare-const a Int)
(get-value ((exists ((b Int)) (= b a))))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());
}

#[test]
fn test_get_value_nested_quantifier() {
    let script = r"
(set-logic LIA)
(declare-const x Int)
(get-value ((and (> x 0) (forall ((y Int)) (< y x)))))
";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut ctx).is_err());
}

/// Test that quantifier variable names containing `\` are rejected.
#[test]
fn test_quantifier_rejects_invalid_symbol_chars() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    let int = ctx.int_sort();
    // `\` is not allowed in a symbol name via checked API
    let result = ctx.build_quantifier_with_domain([("ba\\d", int)]);
    assert!(result.is_err());
}

/// Test that match arm variable names containing `\` are rejected.
#[test]
fn test_match_arm_rejects_invalid_symbol_chars() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    UntypedAst
        .parse_script_str(
            r#"
        (declare-datatype Opt ((none) (some (val Int))))
        (declare-const o Opt)
    "#,
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let o = ctx.typed_symbol("o").unwrap();
    let mut m_ctx = ctx.build_matching(o).unwrap();
    // Try to build an arm with an invalid variable name containing backslash
    let result = m_ctx.build_arm("some", [Some("x\\y")]);
    assert!(result.is_err());
}

/// Test that sort names containing `\` are rejected.
#[test]
fn test_sort_rejects_invalid_symbol_chars() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    let sym = ctx.allocate_symbol("Bad\\Sort");
    let result = ctx.can_add_sort(&sym);
    assert!(result.is_err());
}

/// Test that `is` cannot be used as a symbol name when datatypes are supported.
#[test]
fn test_is_symbol_rejected() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    let result = ctx.typed_symbol("is");
    // "is" is not a declared symbol, so this should fail
    assert!(result.is_err());
}

/// Regression test: the datatype emptiness checker must be order-independent.
///
/// Datatypes:
///   A = mkA(getB: B) | baseA   -- non-empty (has base case `baseA`)
///   B = mkB(getA: A)           -- non-empty (because A is)
/// Both are genuinely inhabited, so type-checking MUST always succeed.
///
/// A prior implementation broke the A/B recursive cycle by *assuming* the
/// on-stack sort was empty and then cached the result derived under that
/// assumption as final. When the checker (iterating a `HashMap`, i.e. random
/// order) happened to visit `A` before `B`, it finalized `B = empty` under the
/// temporary "A is empty" assumption and cached it; the later visit to `B` read
/// that stale value and wrongly reported `B` empty. The verdict thus depended
/// on HashMap iteration order, so a single check was ~50/50.
///
/// We run many iterations (a fresh `Context` => fresh HashMap seed each time)
/// and assert the checker never wrongly rejects this valid datatype.
#[test]
fn test_mutual_datatype_emptiness_order_independent() {
    const SCRIPT: &str = "(set-logic ALL)
         (declare-datatypes ((A 0) (B 0))
           (((mkA (getB B)) (baseA))
            ((mkB (getA A)))))";
    const ITERS: usize = 500;

    let mut failures = Vec::new();
    for i in 0..ITERS {
        let mut ctx = Context::new();
        let r = UntypedAst
            .parse_script_str(SCRIPT)
            .unwrap()
            .type_check(&mut ctx);
        if let Err(e) = r {
            failures.push((i, e));
        }
    }

    assert!(
        failures.is_empty(),
        "valid mutually-recursive datatypes were wrongly rejected in {}/{} runs \
         (order-dependent emptiness bug). First failure: {:?}",
        failures.len(),
        ITERS,
        failures.first(),
    );
}

#[test]
fn test_reserved_symbol_prefixes() {
    // symbols beginning with `@` or `.` are reserved for solvers (§3.1); issue #171
    for decl in [
        "(declare-const @x Int)",
        "(declare-const .y Int)",
        "(declare-const |@x| Int)",
        "(declare-fun @f (Int) Int)",
        "(define-fun .g () Int 0)",
        "(declare-sort @S 0)",
        "(define-sort .T () Int)",
        "(declare-datatype D ((@c)))",
    ] {
        let script = format!("(set-logic ALL){decl}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        // some declarations report a generic "cannot be added" instead of the reason
        assert!(
            cs.type_check(&mut Context::new()).is_err(),
            "{decl} was accepted"
        );
    }

    // only the first character is reserved
    let script = "(set-logic ALL)(declare-const x@ Int)(declare-const x.y Int)(declare-const $generated@@18 Int)";
    let cs = UntypedAst.parse_script_str(script).unwrap();
    assert!(cs.type_check(&mut Context::new()).is_ok());
}

#[test]
fn test_match_arm_sorts() {
    // all arms of a match must have the same sort; issue #159
    let script: String = r"
(set-logic ALL)
(declare-datatype Lst (par (X) ((nil) (cons (hd X) (tl (Lst X))))))
(declare-const l (Lst Int))
(declare-const y Int)
(assert (= y (match l ((nil 0) ((cons h t) h)))))"
        .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    assert!(cs.type_check(&mut ctx).is_ok());

    let script: String = r"
(set-logic ALL)
(declare-datatype Lst (par (X) ((nil) (cons (hd X) (tl (Lst X))))))
(declare-const l (Lst Int))
(assert (match l ((nil 0) ((cons h t) true))))"
        .into();
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(&script).unwrap();
    let err = cs.type_check(&mut ctx).unwrap_err();
    assert!(err.contains("Int is expected for true"), "{err}");
}

#[test]
fn test_empty_match_is_rejected() {
    // the parser rejects `(match l ())`, but the unchecked API can still build it
    let script = r"
(set-logic ALL)
(declare-datatype Lst (par (X) ((nil) (cons (hd X) (tl (Lst X))))))
(declare-const l (Lst Int))";
    let mut ctx = Context::new();
    let cs = UntypedAst.parse_script_str(script).unwrap();
    cs.type_check(&mut ctx).unwrap();
    let l = ctx.typed_symbol("l").unwrap();
    let t = ctx.matching(l, vec![]);
    let err = t.type_check(&mut ctx).unwrap_err();
    assert!(err.contains("at least one arm"), "{err}");
}

/// The type checker and the `MatchContext` builder share their checks on a `match`, so they
/// report each mistake in the same words.
#[test]
fn test_match_errors_agree_with_the_builder() {
    let decls = r"
(set-logic ALL)
(declare-datatype Lst (par (X) ((nil) (cons (hd X) (tl (Lst X))))))
(declare-const l (Lst Int))";
    let context = || {
        let mut ctx = Context::new();
        let cs = UntypedAst.parse_script_str(decls).unwrap();
        cs.type_check(&mut ctx).unwrap();
        ctx
    };
    // the message without the locations the parser adds, e.g. `1:2-1:5`
    let checked = |src: &str| -> String {
        let mut ctx = context();
        let t = UntypedAst.parse_term_str(src).unwrap();
        let e = t.type_check(&mut ctx).unwrap_err();
        let is_location = |w: &str| {
            w.contains(':')
                && w.chars()
                    .all(|c| c.is_ascii_digit() || c == ':' || c == '-')
        };
        e.split(' ')
            .map(|w| {
                let core = w.trim_end_matches('!');
                if is_location(core) {
                    &w[core.len()..]
                } else {
                    w
                }
            })
            .filter(|w| !w.is_empty())
            .collect::<Vec<_>>()
            .join(" ")
            .replace(" !", "!")
    };

    // not a constructor
    let mut ctx = context();
    let l = ctx.typed_symbol("l").unwrap();
    let mut m = ctx.build_matching(l).unwrap();
    let built = m.build_arm("snoc", [None]).err().unwrap();
    assert_eq!(checked("(match l (((snoc x) 0) (_ 1)))"), built);

    // arity
    let mut ctx = context();
    let l = ctx.typed_symbol("l").unwrap();
    let mut m = ctx.build_matching(l).unwrap();
    let built = m.build_arm("cons", [Some("h")]).err().unwrap();
    assert_eq!(checked("(match l (((cons h) 0) (_ 1)))"), built);
    assert!(
        built.contains("expects 2 argument(s), but 1 are given"),
        "{built}"
    );

    // exhaustiveness
    let mut ctx = context();
    let l = ctx.typed_symbol("l").unwrap();
    let zero = ctx.numeral(0u8.into()).unwrap();
    let mut m = ctx.build_matching(l).unwrap();
    m.build_arm_nullary("nil").unwrap().typed_arm(zero).unwrap();
    let built = m.typed_matching().unwrap_err();
    assert_eq!(checked("(match l ((nil 0)))"), built);
    assert!(
        built.contains("arms for constructors cons are needed"),
        "{built}"
    );

    // a pattern variable must be a valid symbol, as in the builder
    let err = checked("(match l ((nil 0) ((cons @h t) 1)))");
    assert!(err.contains("reserved"), "{err}");
    let err = checked("(match l ((nil 0) (.x 1)))");
    assert!(err.contains("reserved"), "{err}");
    let mut ctx = context();
    let l = ctx.typed_symbol("l").unwrap();
    let mut m = ctx.build_matching(l).unwrap();
    let built = m.build_arm("cons", [Some("@h"), Some("t")]).err().unwrap();
    assert!(built.contains("reserved"), "{built}");

    // an empty match, which only the builder can produce
    let mut ctx = context();
    let l = ctx.typed_symbol("l").unwrap();
    let m = ctx.build_matching(l).unwrap();
    let built = m.typed_matching().unwrap_err();
    assert!(built.contains("at least one arm"), "{built}");
}

/// Every name a script binds, not only the ones it declares, must be a valid symbol.
#[test]
fn test_binders_are_valid_symbols() {
    let rejected = [
        "(assert (let ((@x 1)) (> @x 0)))",
        "(assert (let ((|.x| 1)) (> |.x| 0)))",
        "(assert (forall ((@y Int)) (> @y 0)))",
        "(assert (exists ((.y Int)) (> .y 0)))",
        "(assert (forall ((bv1 (_ BitVec 4))) true))",
        "(assert (forall ((is Int)) (> is 0)))",
        "(define-fun f ((@a Int)) Int @a)",
        "(define-fun-rec g ((.a Int)) Int .a)",
        "(define-funs-rec ((h ((@a Int)) Int)) (@a))",
        "(define-sort S (@X) (Array @X @X))",
        "(define-sort T (BitVec) (Array BitVec BitVec))",
        "(declare-datatype D (par (@T) ((c (s @T)))))",
    ];
    for src in rejected {
        let script = format!("(set-logic ALL){src}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        assert!(
            cs.type_check(&mut Context::new()).is_err(),
            "{src} was accepted"
        );
    }
    // the reason is reported for the binders of terms
    let script = "(set-logic ALL)(assert (let ((@x 1)) (> @x 0)))";
    let err = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut Context::new())
        .unwrap_err();
    assert!(err.contains("reserved"), "{err}");

    let accepted = "(set-logic ALL)
(assert (let ((x@ 1)) (> x@ 0)))
(assert (forall ((x.y Int)) (> x.y 0)))
(define-fun f ((a Int)) Int a)
(define-sort S (X) (Array X X))
(declare-datatype D (par (T) ((c (s T)))))";
    let cs = UntypedAst.parse_script_str(accepted).unwrap();
    assert!(cs.type_check(&mut Context::new()).is_ok());
}

/// A context's dialect reaches every API that works in it: the script type checker, the builder
/// contexts and global substitution. ATSLIB rejects symbols of 512 characters or more, which
/// SMT-LIB accepts.
#[test]
fn test_dialect_reaches_every_api() {
    let long = "x".repeat(600);
    let decl = format!("(set-logic ALL)(declare-const {long} Int)");
    let bound = format!(
        "(set-logic ALL)(declare-datatype L ((nil) (cons (hd Int) (tl L))))(declare-const l L)
         (assert (match l ((nil true) ((cons {long} t) (> {long} 0)))))"
    );

    // the script type checker, for a declaration and for a pattern variable
    for script in [&decl, &bound] {
        let cs = UntypedAst.parse_script_str(script).unwrap();
        let mut smtlib = Context::<SmtLib>::new_dialect();
        assert!(cs.type_check(&mut smtlib).is_ok(), "{script}");
        let mut atslib = Context::<AtsLib>::new_dialect();
        assert!(cs.type_check(&mut atslib).is_err(), "{script}");
    }

    // a builder context, and type checking in it
    let mut atslib = Context::<AtsLib>::new_dialect();
    atslib.ensure_logic();
    let int = atslib.int_sort();
    assert!(
        atslib
            .build_quantifier_with_domain([(long.as_str(), int.clone())])
            .is_err()
    );
    let mut q = atslib.build_quantifier_with_domain([("x", int)]).unwrap();
    let x = q.typed_symbol("x").unwrap();
    let zero = UntypedAst
        .parse_term_str("0")
        .unwrap()
        .type_check(&mut q)
        .unwrap();
    let body = q.typed_simp_app(">", [x, zero]).unwrap();
    let forall = q.typed_forall(body).unwrap();
    assert_eq!(forall.to_string(), "(forall ((x Int)) (> x 0))");

    // global substitution
    let script = "(set-logic ALL)(define-fun two () Int 2)(assert (> two 1))";
    let mut atslib = Context::<AtsLib>::new_dialect();
    let cs = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut atslib)
        .unwrap();
    let ACommand::Assert(t) = cs[2].repr() else {
        panic!("not an assertion")
    };
    assert_eq!(t.gsubst_all(&mut atslib).to_string(), "(> 2 1)");
}

/// ATSLIB only supports the logic `ALL`.
#[test]
fn test_atslib_logic_is_all() {
    for (logic, ok) in [("ALL", true), ("QF_BV", false), ("QF_LIA", false)] {
        let script = format!("(set-logic {logic})");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        let mut atslib = Context::<AtsLib>::new_dialect();
        assert_eq!(cs.type_check(&mut atslib).is_ok(), ok, "{logic}");
        // SMT-LIB accepts them all
        let mut smtlib = Context::<SmtLib>::new_dialect();
        assert!(cs.type_check(&mut smtlib).is_ok(), "{logic}");
    }
    let mut atslib = Context::<AtsLib>::new_dialect();
    atslib.ensure_logic();
    assert_eq!(atslib.get_logic(), "ALL");
}

/// ATSLIB leaves some operators out of its theories, and keeps their names reserved; issue #181.
#[test]
fn test_atslib_unsupported_operators() {
    let check = |dialect_is_atslib: bool, script: &str| {
        let cs = UntypedAst.parse_script_str(script).unwrap();
        if dialect_is_atslib {
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
        } else {
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
        }
        .map(|_| ())
    };
    let decls = "(set-logic ALL)(declare-const b (_ BitVec 4))(declare-const s String)";

    // the example of the issue
    let used = format!("{decls}(assert (= (bvxor b b) #x0))");
    let err = check(true, &used).unwrap_err();
    assert!(err.contains("rejected/unsupported"), "{err}");
    assert!(check(false, &used).is_ok());
    let declared = "(set-logic ALL)(declare-fun bvxor () Bool)";
    let err = check(true, declared).unwrap_err();
    assert!(err.contains("already defined"), "{err}");

    // every unsupported operator is installed as rejected, and its name reserved
    for name in [
        "char",
        "str.replace_all",
        "str.replace_re",
        "str.replace_re_all",
        "str.from_code",
        "str.to_code",
        "str.is_digit",
        "bv2nat",
        "bv2int",
        "nat2bv",
        "int2bv",
        "bvnand",
        "bvnor",
        "bvxor",
        "bvxnor",
        "bvcomp",
        "bvashr",
        "bvusubo",
        "bvsdivo",
        "repeat",
        "sign_extend",
        "rotate_left",
        "rotate_right",
    ] {
        let mut atslib = Context::<AtsLib>::new_dialect();
        atslib.ensure_logic();
        let err = atslib.typed_symbol(name).unwrap_err();
        assert!(err.contains("rejected/unsupported"), "{name}: {err}");
        let sym = atslib.allocate_symbol(name);
        let err = atslib.can_add_symbol(&sym).unwrap_err();
        assert!(err.contains("already defined"), "{name}: {err}");
        // SMT-LIB supports it
        let mut smtlib = Context::<SmtLib>::new_dialect();
        smtlib.ensure_logic();
        let r = smtlib.typed_symbol(name);
        assert!(
            !r.as_ref().is_err_and(|e| e.contains("rejected")),
            "{name} is rejected in SMT-LIB: {r:?}"
        );
    }
    let indexed = format!("{decls}(assert (= (_ char #x41) s))");
    let err = check(true, &indexed).unwrap_err();
    assert!(err.contains("rejected/unsupported"), "{err}");
    assert!(check(false, &indexed).is_ok());

    // the operators ATSLIB keeps still work
    let kept = format!(
        "{decls}(assert (= (bvand b b) (bvor b b)))(assert (= (str.replace s s s) s))\
         (assert (= ((_ zero_extend 4) b) #x00))"
    );
    assert_eq!(check(true, &kept), Ok(()));

    // in SMT-LIB the names are not reserved outside their theory
    let elsewhere = "(set-logic QF_LIA)(declare-fun bvxor () Bool)";
    assert_eq!(check(false, elsewhere), Ok(()));
}

/// `:named` labels follow the decision (#162): in `assert` only, as a chain at the
/// top with one `:named` per annotation; in no other command; of any sort; with fresh names.
#[test]
fn test_named_annotations_only_at_top_of_assert() {
    fn check(body: &str) -> TC<Vec<Command>> {
        let script = format!(
            "(set-logic ALL) (declare-const p Bool) (declare-const q Bool) (declare-const x Int) \
             {body}"
        );
        UntypedAst
            .parse_script_str(&script)
            .unwrap()
            .type_check(&mut Context::new())
    }

    // accepted, and the names are defined for the commands that follow
    for body in [
        "(assert (! p :named a)) (assert a)",
        "(assert (! (! (and p q) :named a) :named b)) (assert (and a b))",
        "(assert (! (! (! (or p q) :named a) :named b) :named c)) (assert (and a b c))",
        "(assert (! (forall ((w Int)) (> w x)) :named a)) (assert a)",
        // other annotations below the chain
        "(assert (! (forall ((w Int)) (! (> w x) :pattern ((+ w 1)))) :named a))",
    ] {
        assert!(check(body).is_ok(), "{body}: {:?}", check(body));
    }

    // rejected: a label below the top of an assertion
    for body in [
        "(assert (and (! p :named a) true))",
        "(assert (distinct (! x :named a) 0))",
        "(assert (! (and (! p :named a) q) :named b))",
        "(assert (not (! (! p :named a) :named b)))",
        "(assert (forall ((w Int)) (! (> w 0) :named a)))",
        "(assert (let ((y p)) (! y :named a)))",
        "(assert (! (! p :named a) :foo))",
        "(assert (forall ((w Int)) (! (> w x) :pattern ((! (+ w 1) :named a)))))",
    ] {
        let err = check(body).unwrap_err();
        assert!(err.contains("only allowed at the top"), "{body}: {err}");
    }

    // rejected: a label sharing its annotation with another attribute
    for body in [
        "(assert (! p :named a :named b))",
        "(assert (! p :foo :named a))",
        "(assert (! (! p :named a :named b) :named c))",
    ] {
        let err = check(body).unwrap_err();
        assert!(err.contains("only attribute"), "{body}: {err}");
    }

    // rejected: a label in any other command
    for body in [
        "(define-fun f () Bool (! p :named a))",
        "(define-fun g ((y Int)) Bool (> (! x :named a) y))",
        "(define-fun-rec h ((y Int)) Int (! y :named a))",
        "(define-funs-rec ((h1 ((y Int)) Int) (h2 ((y Int)) Int)) (y (! (h1 y) :named a)))",
        "(define-const c Int (! x :named a))",
        "(check-sat-assuming ((! p :named a)))",
        "(get-value ((! x :named a)))",
    ] {
        let err = check(body).unwrap_err();
        assert!(err.contains("only allowed at the top"), "{body}: {err}");
    }

    // rejected: a name that is not fresh
    for body in [
        "(assert (! p :named q))",
        "(assert (! (! p :named a) :named a))",
        "(assert (! p :named a)) (assert (! q :named a))",
    ] {
        let err = check(body).unwrap_err();
        assert!(err.contains("cannot be added"), "{body}: {err}");
    }
}

/// Each label of a chain names the term it annotates, labels below it included.
#[test]
fn test_named_annotation_chain_defines_each_label() {
    let mut context = Context::new();
    let script = "(set-logic ALL) (declare-const x Int) (assert (! (! (> x 1) :named n) :named m))";
    UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    let n = context.typed_symbol("n").unwrap();
    assert_eq!(n.gsubst_all(&mut context).to_string(), "(> x 1)");
    let m = context.typed_symbol("m").unwrap();
    assert_eq!(
        m.gsubst_all(&mut context).to_string(),
        "(! (> x 1) :named n)"
    );
}

/// Of the variadic operators, only `and` and `or` take a single argument (#168); every other
/// `:left-assoc`, `:right-assoc`, `:chainable` and `:pairwise` operator takes two at least.
#[test]
fn test_unary_variadic_operators() {
    let decls = "(set-logic ALL)(declare-const p Bool)(declare-const x Int)(declare-const r Real)\
        (declare-const b (_ BitVec 4))(declare-const s String)\
        (define-const re RegLan (str.to_re \"a\"))";
    let check = |atslib: bool, t: &str| {
        let script = format!("{decls}(assert {t})");
        let cs = UntypedAst
            .parse_script_str(&script)
            .map_err(|e| format!("{e:?}"))?;
        if atslib {
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
        } else {
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
        }
        .map(|_| ())
    };
    for atslib in [false, true] {
        // accepted: `(and p)` and `(or p)` are `p`; `-` is also negation
        for t in ["(and p)", "(or p)", "(= (- x) x)", "(= (- r) r)"] {
            assert!(check(atslib, t).is_ok(), "{t}: {:?}", check(atslib, t));
        }
        for t in [
            "(xor p)",
            "(=> p)",
            "(= p)",
            "(distinct p)",
            "(= (+ x) x)",
            "(= (* x) x)",
            "(= (div x) x)",
            "(= (/ r) r)",
            "(< x)",
            "(<= r)",
            "(> x)",
            "(>= r)",
            "(= (bvand b) b)",
            "(= (bvor b) b)",
            "(= (bvadd b) b)",
            "(= (bvmul b) b)",
            "(= (concat b) b)",
            "(= (str.++ s) s)",
            "(str.< s)",
            "(str.<= s)",
            "(str.in_re s (re.++ re))",
            "(str.in_re s (re.union re))",
            "(str.in_re s (re.inter re))",
            "(str.in_re s (re.diff re))",
        ] {
            assert!(
                check(atslib, t).is_err(),
                "{t} is accepted (atslib: {atslib})"
            );
        }
        // two arguments are fine
        assert!(check(atslib, "(= (concat b b) #x00)").is_ok());
    }
}

/// The checked API agrees: `and` and `or` from one argument up, `=>` and `concat` from two.
#[test]
fn test_unary_variadic_operators_checked_api() {
    let mut context = Context::new();
    context.ensure_logic();
    let p = context.typed_constant(Constant::Bool(true)).unwrap();
    assert_eq!(
        context.typed_and([p.clone()]).unwrap().to_string(),
        "(and true)"
    );
    assert_eq!(
        context.typed_or([p.clone()]).unwrap().to_string(),
        "(or true)"
    );
    assert!(context.typed_xor([p.clone()]).is_err());
    assert!(context.typed_distinct([p.clone()]).is_err());
    assert!(context.typed_implies([], p.clone()).is_err());
    assert_eq!(
        context
            .typed_implies([p.clone()], p.clone())
            .unwrap()
            .to_string(),
        "(=> true true)"
    );
    let b = context
        .typed_constant(Constant::Hexadecimal(vec![0], 1))
        .unwrap();
    assert!(context.typed_simp_app("concat", [b.clone()]).is_err());
    assert!(context.typed_simp_app("concat", [b.clone(), b]).is_ok());
}

/// The string constant of the assertion `(assert (= s <literal>))` after type checking.
fn asserted_string<D: Dialect>(context: &mut Context<D>, literal: &str) -> String {
    let script = format!("(set-logic ALL) (declare-const s String) (assert (= s \"{literal}\"))");
    let cs = UntypedAst
        .parse_script_str(&script)
        .unwrap()
        .type_check(context)
        .unwrap();
    let ACommand::Assert(t) = cs[2].repr() else {
        panic!("not an assertion")
    };
    let ATerm::Eq(_, c) = t.repr() else {
        panic!("not an equation")
    };
    let ATerm::Constant(Constant::String(s), _) = c.repr() else {
        panic!("not a string")
    };
    s.inner().clone()
}

/// ATSLIB decodes `\u{…}` in the string literals of terms, and nothing else (#175); SMT-LIB keeps
/// them as written.
#[test]
fn test_string_unicode_escapes() {
    for (literal, atslib) in [
        (r"\u{48}I", "HI"),
        (r"\u{3bb}x", "λx"),
        (r"\u{1F600}", "😀"),
        (r"\u{5c}u{41}", r"\u{41}"),
        (r"\u{22}\u{22}", r#""""#),
        // kept as written
        (r"\u0041", r"\u0041"),
        (r"\u33yy", r"\u33yy"),
        (r"\u{2CA", r"\u{2CA"),
        (r"\u{30000}", r"\u{30000}"),
        (r"\u{d800}", r"\u{d800}"),
        (r"\n", r"\n"),
    ] {
        let mut ats = Context::<AtsLib>::new_dialect();
        assert_eq!(asserted_string(&mut ats, literal), atslib, "{literal}");
        let mut smt = Context::<SmtLib>::new_dialect();
        assert_eq!(asserted_string(&mut smt, literal), literal, "{literal}");
    }
}

/// The decoded literal is one character, as `str.len` sees it.
#[test]
fn test_string_unicode_escape_is_one_character() {
    let mut ats = Context::<AtsLib>::new_dialect();
    let script = r#"(set-logic ALL) (assert (= (str.len "\u{48}") 1)) (assert (= "\u{48}I" "HI"))"#;
    let cs = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ats)
        .unwrap();
    assert_eq!(cs[1].to_string(), r#"(assert (= (str.len "H") 1))"#);
    assert_eq!(cs[2].to_string(), r#"(assert (= "HI" "HI"))"#);
}

/// Strings outside terms keep their escapes: those of `echo` and of attributes.
#[test]
fn test_string_unicode_escapes_only_in_terms() {
    let mut ats = Context::<AtsLib>::new_dialect();
    let script = r#"(set-logic ALL) (set-info :source "\u{48}")
        (declare-const p Bool) (assert (! p :note "\u{48}"))"#;
    let cs = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ats)
        .unwrap();
    assert_eq!(cs[1].to_string(), r#"(set-info :source "\u{48}")"#);
    assert_eq!(cs[3].to_string(), r#"(assert (! p :note "\u{48}"))"#);
}

/// The checked API: `typed_escaped_string` decodes, for ATSLIB only; `typed_constant` takes the
/// characters themselves.
#[test]
fn test_typed_escaped_string() {
    let mut ats = Context::<AtsLib>::new_dialect();
    ats.set_ctx_logic("ALL").unwrap();
    let t = ats.typed_escaped_string(r"\u{48}IA").unwrap();
    assert_eq!(t.to_string(), r#""HIA""#);
    let raw = ats.allocate_str(r"\u{48}");
    let t = ats.typed_constant(Constant::String(raw)).unwrap();
    assert_eq!(t.to_string(), r#""\u{48}""#);
}

/// ATSLIB's `set-logic` takes `ALL` and nothing else, spelled exactly so (#178); with no
/// `set-logic`, the logic is `ALL`, set by the first command that needs one.
#[test]
fn test_atslib_set_logic() {
    let run = |script: &str| {
        let cs = UntypedAst.parse_script_str(script).unwrap();
        cs.type_check(&mut Context::<AtsLib>::new_dialect())
            .map(|_| ())
    };
    assert_eq!(run("(set-logic ALL)(declare-const x Int)"), Ok(()));
    for logic in ["all", "All", "QF_LIA", "QF_BV", "LIA"] {
        let err = run(&format!("(set-logic {logic})")).unwrap_err();
        assert!(err.contains("ATSLIB only supports ALL"), "{logic}: {err}");
    }
    // no `set-logic`: `ALL`
    let mut atslib = Context::<AtsLib>::new_dialect();
    UntypedAst
        .parse_script_str("(declare-const x Int)(declare-const s String)(assert (> x 0))")
        .unwrap()
        .type_check(&mut atslib)
        .unwrap();
    assert_eq!(atslib.get_logic(), "ALL");
    // and then the logic is set
    let err = run("(declare-const x Int)(set-logic ALL)").unwrap_err();
    assert!(err.contains("has been set"), "{err}");
}

/// Sorts have cases: a sort parameter is a `Var` with the id of its binder, `(_ BitVec n)` is
/// `BitVec`, `RegLan` is `RegLan`, and any other sort is an `App`.
#[test]
fn test_sort_cases() {
    let mut context = Context::new();
    context.ensure_logic();
    let parse =
        |context: &mut Context, s: &str| UntypedAst.parse_sort_str(s).unwrap().type_check(context);
    let bv = parse(&mut context, "(_ BitVec 4)").unwrap();
    assert!(matches!(bv.repr(), ASort::BitVec(n) if *n == UBig::from(4u8)));
    assert_eq!(bv.to_string(), "(_ BitVec 4)");
    let reglan = parse(&mut context, "RegLan").unwrap();
    assert!(matches!(reglan.repr(), ASort::RegLan) && reglan.is_reglan());
    let array = parse(&mut context, "(Array Int (_ BitVec 8))").unwrap();
    assert!(
        matches!(array.repr(), ASort::App(id, args) if id.symbol.inner() == "Array" && args.len() == 2)
    );
    // other indexed sorts are applications, which the type checker rejects
    assert!(parse(&mut context, "(_ Foo 3)").is_err());
    assert!(parse(&mut context, "(_ BitVec foo)").is_err());
    assert!(parse(&mut context, "(_ BitVec 4 4)").is_err());

    // parameters: a field of a parameter's sort is that parameter's `Var`
    UntypedAst
        .parse_script_str(
            "(declare-datatype L (par (X) ((nil) (cons (hd X) (tl (L X))))))\
             (declare-datatype P (par (X Y) ((pair (fst X) (snd Y)))))\
             (define-sort M (X) (Array X X))\
             (declare-const m (M Int))",
        )
        .unwrap()
        .type_check(&mut context)
        .unwrap();
    for (dt, field, param) in [("L", 0, "X"), ("P", 0, "X"), ("P", 1, "Y")] {
        let dt_sym = context.allocate_symbol(dt);
        let ASortDef::Datatype(dec) = context.get_sort_def(&dt_sym).unwrap() else {
            panic!("{dt} is not a datatype")
        };
        let ctor = dec.constructors.last().unwrap();
        let name = ctor.args[field].2.is_var().expect("a sort parameter");
        assert_eq!(name.inner(), param, "{dt}");
        assert!(dec.params.contains(name), "{dt}");
    }
    // `(L X)` is an application to the `Var`
    let dt_sym = context.allocate_symbol("L");
    let ASortDef::Datatype(dec) = context.get_sort_def(&dt_sym).unwrap() else {
        panic!("L is not a datatype")
    };
    let tl = &dec.constructors.last().unwrap().args[1].2;
    assert!(matches!(tl.repr(), ASort::App(_, args) if args[0].is_var().is_some()));
    // the alias's parameters are substituted away
    let m = context.typed_symbol("m").unwrap();
    assert_eq!(m.get_sort(&mut context).to_string(), "(Array Int Int)");
}

/// `RegLan` needs the theory of strings.
#[test]
fn test_reglan_needs_strings() {
    let cs = UntypedAst
        .parse_script_str("(set-logic QF_LIA)(declare-fun f (RegLan) Int)")
        .unwrap();
    assert!(cs.type_check(&mut Context::new()).is_err());
}

/// A bit vector is at most `2^31 - 1` bits wide (#183): declared, written as a literal, or
/// computed by an operator.
#[test]
fn test_bv_max_width() {
    let check = |body: &str| {
        let script = format!("(set-logic ALL){body}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        (
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
                .map(|_| ()),
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
                .map(|_| ()),
        )
    };
    for body in [
        "(declare-const b (_ BitVec 2147483647))",
        "(declare-const b (_ BitVec 1073741823))(assert (= (concat b b (_ bv0 1)) (concat b b #b0)))",
        "(declare-const b (_ BitVec 1))(assert (= ((_ zero_extend 2147483646) b) ((_ zero_extend 2147483646) b)))",
    ] {
        let (smt, ats) = check(body);
        assert!(smt.is_ok() && ats.is_ok(), "{body}: {smt:?} {ats:?}");
    }
    for body in [
        "(declare-const b (_ BitVec 2147483648))",
        "(declare-fun f ((_ BitVec 4294967296)) Bool)",
        "(assert (= (_ bv0 2147483648) (_ bv0 2147483648)))",
        "(declare-const b (_ BitVec 1073741824))(assert (= (concat b b) (concat b b)))",
        "(declare-const b (_ BitVec 1))(assert (= ((_ zero_extend 2147483647) b) ((_ zero_extend 2147483647) b)))",
        "(declare-const b (_ BitVec 1073741824))(assert (= ((_ repeat 2) b) ((_ repeat 2) b)))",
    ] {
        let (smt, ats) = check(body);
        assert!(smt.is_err(), "{body} is accepted by SMT-LIB");
        assert!(ats.is_err(), "{body} is accepted by ATSLIB");
    }
}

/// z3's `bv2nat`, `nat2bv` and `int2bv` are there with `z3-bv-funs` only (#172); ATSLIB reserves
/// them regardless.
#[test]
fn test_z3_bv_funs() {
    let run = |atslib: bool, body: &str| {
        let script =
            format!("(set-logic ALL)(declare-const b (_ BitVec 4))(declare-const x Int){body}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        if atslib {
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
                .map(|_| ())
        } else {
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
                .map(|_| ())
        }
    };
    let uses = [
        "(assert (= (bv2nat b) x))",
        "(assert (= ((_ nat2bv 4) x) b))",
        "(assert (= ((_ int2bv 4) x) b))",
    ];
    for t in uses {
        assert_eq!(run(false, t).is_ok(), cfg!(feature = "z3-bv-funs"), "{t}");
        let err = run(true, t).unwrap_err();
        assert!(err.contains("rejected"), "{t}: {err}");
    }
    // the standard names are always there
    assert_eq!(
        run(
            false,
            "(assert (= (ubv_to_int b) x))(assert (= ((_ int_to_bv 4) x) b))"
        ),
        Ok(())
    );
    // without the feature, SMT-LIB lets a script declare them
    if !cfg!(feature = "z3-bv-funs") {
        assert_eq!(run(false, "(declare-fun bv2nat () Int)"), Ok(()));
    }
}

/// Under `:global-declarations`, declarations survive `pop` and `reset-assertions`, and stay
/// declared (#160). It is set before the logic is, and ATSLIB starts with it set.
#[test]
fn test_global_declarations() {
    let run = |atslib: bool, script: &str| {
        let cs = UntypedAst.parse_script_str(script).unwrap();
        if atslib {
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
                .map(|_| ())
        } else {
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
                .map(|_| ())
        }
    };
    let global = "(set-option :global-declarations true)(set-logic ALL)";
    let popped = "(push 1)(declare-const x Int)(pop 1)";
    let reset = "(declare-const x Int)(declare-datatype D ((c (f Int))))(reset-assertions)";
    let uses = "(assert (> x 0))";
    let uses_dt = "(assert (> x 0))(assert (= (f (c 1)) 1))";

    // SMT-LIB with the option
    assert_eq!(run(false, &format!("{global}{popped}{uses}")), Ok(()));
    assert_eq!(run(false, &format!("{global}{reset}{uses_dt}")), Ok(()));
    let err = run(false, &format!("{global}{popped}(declare-const x Int)")).unwrap_err();
    assert!(err.contains("x"), "{err}");
    // and without it, the standard behaviour
    assert!(run(false, &format!("(set-logic ALL){popped}{uses}")).is_err());
    assert!(run(false, &format!("(set-logic ALL){reset}{uses}")).is_err());
    assert_eq!(
        run(
            false,
            &format!("(set-logic ALL){popped}(declare-const x Int)")
        ),
        Ok(())
    );
    // only before the logic, which a declaration sets too
    for script in [
        "(set-logic ALL)(set-option :global-declarations true)",
        "(declare-const y Int)(set-option :global-declarations true)",
    ] {
        let err = run(false, script).unwrap_err();
        assert!(err.contains(":global-declarations"), "{script}: {err}");
    }

    // ATSLIB starts with it set; it has no `push` and `pop` (#177)
    assert_eq!(
        run(true, &format!("(set-logic ALL){reset}{uses_dt}")),
        Ok(())
    );
    let unset = "(set-option :global-declarations false)(set-logic ALL)";
    assert!(run(true, &format!("{unset}{popped}{uses}")).is_err());
}

/// No variable or declared symbol can have a sort that mentions `RegLan` (#180): a regular
/// expression is a term, built by the operators of regular expressions, which `let`, `define-const`
/// and `define-fun`, all expanded, may take and name.
#[test]
fn test_reglan_not_bound() {
    let run = |atslib: bool, body: &str| {
        let script = format!("(set-logic ALL){body}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        if atslib {
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
                .map(|_| ())
        } else {
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
                .map(|_| ())
        }
    };
    for atslib in [false, true] {
        for body in [
            "(declare-const s RegLan)",
            "(declare-const a (Array Int RegLan))",
            "(declare-fun f (RegLan) Bool)",
            "(declare-fun g () RegLan)",
            // an alias is expanded where it is used
            "(define-sort R () (Array Int RegLan))(declare-const a R)",
            "(define-sort R2 () RegLan)(assert (forall ((x R2)) true))",
            "(declare-datatype D ((c (s RegLan))))",
            "(declare-datatype E ((e (s (Array Int RegLan)))))",
            "(assert (forall ((s RegLan)) true))",
            "(assert (exists ((s (Array Int RegLan))) true))",
        ] {
            let err = run(atslib, body).unwrap_err();
            assert!(err.contains("RegLan"), "{body}: {err}");
        }
        // ATSLIB has no recursive definitions at all
        if !atslib {
            for body in [
                "(define-fun-rec q ((x Int)) RegLan (str.to_re \"a\"))",
                "(define-funs-rec ((q ((r RegLan)) Bool)) ((str.in_re \"a\" r)))",
            ] {
                let err = run(atslib, body).unwrap_err();
                assert!(err.contains("RegLan"), "{body}: {err}");
            }
        }
        // a regular expression as a term is fine, and so is naming one
        for body in [
            "(assert (str.in_re \"a\" (re.* (str.to_re \"a\"))))",
            "(assert (let ((r (str.to_re \"a\"))) (str.in_re \"a\" r)))",
            "(define-const c RegLan (str.to_re \"a\"))(assert (str.in_re \"a\" c))",
            "(define-fun l () RegLan (str.to_re \"a\"))(assert (str.in_re \"a\" l))",
            "(define-fun h ((x String)) RegLan (str.to_re x))(assert (str.in_re \"a\" (h \"a\")))",
            "(define-fun k ((r RegLan)) Bool (str.in_re \"a\" r))(assert (k (str.to_re \"a\")))",
            "(define-sort R () RegLan)(define-const c R (str.to_re \"a\"))",
            "(declare-const s String)(assert (str.in_re s (re.union (str.to_re s) re.none)))",
        ] {
            assert_eq!(run(atslib, body), Ok(()), "{body}");
        }
    }
}

/// The checked API agrees.
#[test]
fn test_reglan_not_bound_checked_api() {
    let mut context = Context::new();
    context.ensure_logic();
    let reglan = context.reglan_sort();
    let int = context.int_sort();
    let array = context.array_sort(int, reglan.clone());
    assert!(context.add_symbol("s", Sig::sort(reglan.clone())).is_err());
    assert!(context.add_symbol("a", Sig::sort(array)).is_err());
    assert!(
        context
            .build_quantifier_with_domain([("r", reglan.clone())])
            .is_err()
    );
    assert!(context.build_fun("f", [("r", reglan)]).is_ok());
    let a = context.allocate_str("a");
    let a = context.typed_constant(Constant::String(a)).unwrap();
    let re = context.typed_simp_app("str.to_re", [a]).unwrap();
    assert!(context.build_let([("r", re.clone())]).is_ok());
    assert!(context.typed_define_const("c", re).is_ok());
}

/// A datatype under declaration may only appear at the top of a field's sort, and, without
/// `full-datatypes`, applied to sort parameters or closed sorts declared before (#205).
#[test]
fn test_datatype_recursive_uses() {
    let run = |body: &str| {
        let script = format!(
            "(set-logic ALL)(declare-datatypes ((Lst 1)) ((par (T) ((nil) (cons (hd T) (tl (Lst T)))))))\
             {body}"
        );
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        cs.type_check(&mut Context::new()).map(|_| ())
    };
    // always accepted
    for body in [
        "(declare-datatypes ((L 1)) ((par (X) ((ln) (lc (t (L X)))))))",
        "(declare-datatypes ((L 1)) ((par (X) ((ln) (lc (t (L Int)))))))",
        "(declare-datatypes ((L 1)) ((par (X) ((ln) (lc (t (L (Lst Int))))))))",
        "(declare-datatypes ((P 2)) ((par (X Y) ((pn) (pc (t (P Y X)))))))",
        "(declare-datatypes ((E 0) (O 0)) (((ez) (es (pe O))) ((os (po E)))))",
        "(declare-datatype F ((f0) (f1 (g (Lst Int)) (h (Array Int Bool)))))",
    ] {
        assert_eq!(run(body), Ok(()), "{body}");
    }
    // always rejected: nested, or a member in an argument, or ill-founded
    for body in [
        "(declare-datatype Rose ((leaf) (rose (kids (Lst Rose)))))",
        "(declare-datatype A ((a0) (a1 (f (Array Int A)))))",
        "(declare-datatypes ((L 1)) ((par (X) ((ln) (lc (t (L (L X))))))))",
        "(declare-datatype B ((b (f B))))",
    ] {
        assert!(run(body).is_err(), "{body}");
    }
    // a recursive use with an argument that is neither a parameter nor closed
    for body in [
        "(declare-datatypes ((L 1)) ((par (X) ((ln) (lc (t (L (Lst X))))))))",
        "(declare-datatypes ((L 1)) ((par (X) ((ln) (lc (t (L (Array X Int))))))))",
    ] {
        assert_eq!(
            run(body).is_ok(),
            cfg!(feature = "full-datatypes"),
            "{body}"
        );
    }
    // non-uniform recursion: `Nest` used at `(List X)` in its own declaration
    let nest = "(set-logic ALL)\
        (declare-datatypes ((List 1)) ((par (X) ((lnil) (lcons (lhd X) (ltl (List X)))))))\
        (declare-datatypes ((Nest 1)) ((par (X) ((nil) (cons (hd X) (tl (Nest (List X))))))))";
    let r = UntypedAst
        .parse_script_str(nest)
        .unwrap()
        .type_check(&mut Context::new());
    assert_eq!(r.is_ok(), cfg!(feature = "full-datatypes"), "{r:?}");
}

/// ATSLIB does not have `push`, `pop`, `reset`, `set-option`, `echo`, `exit`, `define-fun-rec`,
/// `define-funs-rec`, `get-assertions`, `get-assignment`, `get-info`, `get-model` and `get-option`
/// (#177); SMT-LIB has them all.
#[test]
fn test_atslib_rejected_commands() {
    let run = |atslib: bool, body: &str| {
        let script = format!("(set-logic ALL){body}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        if atslib {
            cs.type_check(&mut Context::<AtsLib>::new_dialect())
                .map(|_| ())
        } else {
            cs.type_check(&mut Context::<SmtLib>::new_dialect())
                .map(|_| ())
        }
    };
    for body in [
        "(push 1)",
        "(push 1)(pop 1)",
        "(reset)",
        "(set-option :print-success true)",
        "(echo \"hi\")",
        "(exit)",
        "(define-fun-rec f ((x Int)) Int (f x))",
        "(define-funs-rec ((g ((x Int)) Int)) ((g x)))",
        "(get-assertions)",
        "(get-assignment)",
        "(get-info :name)",
        "(get-model)",
        "(get-option :produce-models)",
    ] {
        let err = run(true, body).unwrap_err();
        assert!(err.contains("not supported"), "{body}: {err}");
        assert_eq!(run(false, body), Ok(()), "{body}");
    }
    // the commands it has
    for body in [
        "(reset-assertions)",
        "(declare-const x Int)(assert (> x 0))(check-sat)(get-value (x))",
        "(check-sat-assuming (true))(get-unsat-assumptions)",
        "(set-info :source |s|)",
    ] {
        assert_eq!(run(true, body), Ok(()), "{body}");
    }
    // the checked API agrees
    let mut atslib = Context::<AtsLib>::new_dialect();
    atslib.ensure_logic();
    assert!(
        atslib
            .build_rec_funs(Vec::<RecFunc<&str, Sort>>::new())
            .is_err()
    );
    assert!(atslib.typed_push(1u8.into()).is_err());
    assert!(atslib.typed_pop(1u8.into()).is_err());
}

/// `is-X` testers are there with `is-x-tester` only (#199); `(_ is X)` always is. Without the
/// feature, `is-X` is a name a script may declare.
#[test]
fn test_is_x_tester() {
    let run = |body: &str| {
        let script = format!(
            "(set-logic ALL)(declare-datatype L ((nil) (cons (hd Int) (tl L))))\
             (declare-const l L){body}"
        );
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        cs.type_check(&mut Context::new()).map(|_| ())
    };
    assert_eq!(run("(assert ((_ is cons) l))"), Ok(()));
    assert_eq!(
        run("(assert (is-cons l))").is_ok(),
        cfg!(feature = "is-x-tester")
    );
    assert_eq!(
        run("(declare-fun is-cons (L) Bool)").is_ok(),
        !cfg!(feature = "is-x-tester")
    );
}

/// `(_ char #x…)` takes a code point of at most five hexadecimal digits and at most `#x2FFFF`
/// (#167); `(_ divisible n)` is there for positive `n` (#170).
#[test]
fn test_char_and_divisible_indices() {
    let run = |body: &str| {
        let script = format!("(set-logic ALL)(declare-const w Int){body}");
        let cs = UntypedAst.parse_script_str(&script).unwrap();
        cs.type_check(&mut Context::<SmtLib>::new_dialect())
            .map(|_| ())
    };
    for body in [
        "(assert (= (_ char #x41) \"A\"))",
        "(assert (= (_ char #x2FFFF) \"a\"))",
        "(assert (= (_ char #x0002F) \"/\"))",
        "(assert ((_ divisible 3) w))",
        "(assert ((_ divisible 1) w))",
    ] {
        assert_eq!(run(body), Ok(()), "{body}");
    }
    for (body, msg) in [
        ("(assert (= (_ char #x30000) \"a\"))", "code point"),
        ("(assert (= (_ char #x000041) \"A\"))", "code point"),
        ("(assert ((_ divisible 0) w))", "positive"),
        ("(assert ((_ divisible #x3) w))", "positive"),
        ("(assert ((_ divisible 3) true))", "Int"),
    ] {
        let err = run(body).unwrap_err();
        assert!(err.contains(msg), "{body}: {err}");
    }
    // only where integers are
    let cs = UntypedAst
        .parse_script_str("(set-logic QF_LRA)(declare-const r Real)(assert ((_ divisible 3) r))")
        .unwrap();
    assert!(cs.type_check(&mut Context::new()).is_err());
}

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

#[test]
fn smtlib_declared_reglan_remains_uninterpreted() {
    let mut context = Context::<SmtLib>::new_dialect();
    UntypedAst
        .parse_script_str("(set-logic QF_UF) (declare-sort RegLan 0)")
        .unwrap()
        .type_check(&mut context)
        .unwrap();

    let sort = context.wf_sort("RegLan").unwrap();
    assert!(!sort.is_reglan());
    context.add_symbol("x", Sig::sort(sort)).unwrap();
}
