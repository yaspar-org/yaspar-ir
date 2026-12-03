// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

#![cfg(feature = "cvc5-dep-1.4.x")]

use yaspar_ir::ast::{Context, ObjectAllocatorExt, SortAllocator, StrAllocator, Typecheck};
use yaspar_ir::cvc5::{CTerm, ConvertFromCvc5, ConvertToCvc5, Cvc5Env, Cvc5EnvSolver};
use yaspar_ir::cvc5::{Kind, Solver, TermManager};
use yaspar_ir::untyped::UntypedAst;

/// Helper: parse + type-check a script, then translate all commands to cvc5.
fn run_script(script: &str) {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
}

/// Helper: parse + type-check, translate, and return the cvc5 check-sat result.
fn check_sat(script: &str) -> bool {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    solver.set_option("produce-models", "true").unwrap();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    es.solver.check_sat().unwrap().is_sat()
}

// ── Sort translation tests ───────────────────────────────────

#[test]
fn sort_bool() {
    run_script("(set-logic QF_UF) (declare-const p Bool)");
}

#[test]
fn sort_int() {
    run_script("(set-logic QF_LIA) (declare-const x Int)");
}

#[test]
fn sort_real() {
    run_script("(set-logic QF_LRA) (declare-const x Real)");
}

#[test]
fn sort_bv() {
    run_script("(set-logic QF_BV) (declare-const x (_ BitVec 32))");
}

#[test]
fn sort_array() {
    run_script("(set-logic QF_AUFLIA) (declare-const a (Array Int Int))");
}

// ── Satisfiability tests ─────────────────────────────────────

#[test]
fn sat_lia_simple() {
    assert!(check_sat(
        "(set-logic QF_LIA) (declare-const x Int) (assert (> x 0)) (check-sat)"
    ));
}

#[test]
fn unsat_lia_contradiction() {
    assert!(!check_sat(
        "(set-logic QF_LIA) (declare-const x Int) (assert (> x 0)) (assert (< x 0)) (check-sat)"
    ));
}

#[test]
fn sat_bool_connectives() {
    assert!(check_sat(
        "(set-logic QF_UF)
         (declare-const p Bool) (declare-const q Bool)
         (assert (and p (or q (not p))))
         (check-sat)"
    ));
}

#[test]
fn unsat_bool_contradiction() {
    assert!(!check_sat(
        "(set-logic QF_UF)
         (declare-const p Bool)
         (assert (and p (not p)))
         (check-sat)"
    ));
}

/// `and` and `or` take a single argument, which cvc5 does not: `(and b)` and `(or b)` are `b`.
#[test]
fn one_operand_and_or() {
    assert!(!check_sat(
        "(set-logic QF_UF)
         (declare-const p Bool)
         (assert (and p))
         (assert (or (not p)))
         (check-sat)"
    ));
    assert!(check_sat(
        "(set-logic QF_UF)
         (declare-const p Bool)
         (declare-const q Bool)
         (assert (= (and p) (or q)))
         (assert (not q))
         (check-sat)"
    ));
}
#[test]
fn sat_ite() {
    assert!(check_sat(
        "(set-logic QF_LIA)
         (declare-const x Int) (declare-const y Int)
         (assert (= y (ite (> x 0) 1 (- 1))))
         (assert (> y 0))
         (check-sat)"
    ));
}

#[test]
fn sat_eq_distinct() {
    assert!(!check_sat(
        "(set-logic QF_LIA)
         (declare-const x Int) (declare-const y Int)
         (assert (= x y))
         (assert (distinct x y))
         (check-sat)"
    ));
}

// ── Arithmetic tests ─────────────────────────────────────────

#[test]
fn sat_arithmetic() {
    assert!(check_sat(
        "(set-logic QF_LIA)
         (declare-const x Int) (declare-const y Int)
         (assert (= (+ x y) 10))
         (assert (= (- x y) 2))
         (check-sat)"
    ));
}

#[test]
fn sat_real_division() {
    assert!(check_sat(
        "(set-logic QF_LRA)
         (declare-const x Real)
         (assert (= x (/ 1.0 3.0)))
         (check-sat)"
    ));
}

// ── Bitvector tests ──────────────────────────────────────────

#[test]
fn sat_bv_add() {
    assert!(check_sat(
        "(set-logic QF_BV)
         (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))
         (assert (= (bvadd x y) x))
         (check-sat)"
    ));
}

#[test]
fn sat_bv_extract() {
    assert!(check_sat(
        "(set-logic QF_BV)
         (declare-const x (_ BitVec 8))
         (assert (= ((_ extract 3 0) x) #x0))
         (check-sat)"
    ));
}

// ── String constant tests ────────────────────────────────────

/// A tab, non-ASCII characters and a quote in a string constant reach cvc5 as themselves.
#[test]
fn string_constant_tab_and_non_ascii() {
    assert!(check_sat(
        "(set-logic QF_SLIA)
         (declare-const s String)
         (assert (= s \"a\té\"\"\u{1F600}\"))
         (assert (= (str.len s) 5))
         (assert (= (str.to_code (str.at s 1)) 9))
         (assert (= (str.to_code (str.at s 2)) 233))
         (assert (= (str.to_code (str.at s 3)) 34))
         (assert (= (str.to_code (str.at s 4)) 128512))
         (check-sat)"
    ));
}

/// A backslash in a string constant stays a backslash: in SMT-LIB, `"\u{e9}"` is six characters.
#[test]
fn string_constant_backslash_is_not_an_escape() {
    assert!(check_sat(
        "(set-logic QF_SLIA)
         (declare-const s String)
         (assert (= s \"\\u{e9}\"))
         (assert (= (str.len s) 6))
         (assert (= (str.at s 0) \"\\\"))
         (check-sat)"
    ));
}

/// A character beyond cvc5's alphabet, which ends at U+2FFFF, is an error.
#[test]
fn string_constant_beyond_u_2ffff_is_an_error() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str("(set-logic QF_S) (assert (= \"\u{E0001}\" \"\"))")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    cmds[0].to_cvc5(&mut es).unwrap();
    assert!(cmds[1].to_cvc5(&mut es).is_err());
}

// ── Uninterpreted function tests ─────────────────────────────

#[test]
fn sat_uf() {
    assert!(check_sat(
        "(set-logic QF_UFLIA)
         (declare-fun f (Int) Int)
         (declare-const a Int)
         (assert (= (f a) 42))
         (check-sat)"
    ));
}

#[test]
fn unsat_uf_congruence() {
    assert!(!check_sat(
        "(set-logic QF_UFLIA)
         (declare-fun f (Int) Int)
         (declare-const a Int) (declare-const b Int)
         (assert (= a b))
         (assert (distinct (f a) (f b)))
         (check-sat)"
    ));
}

// ── Let-binding test ─────────────────────────────────────────

#[test]
fn sat_let_binding() {
    assert!(check_sat(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (let ((y (+ x 1))) (> y 0)))
         (check-sat)"
    ));
}

// ── Quantifier tests ─────────────────────────────────────────

#[test]
fn unsat_forall() {
    assert!(!check_sat(
        "(set-logic LIA)
         (declare-const a Int)
         (assert (forall ((x Int)) (> x a)))
         (check-sat)"
    ));
}

// ── Implies / xor tests ─────────────────────────────────────

#[test]
fn sat_implies() {
    assert!(check_sat(
        "(set-logic QF_UF)
         (declare-const p Bool) (declare-const q Bool)
         (assert (=> p q))
         (assert p)
         (assert q)
         (check-sat)"
    ));
}

#[test]
fn sat_xor() {
    assert!(check_sat(
        "(set-logic QF_UF)
         (declare-const p Bool) (declare-const q Bool)
         (assert (xor p q))
         (check-sat)"
    ));
}

// ── Array tests ──────────────────────────────────────────────

#[test]
fn sat_array_select_store() {
    assert!(check_sat(
        "(set-logic QF_AUFLIA)
         (declare-const a (Array Int Int))
         (assert (= (select (store a 0 42) 0) 42))
         (check-sat)"
    ));
}

// ── translate_term standalone test ───────────────────────────

#[test]
fn translate_term_standalone() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic QF_LIA)
             (declare-const x Int)
             (declare-const y Int)
             (assert (= (+ x y) 10))",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    // All commands translated without error
}

// ── Error case tests ─────────────────────────────────────────

#[test]
fn error_unknown_global() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    // Build a global reference to a symbol not registered in cvc5
    let int_sort = ctx.int_sort();
    let x = ctx.simple_sorted_symbol("x", int_sort);
    let mut tm = TermManager::new();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    assert!(x.to_cvc5(&mut env).is_err());
}

#[test]
fn error_unsupported_sort() {
    let mut ctx = Context::new();
    ctx.ensure_logic();
    // A custom sort that cvc5 doesn't know about
    let custom = ctx.simple_sort("MyCustomSort");
    let mut tm = TermManager::new();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    assert!(custom.to_cvc5(&mut env).is_err());
}

// ── Locals cleanup tests ─────────────────────────────────────

/// After a failed translation inside a quantifier body, the env should not
/// retain stale local bindings — subsequent translations must still work.
#[test]
fn locals_cleaned_up_after_quantifier_error() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic LIA)
             (declare-const y Int)
             (assert (forall ((x Int)) (= x y)))",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);

    // Translate set-logic only — skip declare-const y
    cmds[0]
        .to_cvc5(&mut Cvc5EnvSolver::new(&mut env, &mut solver))
        .unwrap();

    // Extract the forall term from the assert command and translate it directly
    use yaspar_ir::traits::Repr;
    let forall = match cmds[2].repr() {
        yaspar_ir::ast::ACommand::Assert(t) => t.clone(),
        _ => unreachable!(),
    };

    // Should fail because y is not registered
    assert!(forall.to_cvc5(&mut env).is_err());

    // Now register y and retry — env should be clean (no stale locals from x)
    cmds[1]
        .to_cvc5(&mut Cvc5EnvSolver::new(&mut env, &mut solver))
        .unwrap();
    assert!(forall.to_cvc5(&mut env).is_ok());
}

/// After a failed translation inside a let body, the env should recover.
#[test]
fn locals_cleaned_up_after_let_error() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic QF_LIA)
             (declare-const y Int)
             (assert (let ((a 1)) (> (+ a y) 0)))",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    cmds[0].to_cvc5(&mut es).unwrap();
    // Skip declare-const y

    // assert with let should fail because y is not registered
    assert!(cmds[2].to_cvc5(&mut es).is_err());

    // Register y and retry
    cmds[1].to_cvc5(&mut es).unwrap();
    assert!(cmds[2].to_cvc5(&mut es).is_ok());
}

/// After a failed define-fun translation, the env should recover.
#[test]
fn locals_cleaned_up_after_define_fun_error() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic QF_LIA)
             (declare-const y Int)
             (define-fun f ((x Int)) Int (+ x y))",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    cmds[0].to_cvc5(&mut es).unwrap();
    // Skip declare-const y

    // define-fun should fail because y is not registered
    assert!(cmds[2].to_cvc5(&mut es).is_err());

    // Register y and retry
    cmds[1].to_cvc5(&mut es).unwrap();
    assert!(cmds[2].to_cvc5(&mut es).is_ok());
}

/// :named annotations in assert should register the term as a global,
/// making it available for later reference (e.g. in get-value).
#[test]
fn named_annotation_registers_global() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic QF_LIA)
             (declare-const x Int)
             (assert (! (> x 0) :named pos))
             (assert (=> pos (> x 1)))",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();

    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    // All commands should succeed — "pos" from :named must be usable in the second assert
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
}

// ── Binders of one local in two terms ────────────────────────

/// Translate the last assertion of `script` and then `rewrite` of it into one environment, and
/// return the solver's answer for the rewritten term alone. The rewrite rebuilds binders of the
/// same locals over sub-terms it shares with the original, as `let_elim` does, so the translation
/// of the original must not leak into the rewritten term's.
fn check_rewrite_after_original(
    script: &str,
    rewrite: impl FnOnce(&yaspar_ir::ast::Term, &mut Context) -> yaspar_ir::ast::Term,
) -> String {
    use yaspar_ir::ast::{ACommand, Repr};
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let Some((last, decls)) = cmds.split_last() else {
        panic!("empty script")
    };
    let ACommand::Assert(original) = last.repr() else {
        panic!("the last command is not an assertion")
    };
    let rewritten = rewrite(original, &mut ctx);
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in decls {
        cmd.to_cvc5(&mut es).unwrap();
    }
    original.to_cvc5(&mut env).unwrap();
    let ct = rewritten.to_cvc5(&mut env).unwrap();
    solver.assert_formula(ct).unwrap();
    solver.check_sat().unwrap().to_string()
}

/// `let_elim` keeps the quantifier's binding and shares the let-free conjunct with the original,
/// so both terms bind `w` over `(exists ((x Int)) (= x w))`.
#[test]
fn let_elim_rebuilds_a_quantifier() {
    use yaspar_ir::ast::LetElim;
    let r = check_rewrite_after_original(
        "(set-logic ALL)
         (assert (forall ((w Int))
                   (and (exists ((x Int)) (= x w))
                        (let ((y 1)) (or (= y w) (not (= y w)))))))",
        |t, ctx| t.let_elim(ctx),
    );
    assert_eq!(r, "sat");
}

/// The same with a match arm: both terms bind `h` over `(exists ((x Int)) (and (= x h) (> x 5)))`,
/// which is false for `h = 0`. Were the shared conjunct's `h` the original's, it would not be
/// bound by the rewritten arm and the solver could pick it freely.
#[test]
fn let_elim_rebuilds_a_match_arm() {
    use yaspar_ir::ast::LetElim;
    let r = check_rewrite_after_original(
        "(set-logic ALL)
         (declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
         (declare-const l L)
         (assert (= l (cons 0 nil)))
         (assert (match l
                   ((nil true)
                    ((cons h r) (and (exists ((x Int)) (and (= x h) (> x 5)))
                                     (let ((y 1)) (> y 0)))))))",
        |t, ctx| t.let_elim(ctx),
    );
    assert_eq!(r, "unsat");
}

/// A quantifier built from another's binding and body binds the same local over the same body.
#[test]
fn quantifier_built_from_another() {
    use yaspar_ir::ast::{ATerm, Repr, TermAllocator};
    let r = check_rewrite_after_original(
        "(set-logic ALL)
         (assert (forall ((w Int)) (exists ((x Int)) (= x w))))",
        |t, ctx| {
            let ATerm::Forall(vs, body) = t.repr() else {
                panic!("not a forall")
            };
            ctx.allocate_term(ATerm::Exists(vs.clone(), body.clone()))
        },
    );
    assert_eq!(r, "sat");
}

/// A quantifier over a defined function's parameters and body binds the parameters' locals.
#[test]
fn quantifier_over_a_function_body() {
    use yaspar_ir::ast::{ACommand, ATerm, Repr, TermAllocator};
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic ALL) (define-fun f ((n Int)) Bool (exists ((x Int)) (= x n)))",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let ACommand::DefineFun(fd) = cmds[1].repr() else {
        panic!("not a define-fun")
    };
    let forall = ctx.allocate_term(ATerm::Forall(fd.vars.clone(), fd.body.clone()));
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let ct = forall.to_cvc5(&mut env).unwrap();
    solver.assert_formula(ct).unwrap();
    assert!(solver.check_sat().unwrap().is_sat());
}

/// Parametric datatypes should translate correctly via mk_param_sort.
#[test]
fn parametric_datatype() {
    run_script(
        "(set-logic ALL)
         (declare-datatypes ((List 1))
           ((par (X) ((nil) (cons (car X) (cdr (List X)))))))
         (declare-const l1 (List Int))
         (declare-const l2 (List Bool))
         (check-sat)",
    );
}

/// Parametric datatype with multiple sort parameters.
#[test]
fn parametric_datatype_multi_param() {
    run_script(
        "(set-logic ALL)
         (declare-datatypes ((Pair 2))
           ((par (A B) ((mk-pair (fst A) (snd B))))))
         (declare-const p (Pair Int Bool))
         (assert (= (fst p) 42))
         (assert (snd p))
         (check-sat)",
    );
}

/// Nested parametric instantiation: List of Pairs.
#[test]
fn parametric_datatype_nested() {
    run_script(
        "(set-logic ALL)
         (declare-datatypes ((Pair 2) (List 1))
           ((par (A B) ((mk-pair (fst A) (snd B))))
            (par (X) ((nil) (cons (car X) (cdr (List X)))))))
         (declare-const ps (List (Pair Int Bool)))
         (declare-const nested (Pair (List Int) Bool))
         (check-sat)",
    );
}

/// Monomorphic and parametric datatypes declared together.
#[test]
fn parametric_datatype_mixed() {
    run_script(
        "(set-logic ALL)
         (declare-datatypes ((Color 0) (Option 1))
           (((red) (green) (blue))
            (par (X) ((none) (some (val X))))))
         (declare-const c Color)
         (declare-const o1 (Option Int))
         (declare-const o2 (Option Color))
         (assert (= c red))
         (check-sat)",
    );
}

/// Parametric datatype: constructors, selectors, and (_ is X) tester.
#[test]
fn parametric_datatype_constructor_selector_tester() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((Option 1))
           ((par (X) ((none) (some (val X))))))
         (declare-const o (Option Int))
         (assert (= o (some 42)))
         (assert ((_ is some) o))
         (assert (= (val o) 42))"
    ));
}

/// Parametric datatype: is-X style tester.
#[test]
#[cfg(feature = "is-x-tester")]
fn parametric_datatype_is_dash_tester() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((Option 1))
           ((par (X) ((none) (some (val X))))))
         (declare-const o (Option Int))
         (assert (= o (as none (Option Int))))
         (assert (is-none o))"
    ));
}

/// Parametric List: cons constructor, car/cdr selectors, nil tester.
#[test]
fn parametric_list_constructors_selectors() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((List 1))
           ((par (X) ((nil) (cons (car X) (cdr (List X)))))))
         (declare-const l (List Int))
         (assert (= l (cons 1 (cons 2 (as nil (List Int))))))
         (assert (= (car l) 1))
         (assert (= (car (cdr l)) 2))
         (assert ((_ is nil) (cdr (cdr l))))"
    ));
}

// ── Match expression tests ───────────────────────────────────

/// Simple match on a monomorphic enum datatype.
#[test]
fn match_mono_enum() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((Color 0)) (((red) (green) (blue))))
         (declare-const c Color)
         (assert (= c green))
         (assert (= 2 (match c ((red 1) (green 2) (blue 3)))))"
    ));
}

/// Match on a datatype with constructors that have selectors.
#[test]
fn match_mono_applied() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((Option 1))
           ((par (X) ((none) (some (val X))))))
         (declare-const o (Option Int))
         (assert (= o (some 42)))
         (assert (= 42 (match o (((some v) v) (none 0)))))"
    ));
}

/// Match on a parametric datatype (List Int).
#[test]
fn match_parametric() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((List 1))
           ((par (X) ((nil) (cons (car X) (cdr (List X)))))))
         (declare-const l (List Int))
         (assert (= l (cons 5 (as nil (List Int)))))
         (assert (= 5 (match l (((cons h t) h) (nil 0)))))"
    ));
}

/// Match with a wildcard arm.
#[test]
fn match_wildcard() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((Color 0)) (((red) (green) (blue))))
         (declare-const c Color)
         (assert (= c blue))
         (assert (= 99 (match c ((red 1) (x 99)))))"
    ));
}

/// Match used inside a define-fun with a non-recursive body.
#[test]
fn match_in_define_fun_rec() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((Option 1))
           ((par (X) ((none) (some (val X))))))
         (define-fun unwrap-or ((o (Option Int)) (d Int)) Int
           (match o (((some v) v) (none d))))
         (declare-const o (Option Int))
         (assert (= o (some 42)))
         (assert (= (unwrap-or o 0) 42))"
    ));
}

/// Match with anonymous variables `_` in a constructor pattern.
#[test]
fn match_anonymous_vars() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((List 1))
           ((par (X) ((nil) (cons (car X) (cdr (List X)))))))
         (declare-const l (List Int))
         (assert (= l (cons 5 (as nil (List Int)))))
         (assert (= 1 (match l (((cons _ _) 1) (nil 0)))))"
    ));
}

// ── CommandResult tests ──────────────────────────────────────

/// `global_term` gives the cvc5 term of a declared function, whose value cvc5 gives as a `lambda`.
#[test]
fn global_term_of_a_declared_function() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic ALL)
             (declare-fun f (Int) Int)
             (assert (= (f 1) 10))
             (assert (= (f 2) 20))
             (check-sat)",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    solver.set_option("produce-models", "true").unwrap();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    assert!(env.global_term("g").is_none());
    let f = env.global_term("f").unwrap();
    let value = solver.get_value(f).unwrap().to_string();
    assert!(value.starts_with("(lambda ((_arg_1 Int))"), "{value}");
    assert!(value.contains("10") && value.contains("20"), "{value}");
}

use yaspar_ir::cvc5::CommandResult;

/// Helper: run a script and pass each CommandResult to a callback.
/// Results are inspected before the solver is dropped, avoiding use-after-free
/// of cvc5 objects that reference solver-internal state.
fn with_script_results(script: &str, options: &[(&str, &str)], f: impl FnOnce(&[CommandResult])) {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    for (k, v) in options {
        solver.set_option(k, v).unwrap();
    }
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    let results: Vec<_> = cmds
        .iter()
        .map(|cmd| cmd.to_cvc5(&mut es).unwrap())
        .collect();
    f(&results);
}

#[test]
fn command_result_none_for_declarations() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (> x 0))",
        &[],
        |results| assert!(results.iter().all(|r| matches!(r, CommandResult::None))),
    );
}

#[test]
fn command_result_check_sat_sat() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (> x 0))
         (check-sat)",
        &[],
        |results| match results.last().unwrap() {
            CommandResult::CheckSat(r) => assert!(r.is_sat()),
            other => panic!("expected CheckSat, got {other:?}"),
        },
    );
}

#[test]
fn command_result_check_sat_unsat() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (> x 0))
         (assert (< x 0))
         (check-sat)",
        &[],
        |results| match results.last().unwrap() {
            CommandResult::CheckSat(r) => assert!(r.is_unsat()),
            other => panic!("expected CheckSat, got {other:?}"),
        },
    );
}

#[test]
fn command_result_check_sat_assuming() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (> x 0))
         (check-sat-assuming ((< x 0)))",
        &[],
        |results| match results.last().unwrap() {
            CommandResult::CheckSat(r) => assert!(r.is_unsat()),
            other => panic!("expected CheckSat, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_value() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (= x 42))
         (check-sat)
         (get-value (x))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => assert_eq!(vals.len(), 1),
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_model() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (= x 42))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => assert_eq!(m, "(\n(define-fun x () Int 42)\n)\n"),
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_assertions() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (> x 0))
         (get-assertions)",
        &[("produce-assertions", "true")],
        |results| match results.last().unwrap() {
            CommandResult::Terms(ts) => assert_eq!(ts.len(), 1),
            other => panic!("expected Terms, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_unsat_core() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (! (> x 0) :named a1))
         (assert (! (< x 0) :named a2))
         (check-sat)
         (get-unsat-core)",
        &[("produce-unsat-cores", "true")],
        |results| match results.last().unwrap() {
            CommandResult::Terms(ts) => assert_eq!(ts.len(), 2),
            other => panic!("expected Terms, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_value_returns_term_value() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (= x 42))
         (check-sat)
         (get-value (x))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 1);
                assert_eq!(vals[0].to_string(), "42");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_value_multiple() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (declare-const y Int)
         (assert (= x 7))
         (assert (= y 13))
         (check-sat)
         (get-value (x y (+ x y)))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 3);
                assert_eq!(vals[0].to_string(), "7");
                assert_eq!(vals[1].to_string(), "13");
                assert_eq!(vals[2].to_string(), "20");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_value_bool() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const p Bool)
         (assert p)
         (check-sat)
         (get-value (p))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 1);
                assert_eq!(vals[0].to_string(), "true");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_assertions_preserves_terms() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (> x 0))
         (assert (< x 10))
         (get-assertions)",
        &[("produce-assertions", "true")],
        |results| match results.last().unwrap() {
            CommandResult::Terms(ts) => {
                assert_eq!(ts.len(), 2);
                let s: Vec<String> = ts.iter().map(|t| t.to_string()).collect();
                let a = "(> x 0)";
                let b = "(< x 10)";
                assert!(
                    (s[0] == a && s[1] == b) || (s[0] == b && s[1] == a),
                    "expected {{ {a:?}, {b:?} }} in some order, got {s:?}"
                );
            }
            other => panic!("expected Terms, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_unsat_core_returns_named_labels() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (! (> x 0) :named a1))
         (assert (! (< x 0) :named a2))
         (check-sat)
         (get-unsat-core)",
        &[("produce-unsat-cores", "true")],
        |results| match results.last().unwrap() {
            CommandResult::Terms(ts) => {
                assert_eq!(ts.len(), 2);
                let s: Vec<String> = ts.iter().map(|t| t.to_string()).collect();
                let a = "a1";
                let b = "a2";
                assert!(
                    (s[0] == a && s[1] == b) || (s[0] == b && s[1] == a),
                    "expected {{ {a:?}, {b:?} }} in some order, got {s:?}"
                );
            }
            other => panic!("expected Terms, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_unsat_core_mixes_named_and_unnamed() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (! (> x 0) :named pos))
         (assert (< x 0))
         (check-sat)
         (get-unsat-core)",
        &[("produce-unsat-cores", "true")],
        |results| match results.last().unwrap() {
            CommandResult::Terms(ts) => {
                assert_eq!(ts.len(), 2);
                let s: Vec<String> = ts.iter().map(|t| t.to_string()).collect();
                let a = "pos";
                let b = "(< x 0)";
                assert!(
                    (s[0] == a && s[1] == b) || (s[0] == b && s[1] == a),
                    "expected {{ {a:?}, {b:?} }} in some order, got {s:?}"
                );
            }
            other => panic!("expected Terms, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_unsat_assumptions_returns_terms() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (declare-const p Bool)
         (declare-const q Bool)
         (assert (=> p (> x 0)))
         (assert (=> q (< x 0)))
         (check-sat-assuming (p q))
         (get-unsat-assumptions)",
        &[("produce-unsat-assumptions", "true")],
        |results| match results.last().unwrap() {
            CommandResult::Terms(ts) => {
                assert!(!ts.is_empty(), "expected at least one assumption");
                let names: Vec<String> = ts.iter().map(|t| t.to_string()).collect();
                assert!(names.iter().all(|n| n == "p" || n == "q"));
            }
            other => panic!("expected Terms, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_info() {
    with_script_results(
        "(set-logic QF_LIA)
         (get-info :name)",
        &[],
        |results| match results.last().unwrap() {
            CommandResult::Info(s) => assert!(!s.is_empty()),
            other => panic!("expected Info, got {other:?}"),
        },
    );
}

#[test]
fn command_result_get_option() {
    with_script_results(
        "(set-logic QF_LIA)
         (get-option :produce-models)",
        &[],
        |results| match results.last().unwrap() {
            CommandResult::Info(s) => assert!(!s.is_empty()),
            other => panic!("expected Info, got {other:?}"),
        },
    );
}

/// get-model with multiple arity-0 uninterpreted sorts and a two-argument function.
#[test]
fn command_result_get_model_uninterpreted_sort_multi_arg_fun() {
    with_script_results(
        "(set-logic QF_UF)
         (declare-sort U 0)
         (declare-sort V 0)
         (declare-fun f (U U) V)
         (declare-const a U)
         (declare-const b U)
         (declare-const c V)
         (assert (= (f a b) c))
         (assert (not (= (f b a) c)))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => {
                assert!(
                    m.contains("define-fun"),
                    "model should contain definitions: {m}"
                );
            }
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

/// get-model with a three-argument function over uninterpreted sorts.
#[test]
fn command_result_get_model_uninterpreted_sort_three_arg_fun() {
    with_script_results(
        "(set-logic QF_UF)
         (declare-sort S 0)
         (declare-fun g (S S S) S)
         (declare-const a S)
         (declare-const b S)
         (declare-const c S)
         (assert (= (g a b c) a))
         (assert (not (= (g c b a) a)))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => {
                assert!(
                    m.contains("define-fun"),
                    "model should contain definitions: {m}"
                );
            }
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

/// get-model with uninterpreted sorts mixed with integers and a multi-argument function.
#[test]
fn command_result_get_model_uninterpreted_sort_mixed_with_ints() {
    with_script_results(
        "(set-logic ALL)
         (declare-sort T 0)
         (declare-fun wrap (Int) T)
         (declare-fun unwrap (T) Int)
         (declare-fun combine (T T Int) T)
         (declare-const a T)
         (declare-const b T)
         (assert (= (unwrap a) 42))
         (assert (= (unwrap b) 7))
         (assert (= (combine a b (+ (unwrap a) (unwrap b))) (wrap 49)))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => {
                assert!(
                    m.contains("define-fun"),
                    "model should contain definitions: {m}"
                );
            }
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

/// get-model with arity-1 uninterpreted sort and a two-argument function.
#[test]
fn command_result_get_model_uninterpreted_sort_arity1() {
    with_script_results(
        "(set-logic QF_UF)
         (declare-sort F 1)
         (declare-sort U 0)
         (declare-const a (F U))
         (declare-const b (F U))
         (declare-fun g ((F U) (F U)) Bool)
         (assert (g a b))
         (assert (not (g b a)))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => {
                assert!(
                    m.contains("define-fun"),
                    "model should contain definitions: {m}"
                );
            }
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

/// get-model with arity-2 uninterpreted sort and projection functions.
#[test]
fn command_result_get_model_uninterpreted_sort_arity2() {
    with_script_results(
        "(set-logic QF_UF)
         (declare-sort Pair 2)
         (declare-sort A 0)
         (declare-sort B 0)
         (declare-fun mk (A B) (Pair A B))
         (declare-fun fst ((Pair A B)) A)
         (declare-fun snd ((Pair A B)) B)
         (declare-const x A)
         (declare-const y B)
         (assert (= (fst (mk x y)) x))
         (assert (= (snd (mk x y)) y))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => {
                assert!(
                    m.contains("define-fun"),
                    "model should contain definitions: {m}"
                );
            }
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

/// get-model with nested parameterized uninterpreted sorts.
#[test]
fn command_result_get_model_uninterpreted_sort_nested() {
    with_script_results(
        "(set-logic QF_UF)
         (declare-sort F 1)
         (declare-sort U 0)
         (declare-const a (F (F U)))
         (declare-const b (F U))
         (declare-fun h ((F (F U)) (F U)) (F U))
         (assert (= (h a b) b))
         (check-sat)
         (get-model)",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetModel(m) => {
                assert!(
                    m.contains("define-fun"),
                    "model should contain definitions: {m}"
                );
            }
            other => panic!("expected GetModel, got {other:?}"),
        },
    );
}

// ── ConvertFromCvc5 sort round-trip tests ────────────────────

/// Helper: translate a yaspar-ir Sort to cvc5 and back, asserting the round-trip
/// produces the same string representation.
fn sort_round_trip(script: &str, sort_str: &str) {
    let mut ctx = Context::new();
    let _cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let sort = UntypedAst
        .parse_sort_str(sort_str)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &_cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let csort = sort.to_cvc5(&mut *es.env).unwrap();
    let back = csort.conv_from_cvc5(&mut *es.env).unwrap();
    assert_eq!(sort.to_string(), back.to_string());
}

#[test]
fn from_cvc5_sort_bool() {
    sort_round_trip("(set-logic QF_UF)", "Bool");
}

#[test]
fn from_cvc5_sort_int() {
    sort_round_trip("(set-logic QF_LIA)", "Int");
}

#[test]
fn from_cvc5_sort_real() {
    sort_round_trip("(set-logic QF_LRA)", "Real");
}

#[test]
fn from_cvc5_sort_string() {
    sort_round_trip("(set-logic QF_S)", "String");
}

#[test]
fn from_cvc5_sort_bv() {
    sort_round_trip("(set-logic QF_BV)", "(_ BitVec 32)");
}

#[test]
fn from_cvc5_sort_array() {
    sort_round_trip("(set-logic QF_AUFLIA)", "(Array Int Int)");
}

#[test]
fn from_cvc5_sort_uninterpreted() {
    sort_round_trip("(set-logic QF_UF) (declare-sort U 0)", "U");
}

#[test]
fn from_cvc5_sort_datatype() {
    sort_round_trip(
        "(set-logic ALL)
         (declare-datatype Color ((red) (green) (blue)))",
        "Color",
    );
}

#[test]
fn from_cvc5_sort_parametric_datatype() {
    sort_round_trip(
        "(set-logic ALL)
         (declare-datatype List (par (X) ((nil) (cons (car X) (cdr (List X))))))",
        "(List Int)",
    );
}

#[test]
fn from_cvc5_sort_cache_hit() {
    let mut tm = TermManager::new();
    let csort = tm.integer_sort();
    let mut ctx = Context::new();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let back1 = csort.conv_from_cvc5(&mut env).unwrap();
    let back2 = csort.conv_from_cvc5(&mut env).unwrap();
    assert_eq!(back1, back2);
}

#[test]
fn const_array_translation() {
    // Verify that ((as const (Array Int Int)) 0) translates to cvc5 successfully
    run_script(
        "(set-logic ALL)
         (set-option :arrays-exp true)
         (declare-const a (Array Int Int))
         (assert (= a ((as const (Array Int Int)) 0)))
         (check-sat)",
    );
}

#[test]
fn const_array_nested() {
    // Verify const array in a select expression
    run_script(
        "(set-logic ALL)
         (set-option :arrays-exp true)
         (declare-const x Int)
         (assert (= x (select ((as const (Array Int Int)) 42) 7)))
         (check-sat)",
    );
}

#[test]
fn const_array_bool() {
    // Verify const array with Bool element sort
    run_script(
        "(set-logic ALL)
         (set-option :arrays-exp true)
         (declare-const a (Array Int Bool))
         (assert (= a ((as const (Array Int Bool)) true)))
         (check-sat)",
    );
}

#[test]
fn const_array_negative() {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(
            "(set-logic ALL)
         (set-option :arrays-exp true)
         (declare-const a (Array Int Bool))
         (declare-const b Bool)
         ",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str("(= a ((as const (Array Int Bool)) b))")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);

    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    assert!(term.to_cvc5(&mut env).is_err());
}
/// Helper: translate a yaspar-ir Term to cvc5 and back, asserting the round-trip
/// produces the same string representation.
fn term_round_trip(script: &str, term_str: &str) {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str(term_str)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let cterm = term.to_cvc5(&mut *es.env).unwrap();
    let back = cterm.conv_from_cvc5(&mut *es.env).unwrap();
    assert_eq!(term.to_string(), back.to_string());
}

#[test]
fn from_cvc5_term_bool_true() {
    term_round_trip("(set-logic QF_UF)", "true");
}

#[test]
fn from_cvc5_term_bool_false() {
    term_round_trip("(set-logic QF_UF)", "false");
}

#[test]
fn from_cvc5_term_integer() {
    term_round_trip("(set-logic QF_LIA) (declare-const x Int)", "x");
}

#[test]
fn from_cvc5_term_and() {
    term_round_trip(
        "(set-logic QF_UF) (declare-const a Bool) (declare-const b Bool)",
        "(and a b)",
    );
}

#[test]
fn from_cvc5_term_or() {
    term_round_trip(
        "(set-logic QF_UF) (declare-const a Bool) (declare-const b Bool)",
        "(or a b)",
    );
}

#[test]
fn from_cvc5_term_not() {
    term_round_trip("(set-logic QF_UF) (declare-const a Bool)", "(not a)");
}

#[test]
fn from_cvc5_term_implies() {
    term_round_trip(
        "(set-logic QF_UF) (declare-const a Bool) (declare-const b Bool)",
        "(=> a b)",
    );
}

#[test]
fn from_cvc5_term_eq() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(= x y)",
    );
}

#[test]
fn from_cvc5_term_ite() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const a Bool) (declare-const x Int) (declare-const y Int)",
        "(ite a x y)",
    );
}

#[test]
fn from_cvc5_term_add() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(+ x y)",
    );
}

#[test]
fn from_cvc5_term_gt() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(> x y)",
    );
}

#[test]
fn from_cvc5_term_bv_add() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))",
        "(bvadd x y)",
    );
}

#[test]
fn from_cvc5_term_numeral() {
    term_round_trip("(set-logic QF_LIA) (declare-const x Int)", "(+ x 42)");
}

#[test]
fn from_cvc5_term_bv_literal() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "(bvadd x #b00101010)",
    );
}

#[test]
fn from_cvc5_term_forall() {
    term_round_trip(
        "(set-logic LIA) (declare-const y Int)",
        "(forall ((x Int)) (> x y))",
    );
}

#[test]
fn from_cvc5_term_exists() {
    term_round_trip(
        "(set-logic LIA) (declare-const y Int)",
        "(exists ((x Int)) (= x y))",
    );
}

#[test]
fn from_cvc5_term_regexp_none() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s re.none)",
    );
}

#[test]
fn from_cvc5_term_regexp_all() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s re.all)",
    );
}

#[test]
fn from_cvc5_term_regexp_allchar() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s re.allchar)",
    );
}

#[test]
fn from_cvc5_term_bv2nat() {
    // cvc5 normalizes BitvectorToNat to BitvectorUbvToInt internally,
    // so we test the ubv_to_int round-trip which exercises the same path.
    term_round_trip(
        "(set-logic ALL) (declare-const x (_ BitVec 8))",
        "(ubv_to_int x)",
    );
}

#[test]
fn from_cvc5_term_match() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue)))) (declare-const c Color)",
        "(match c ((Red 1) (Green 2) (Blue 3)))",
    );
}

#[test]
fn from_cvc5_term_match_applied() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Pair 0)) (((mkpair (fst Int) (snd Int))))) (declare-const p Pair)",
        "(match p (((mkpair x y) (+ x y))))",
    );
}

// ── Comprehensive backward translation tests ─────────────────

#[test]
fn from_cvc5_term_forall_pattern() {
    term_round_trip(
        "(set-logic ALL) (declare-fun f (Int) Int)",
        "(forall ((x Int)) (! (> (f x) 0) :pattern ((f x))))",
    );
}

#[test]
fn from_cvc5_term_forall_multi_pattern() {
    term_round_trip(
        "(set-logic ALL) (declare-fun f (Int) Int) (declare-fun g (Int) Int)",
        "(forall ((x Int)) (! (> (f x) (g x)) :pattern ((f x)) :pattern ((g x))))",
    );
}

/// Like [`term_round_trip`], but converts back through a *fresh* environment.
///
/// One environment caches the forward translation, so converting back through it finds the original
/// term in the bimap and never rebuilds anything. A fresh one exercises the backward translation.
fn term_round_trip_rebuilt(script: &str, term_str: &str) {
    let mut ctx = Context::new();
    let cmds = UntypedAst
        .parse_script_str(script)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str(term_str)
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let cterm = {
        let mut env = Cvc5Env::new(&mut tm, &mut ctx);
        let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
        for cmd in &cmds {
            cmd.to_cvc5(&mut es).unwrap();
        }
        term.to_cvc5(&mut *es.env).unwrap()
    };
    let mut fresh = Cvc5Env::new(&mut tm, &mut ctx);
    let back = cterm.conv_from_cvc5(&mut fresh).unwrap();
    assert_eq!(term.to_string(), back.to_string());
}

/// An anti-trigger survives the round trip, i.e. the backward direction reads `INST_NO_PATTERN`.
#[test]
#[cfg(feature = "no-pattern")]
fn from_cvc5_term_forall_no_pattern() {
    term_round_trip_rebuilt(
        "(set-logic ALL) (declare-fun f (Int) Int)",
        "(forall ((x Int)) (! (> (f x) 0) :no-pattern (f x)))",
    );
}

/// Triggers and anti-triggers together, which is the order the forward direction writes them in.
#[test]
#[cfg(feature = "no-pattern")]
fn from_cvc5_term_forall_pattern_and_no_pattern() {
    term_round_trip_rebuilt(
        "(set-logic ALL) (declare-fun f (Int) Int) (declare-fun g (Int) Int)",
        "(forall ((x Int)) (! (> (f x) (g x)) :pattern ((f x)) :no-pattern (g x)))",
    );
}

/// Two anti-triggers, so that the list is walked rather than just its first entry.
#[test]
#[cfg(feature = "no-pattern")]
fn from_cvc5_term_forall_multi_no_pattern() {
    term_round_trip_rebuilt(
        "(set-logic ALL) (declare-fun f (Int) Int) (declare-fun g (Int) Int)",
        "(forall ((x Int)) (! (> (f x) (g x)) :no-pattern (f x) :no-pattern (g x)))",
    );
}

#[test]
fn from_cvc5_term_forall_multi_var() {
    term_round_trip(
        "(set-logic ALL) (declare-fun f (Int Int) Int)",
        "(forall ((x Int) (y Int)) (> (f x y) 0))",
    );
}

#[test]
fn from_cvc5_term_nested_quantifier() {
    term_round_trip(
        "(set-logic ALL) (declare-const a Int)",
        "(forall ((x Int)) (exists ((y Int)) (= (+ x y) a)))",
    );
}

#[test]
fn from_cvc5_term_xor() {
    term_round_trip(
        "(set-logic QF_UF) (declare-const a Bool) (declare-const b Bool)",
        "(xor a b)",
    );
}

#[test]
fn from_cvc5_term_distinct() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int) (declare-const z Int)",
        "(distinct x y z)",
    );
}

#[test]
fn from_cvc5_term_chained_eq() {
    // (= x y z) in cvc5 is n-ary; reverse translates to (and (= x y) (= y z))
    let mut ctx = Context::new();
    let _cmds = UntypedAst
        .parse_script_str(
            "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int) (declare-const z Int)",
        )
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let x = UntypedAst
        .parse_term_str("x")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let y = UntypedAst
        .parse_term_str("y")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let z = UntypedAst
        .parse_term_str("z")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &_cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let cx = x.to_cvc5(&mut *es.env).unwrap();
    let cy = y.to_cvc5(&mut *es.env).unwrap();
    let cz = z.to_cvc5(&mut *es.env).unwrap();
    let eq_xyz = es
        .env
        .term_manager()
        .mk_term(Kind::Equal, &[cx, cy, cz])
        .unwrap();
    let back = eq_xyz.conv_from_cvc5(&mut *es.env).unwrap();
    assert_eq!(back.to_string(), "(and (= x y) (= y z))");
}

#[test]
fn from_cvc5_term_unary_minus() {
    term_round_trip("(set-logic QF_LIA) (declare-const x Int)", "(- x)");
}

#[test]
fn from_cvc5_term_sub() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(- x y)",
    );
}

#[test]
fn from_cvc5_term_mul() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(* x y)",
    );
}

#[test]
fn from_cvc5_term_div() {
    term_round_trip(
        "(set-logic QF_LRA) (declare-const x Real) (declare-const y Real)",
        "(/ x y)",
    );
}

#[test]
fn from_cvc5_term_idiv() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(div x y)",
    );
}

#[test]
fn from_cvc5_term_mod() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(mod x y)",
    );
}

#[test]
fn from_cvc5_term_le() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(<= x y)",
    );
}

#[test]
fn from_cvc5_term_lt() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(< x y)",
    );
}

#[test]
fn from_cvc5_term_ge() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)",
        "(>= x y)",
    );
}

#[test]
fn from_cvc5_term_select_store() {
    term_round_trip(
        "(set-logic QF_AUFLIA) (declare-const a (Array Int Int)) (declare-const i Int) (declare-const v Int)",
        "(select (store a i v) i)",
    );
}

#[test]
fn from_cvc5_term_bv_extract() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "((_ extract 3 0) x)",
    );
}

#[test]
fn from_cvc5_term_bv_zero_extend() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "((_ zero_extend 8) x)",
    );
}

#[test]
fn from_cvc5_term_bv_sign_extend() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "((_ sign_extend 8) x)",
    );
}

#[test]
fn from_cvc5_term_bv_concat() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4))",
        "(concat x y)",
    );
}

#[test]
fn from_cvc5_term_bv_not() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "(bvnot x)",
    );
}

#[test]
fn from_cvc5_term_bv_neg() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "(bvneg x)",
    );
}

#[test]
fn from_cvc5_term_bv_and() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))",
        "(bvand x y)",
    );
}

#[test]
fn from_cvc5_term_bv_or() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))",
        "(bvor x y)",
    );
}

#[test]
fn from_cvc5_term_bv_ult() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))",
        "(bvult x y)",
    );
}

#[test]
fn from_cvc5_term_string_concat() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s1 String) (declare-const s2 String)",
        "(str.++ s1 s2)",
    );
}

#[test]
fn from_cvc5_term_string_len() {
    term_round_trip("(set-logic QF_S) (declare-const s String)", "(str.len s)");
}

#[test]
fn from_cvc5_term_string_literal() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.++ s \"hello\")",
    );
}

#[test]
fn from_cvc5_term_str_to_re() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s (str.to_re \"abc\"))",
    );
}

#[test]
fn from_cvc5_term_re_star() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s (re.* (str.to_re \"a\")))",
    );
}

#[test]
fn from_cvc5_term_uf_application() {
    term_round_trip(
        "(set-logic QF_UFLIA) (declare-fun f (Int Int) Int) (declare-const x Int) (declare-const y Int)",
        "(f x y)",
    );
}

#[test]
fn from_cvc5_term_datatype_constructor_nullary() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue))))",
        "Red",
    );
}

#[test]
fn from_cvc5_term_datatype_constructor_applied() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Pair 0)) (((mkpair (fst Int) (snd Int))))) (declare-const x Int)",
        "(mkpair x 42)",
    );
}

#[test]
fn from_cvc5_term_datatype_selector() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Pair 0)) (((mkpair (fst Int) (snd Int))))) (declare-const p Pair)",
        "(fst p)",
    );
}

#[test]
fn from_cvc5_term_datatype_tester() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue)))) (declare-const c Color)",
        "((_ is Red) c)",
    );
}

#[test]
fn from_cvc5_term_match_wildcard() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue)))) (declare-const c Color)",
        "(match c ((Red 1) (x 0)))",
    );
}

#[test]
fn from_cvc5_term_real_literal() {
    // The forward-cached round-trip returns the original Term unchanged.
    let mut ctx = Context::new();
    let _cmds = UntypedAst
        .parse_script_str("(set-logic QF_LRA) (declare-const x Real)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str("(+ x 1.5)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &_cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let cterm = term.to_cvc5(&mut *es.env).unwrap();
    let back = cterm.conv_from_cvc5(&mut *es.env).unwrap();
    assert_eq!(back.to_string(), "(+ x 1.5)");
}

#[test]
fn from_cvc5_term_let_eliminated() {
    // let bindings are eliminated during forward translation; the reverse should still work
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int)",
        "(+ (+ x 1) (+ x 1))",
    );
}

#[test]
fn from_cvc5_term_deeply_nested() {
    term_round_trip(
        "(set-logic QF_LIA) (declare-const x Int)",
        "(+ (+ (+ (+ x 1) 2) 3) 4)",
    );
}

#[test]
fn from_cvc5_term_implies_chain() {
    // cvc5 normalizes (=> a b c) to (=> a (=> b c))
    term_round_trip(
        "(set-logic QF_UF) (declare-const a Bool) (declare-const b Bool) (declare-const c Bool)",
        "(=> a (=> b c))",
    );
}

#[test]
fn from_cvc5_term_real_integer_value() {
    // Real value that is integral (no division) — should produce a decimal
    let mut ctx = Context::new();
    let _cmds = UntypedAst
        .parse_script_str("(set-logic QF_LRA) (declare-const x Real)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str("(+ x 3.0)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &_cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let cterm = term.to_cvc5(&mut *es.env).unwrap();
    let back = cterm.conv_from_cvc5(&mut *es.env).unwrap();
    // cvc5 returns "3" for the real value 3.0; reverse produces (/ 3 1) or 3.0
    assert!(back.to_string().contains("3"));
}

#[test]
fn from_cvc5_term_real_in_lira() {
    // The forward-cached round-trip returns the original Term unchanged.
    let mut ctx = Context::new();
    let _cmds = UntypedAst
        .parse_script_str("(set-logic AUFLIRA) (declare-const x Real)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str("(+ x 1.5)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &_cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let cterm = term.to_cvc5(&mut *es.env).unwrap();
    let back = cterm.conv_from_cvc5(&mut *es.env).unwrap();
    assert_eq!(back.to_string(), "(+ x 1.5)");
}

#[test]
fn from_cvc5_term_bv_rotate_left() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "((_ rotate_left 3) x)",
    );
}

#[test]
fn from_cvc5_term_bv_rotate_right() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8))",
        "((_ rotate_right 3) x)",
    );
}

#[test]
fn from_cvc5_term_bv_repeat() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 4))",
        "((_ repeat 2) x)",
    );
}

#[test]
#[cfg(feature = "z3-bv-funs")]
fn from_cvc5_term_int2bv() {
    term_round_trip("(set-logic ALL) (declare-const x Int)", "((_ int2bv 8) x)");
}

#[test]
fn from_cvc5_term_re_power() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s ((_ re.^ 3) (str.to_re \"a\")))",
    );
}

#[test]
fn from_cvc5_term_re_loop() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s ((_ re.loop 2 5) (str.to_re \"a\")))",
    );
}

#[test]
fn from_cvc5_term_string_contains() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.contains s \"hello\")",
    );
}

#[test]
fn from_cvc5_term_abs() {
    term_round_trip("(set-logic QF_NIA) (declare-const x Int)", "(abs x)");
}

#[test]
fn from_cvc5_term_to_real() {
    term_round_trip("(set-logic AUFLIRA) (declare-const x Int)", "(to_real x)");
}

#[test]
fn from_cvc5_term_to_int() {
    term_round_trip("(set-logic AUFLIRA) (declare-const x Real)", "(to_int x)");
}

#[test]
fn from_cvc5_term_bv_slt() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))",
        "(bvslt x y)",
    );
}

#[test]
fn from_cvc5_term_bv_sdiv() {
    term_round_trip(
        "(set-logic QF_BV) (declare-const x (_ BitVec 8)) (declare-const y (_ BitVec 8))",
        "(bvsdiv x y)",
    );
}

#[test]
fn from_cvc5_term_re_union() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s (re.union (str.to_re \"a\") (str.to_re \"b\")))",
    );
}

#[test]
fn from_cvc5_term_re_inter() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s (re.inter (re.* (str.to_re \"a\")) (re.* (str.to_re \"b\"))))",
    );
}

#[test]
fn from_cvc5_term_re_comp() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.in_re s (re.comp (str.to_re \"a\")))",
    );
}

#[test]
fn from_cvc5_term_str_replace() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.replace s \"a\" \"b\")",
    );
}

#[test]
fn from_cvc5_term_str_indexof() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.indexof s \"a\" 0)",
    );
}

#[test]
fn from_cvc5_term_str_substr() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.substr s 0 3)",
    );
}

#[test]
fn from_cvc5_term_str_prefixof() {
    term_round_trip(
        "(set-logic QF_S) (declare-const s String)",
        "(str.prefixof \"he\" s)",
    );
}

#[test]
fn from_cvc5_term_hex_bv_literal() {
    // The forward-cached round-trip returns the original Term unchanged.
    let mut ctx = Context::new();
    let _cmds = UntypedAst
        .parse_script_str("(set-logic QF_BV) (declare-const x (_ BitVec 8))")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let term = UntypedAst
        .parse_term_str("(bvadd x #xab)")
        .unwrap()
        .type_check(&mut ctx)
        .unwrap();
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
    for cmd in &_cmds {
        cmd.to_cvc5(&mut es).unwrap();
    }
    let cterm = term.to_cvc5(&mut *es.env).unwrap();
    let back = cterm.conv_from_cvc5(&mut *es.env).unwrap();
    assert_eq!(back.to_string(), "(bvadd x #xab)");
}

#[test]
fn from_cvc5_term_exists_with_pattern() {
    term_round_trip(
        "(set-logic ALL) (declare-fun f (Int) Int)",
        "(exists ((x Int)) (! (= (f x) 0) :pattern ((f x))))",
    );
}

#[test]
fn from_cvc5_term_match_wildcard_catchall() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue)))) (declare-const c Color)",
        "(match c ((Red 1) (x 0)))",
    );
}

#[test]
fn from_cvc5_term_parametric_datatype_constructor() {
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
         (declare-const x Int)",
        "(cons x (as nil (List Int)))",
    );
}

#[test]
fn from_cvc5_term_parametric_datatype_selector() {
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
         (declare-const l (List Int))",
        "(head l)",
    );
}

#[test]
fn from_cvc5_term_parametric_datatype_tester() {
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
         (declare-const l (List Int))",
        "((_ is cons) l)",
    );
}

#[test]
fn from_cvc5_term_match_anonymous_wildcard() {
    // Wildcard without a variable name: (_ 0)
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue)))) (declare-const c Color)",
        "(match c ((Red 1) (_ 0)))",
    );
}

#[test]
fn from_cvc5_term_match_applied_with_anonymous_arg() {
    // Applied pattern with anonymous wildcard in selector position
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Pair 0)) (((mkpair (fst Int) (snd Int))))) (declare-const p Pair)",
        "(match p (((mkpair x _) x)))",
    );
}

#[test]
fn from_cvc5_term_match_multiple_arms() {
    term_round_trip(
        "(set-logic ALL) (declare-datatypes ((Color 0)) (((Red) (Green) (Blue)))) (declare-const c Color)",
        "(match c ((Red 10) (Green 20) (Blue 30)))",
    );
}

#[test]
fn from_cvc5_term_match_nested() {
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
         (declare-const l (List Int))",
        "(match l ((nil 0) ((cons h t) (match t ((nil h) ((cons h2 t2) (+ h h2)))))))",
    );
}

#[test]
fn from_cvc5_term_const_array() {
    term_round_trip(
        "(set-logic ALL) (set-option :arrays-exp true) (declare-const a (Array Int Int))",
        "((as const (Array Int Int)) 0)",
    );
}

#[test]
fn from_cvc5_term_const_array_bool() {
    term_round_trip(
        "(set-logic ALL) (set-option :arrays-exp true) (declare-const a (Array Int Bool))",
        "((as const (Array Int Bool)) true)",
    );
}

// ── Tests for parametric match pattern constructor resolution ─────────
// These exercise the else branch in translate_match_case_from_cvc5 where
// ctor_term.has_symbol() is false (parametric/instantiated constructors).

#[test]
fn from_cvc5_match_parametric_nullary_single() {
    // Parametric List with nil (nullary) in a match pattern
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
         (declare-const l (List Int))",
        "(match l ((nil 0) ((cons h t) 1)))",
    );
}

#[test]
fn from_cvc5_match_parametric_multi_nullary() {
    // Parametric datatype with multiple nullary constructors — the key regression case.
    // The old code would always pick the first nullary constructor; this verifies each
    // nullary constructor is correctly identified.
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((Maybe 1)) ((par (T) ((nothing) (just (val T)) (unknown)))))
         (declare-const m (Maybe Int))",
        "(match m ((nothing 0) ((just x) x) (unknown (- 1))))",
    );
}

#[test]
fn from_cvc5_match_parametric_second_nullary() {
    // Match where the second nullary constructor appears — ensures we don't just pick the first.
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((Maybe 1)) ((par (T) ((nothing) (just (val T)) (unknown)))))
         (declare-const m (Maybe Int))",
        "(match m (((just x) x) (nothing 1) (unknown 2)))",
    );
}

#[test]
fn from_cvc5_match_parametric_bool_instantiation() {
    // Same parametric datatype instantiated at Bool
    term_round_trip(
        "(set-logic ALL)
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))
         (declare-const l (List Bool))",
        "(match l ((nil false) ((cons h t) h)))",
    );
}

// ── Backward translation built directly from cvc5 APIs ───────
//
// These tests construct cvc5 terms using only cvc5's own builders
// (no yaspar-ir parsing or term construction), then back-translate via
// `conv_from_cvc5` and compare the resulting yaspar-ir term's
// SMT-LIB-formatted `to_string()` against an expected literal.

/// Build a cvc5 environment, run a closure that constructs a CTerm using cvc5
/// APIs only, and assert that the back-translated yaspar-ir term's string
/// representation matches `expected`.
fn assert_back_eq<F>(expected: &str, build: F)
where
    F: FnOnce(&mut TermManager) -> CTerm,
{
    let mut tm = TermManager::new();
    let cterm = build(&mut tm);
    let mut ctx = Context::new();
    ctx.ensure_logic();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let back = cterm.conv_from_cvc5(&mut env).unwrap();
    assert_eq!(back.to_string(), expected);
}

#[test]
fn back_from_cvc5_api_bool_true() {
    assert_back_eq("true", |tm| tm.mk_true());
}

#[test]
fn back_from_cvc5_api_bool_false() {
    assert_back_eq("false", |tm| tm.mk_false());
}

#[test]
fn back_from_cvc5_api_integer_literal() {
    assert_back_eq("42", |tm| tm.mk_integer(42));
}

#[test]
fn back_from_cvc5_api_const_int() {
    assert_back_eq("x", |tm| {
        let int_sort = tm.integer_sort();
        tm.mk_const(int_sort, "x").unwrap()
    });
}

#[test]
fn back_from_cvc5_api_add() {
    assert_back_eq("(+ x 1)", |tm| {
        let int_sort = tm.integer_sort();
        let x = tm.mk_const(int_sort, "x").unwrap();
        let one = tm.mk_integer(1);
        tm.mk_term(Kind::Add, &[x, one]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_sub() {
    assert_back_eq("(- x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Sub, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_mul() {
    assert_back_eq("(* x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Mult, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_neg() {
    assert_back_eq("(- x)", |tm| {
        let int_sort = tm.integer_sort();
        let x = tm.mk_const(int_sort, "x").unwrap();
        tm.mk_term(Kind::Neg, &[x]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_lt() {
    assert_back_eq("(< x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Lt, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_le() {
    assert_back_eq("(<= x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Leq, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_gt() {
    assert_back_eq("(> x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Gt, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_ge() {
    assert_back_eq("(>= x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Geq, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_and() {
    assert_back_eq("(and a b)", |tm| {
        let bool_sort = tm.boolean_sort();
        let a = tm.mk_const(bool_sort.clone(), "a").unwrap();
        let b = tm.mk_const(bool_sort, "b").unwrap();
        tm.mk_term(Kind::And, &[a, b]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_or() {
    assert_back_eq("(or a b)", |tm| {
        let bool_sort = tm.boolean_sort();
        let a = tm.mk_const(bool_sort.clone(), "a").unwrap();
        let b = tm.mk_const(bool_sort, "b").unwrap();
        tm.mk_term(Kind::Or, &[a, b]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_not() {
    assert_back_eq("(not a)", |tm| {
        let bool_sort = tm.boolean_sort();
        let a = tm.mk_const(bool_sort, "a").unwrap();
        tm.mk_term(Kind::Not, &[a]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_xor() {
    assert_back_eq("(xor a b)", |tm| {
        let bool_sort = tm.boolean_sort();
        let a = tm.mk_const(bool_sort.clone(), "a").unwrap();
        let b = tm.mk_const(bool_sort, "b").unwrap();
        tm.mk_term(Kind::Xor, &[a, b]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_implies() {
    assert_back_eq("(=> a b)", |tm| {
        let bool_sort = tm.boolean_sort();
        let a = tm.mk_const(bool_sort.clone(), "a").unwrap();
        let b = tm.mk_const(bool_sort, "b").unwrap();
        tm.mk_term(Kind::Implies, &[a, b]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_eq() {
    assert_back_eq("(= x y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Equal, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_eq_chain_three() {
    // n-ary cvc5 equality back-translates to a conjunction of pairwise equalities
    assert_back_eq("(and (= x y) (= y z))", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int.clone(), "y").unwrap();
        let z = tm.mk_const(int, "z").unwrap();
        tm.mk_term(Kind::Equal, &[x, y, z]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_distinct() {
    assert_back_eq("(distinct x y z)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int.clone(), "y").unwrap();
        let z = tm.mk_const(int, "z").unwrap();
        tm.mk_term(Kind::Distinct, &[x, y, z]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_ite() {
    assert_back_eq("(ite a x y)", |tm| {
        let int = tm.integer_sort();
        let bool_sort = tm.boolean_sort();
        let a = tm.mk_const(bool_sort, "a").unwrap();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::Ite, &[a, x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_uf_application() {
    assert_back_eq("(f x y)", |tm| {
        let int = tm.integer_sort();
        let fun_sort = tm
            .mk_fun_sort(&[int.clone(), int.clone()], int.clone())
            .unwrap();
        let f = tm.mk_const(fun_sort, "f").unwrap();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        tm.mk_term(Kind::ApplyUf, &[f, x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_select_store() {
    assert_back_eq("(select (store a i v) i)", |tm| {
        let int = tm.integer_sort();
        let arr = tm.mk_array_sort(int.clone(), int.clone()).unwrap();
        let a = tm.mk_const(arr, "a").unwrap();
        let i = tm.mk_const(int.clone(), "i").unwrap();
        let v = tm.mk_const(int, "v").unwrap();
        let store = tm.mk_term(Kind::Store, &[a, i.clone(), v]).unwrap();
        tm.mk_term(Kind::Select, &[store, i]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_add() {
    assert_back_eq("(bvadd x y)", |tm| {
        let bv8 = tm.mk_bv_sort(8).unwrap();
        let x = tm.mk_const(bv8.clone(), "x").unwrap();
        let y = tm.mk_const(bv8, "y").unwrap();
        tm.mk_term(Kind::BitvectorAdd, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_not() {
    assert_back_eq("(bvnot x)", |tm| {
        let bv_sort = tm.mk_bv_sort(8).unwrap();
        let x = tm.mk_const(bv_sort, "x").unwrap();
        tm.mk_term(Kind::BitvectorNot, &[x]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_concat() {
    assert_back_eq("(concat x y)", |tm| {
        let bv4 = tm.mk_bv_sort(4).unwrap();
        let x = tm.mk_const(bv4.clone(), "x").unwrap();
        let y = tm.mk_const(bv4, "y").unwrap();
        tm.mk_term(Kind::BitvectorConcat, &[x, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_extract() {
    assert_back_eq("((_ extract 3 0) x)", |tm| {
        let bv_sort = tm.mk_bv_sort(8).unwrap();
        let x = tm.mk_const(bv_sort, "x").unwrap();
        let op = tm.mk_op(Kind::BitvectorExtract, &[3, 0]).unwrap();
        tm.mk_term_from_op(op, &[x]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_zero_extend() {
    assert_back_eq("((_ zero_extend 8) x)", |tm| {
        let bv_sort = tm.mk_bv_sort(8).unwrap();
        let x = tm.mk_const(bv_sort, "x").unwrap();
        let op = tm.mk_op(Kind::BitvectorZeroExtend, &[8]).unwrap();
        tm.mk_term_from_op(op, &[x]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_repeat() {
    assert_back_eq("((_ repeat 2) x)", |tm| {
        let bv_sort = tm.mk_bv_sort(4).unwrap();
        let x = tm.mk_const(bv_sort, "x").unwrap();
        let op = tm.mk_op(Kind::BitvectorRepeat, &[2]).unwrap();
        tm.mk_term_from_op(op, &[x]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_bv_rotate_left() {
    assert_back_eq("((_ rotate_left 3) x)", |tm| {
        let bv_sort = tm.mk_bv_sort(8).unwrap();
        let x = tm.mk_const(bv_sort, "x").unwrap();
        let op = tm.mk_op(Kind::BitvectorRotateLeft, &[3]).unwrap();
        tm.mk_term_from_op(op, &[x]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_string_concat() {
    assert_back_eq("(str.++ s1 s2)", |tm| {
        let str_sort = tm.string_sort();
        let s1 = tm.mk_const(str_sort.clone(), "s1").unwrap();
        let s2 = tm.mk_const(str_sort, "s2").unwrap();
        tm.mk_term(Kind::StringConcat, &[s1, s2]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_string_len() {
    assert_back_eq("(str.len s)", |tm| {
        let string_sort = tm.string_sort();
        let s = tm.mk_const(string_sort, "s").unwrap();
        tm.mk_term(Kind::StringLength, &[s]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_re_none() {
    assert_back_eq("re.none", |tm| tm.mk_regexp_none());
}

#[test]
fn back_from_cvc5_api_re_all() {
    assert_back_eq("re.all", |tm| tm.mk_regexp_all());
}

#[test]
fn back_from_cvc5_api_re_allchar() {
    assert_back_eq("re.allchar", |tm| tm.mk_regexp_allchar());
}

#[test]
fn back_from_cvc5_api_forall() {
    assert_back_eq("(forall ((x Int)) (> x 0))", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_var(int, "x").unwrap();
        let zero = tm.mk_integer(0);
        let body = tm.mk_term(Kind::Gt, &[x.clone(), zero]).unwrap();
        let bound = tm
            .mk_term(Kind::VariableList, std::slice::from_ref(&x))
            .unwrap();
        tm.mk_term(Kind::Forall, &[bound, body]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_exists() {
    assert_back_eq("(exists ((x Int)) (= x 0))", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_var(int, "x").unwrap();
        let zero = tm.mk_integer(0);
        let body = tm.mk_term(Kind::Equal, &[x.clone(), zero]).unwrap();
        let bound = tm
            .mk_term(Kind::VariableList, std::slice::from_ref(&x))
            .unwrap();
        tm.mk_term(Kind::Exists, &[bound, body]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_nested_arithmetic() {
    assert_back_eq("(+ (* x 2) y)", |tm| {
        let int = tm.integer_sort();
        let x = tm.mk_const(int.clone(), "x").unwrap();
        let y = tm.mk_const(int, "y").unwrap();
        let two = tm.mk_integer(2);
        let mul = tm.mk_term(Kind::Mult, &[x, two]).unwrap();
        tm.mk_term(Kind::Add, &[mul, y]).unwrap()
    });
}

#[test]
fn back_from_cvc5_api_datatype_nullary_constructor() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    solver.set_logic("ALL").unwrap();
    let red = tm.mk_dt_cons_decl("Red");
    let green = tm.mk_dt_cons_decl("Green");
    let blue = tm.mk_dt_cons_decl("Blue");
    let color_sort = solver.declare_dt("Color", &[red, green, blue]).unwrap();
    let dt = color_sort.datatype().unwrap();
    let ctor = dt.constructor(0).unwrap().term();
    let red_term = tm.mk_term(Kind::ApplyConstructor, &[ctor]).unwrap();

    let mut ctx = Context::new();
    ctx.ensure_logic();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let back = red_term.conv_from_cvc5(&mut env).unwrap();
    assert_eq!(back.to_string(), "Red");
}

#[test]
fn back_from_cvc5_api_datatype_applied_constructor() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    solver.set_logic("ALL").unwrap();
    let int = tm.integer_sort();
    let mut mkpair = tm.mk_dt_cons_decl("mkpair");
    mkpair.add_selector("fst", int.clone()).unwrap();
    mkpair.add_selector("snd", int.clone()).unwrap();
    let pair_sort = solver.declare_dt("Pair", &[mkpair]).unwrap();
    let dt = pair_sort.datatype().unwrap();
    let ctor = dt.constructor(0).unwrap().term();
    let one = tm.mk_integer(1);
    let two = tm.mk_integer(2);
    let pair = tm
        .mk_term(Kind::ApplyConstructor, &[ctor, one, two])
        .unwrap();

    let mut ctx = Context::new();
    ctx.ensure_logic();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let back = pair.conv_from_cvc5(&mut env).unwrap();
    assert_eq!(back.to_string(), "(mkpair 1 2)");
}

#[test]
fn back_from_cvc5_api_datatype_selector() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    solver.set_logic("ALL").unwrap();
    let int = tm.integer_sort();
    let mut mkpair = tm.mk_dt_cons_decl("mkpair");
    mkpair.add_selector("fst", int.clone()).unwrap();
    mkpair.add_selector("snd", int.clone()).unwrap();
    let pair_sort = solver.declare_dt("Pair", &[mkpair]).unwrap();
    let dt = pair_sort.datatype().unwrap();
    let sel = dt.constructor(0).unwrap().selector(0).unwrap().term();
    let p = tm.mk_const(pair_sort, "p").unwrap();
    let fst_p = tm.mk_term(Kind::ApplySelector, &[sel, p]).unwrap();

    let mut ctx = Context::new();
    ctx.ensure_logic();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let back = fst_p.conv_from_cvc5(&mut env).unwrap();
    assert_eq!(back.to_string(), "(fst p)");
}

#[test]
fn back_from_cvc5_api_datatype_tester() {
    let mut tm = TermManager::new();
    let mut solver = Solver::new(&tm);
    solver.set_logic("ALL").unwrap();
    let red = tm.mk_dt_cons_decl("Red");
    let green = tm.mk_dt_cons_decl("Green");
    let blue = tm.mk_dt_cons_decl("Blue");
    let color_sort = solver.declare_dt("Color", &[red, green, blue]).unwrap();
    let dt = color_sort.datatype().unwrap();
    let tester = dt.constructor(0).unwrap().tester_term();
    let c = tm.mk_const(color_sort, "c").unwrap();
    let is_red = tm.mk_term(Kind::ApplyTester, &[tester, c]).unwrap();

    let mut ctx = Context::new();
    ctx.ensure_logic();
    let mut env = Cvc5Env::new(&mut tm, &mut ctx);
    let back = is_red.conv_from_cvc5(&mut env).unwrap();
    assert_eq!(back.to_string(), "((_ is Red) c)");
}

#[test]
fn back_from_cvc5_api_const_array() {
    assert_back_eq("((as const (Array Int Int)) 0)", |tm| {
        let int = tm.integer_sort();
        let arr = tm.mk_array_sort(int.clone(), int).unwrap();
        let zero = tm.mk_integer(0);
        tm.mk_const_array(arr, zero).unwrap()
    });
}

// ── Mutual datatype sort cache eviction tests ───────────────

/// Mutually-declared datatypes: a sort used as a field type in a sibling
/// datatype must resolve to the *finalized* sort after declaration, not to
/// the unresolved placeholder that was in dt_sorts during construction.
/// Without the stale sort_cache eviction fix this panics with a sort
/// identity mismatch ("argument type is not the type of the function's
/// argument type").
#[test]
fn mutual_datatypes_sort_cache_eviction() {
    run_script(
        "(set-logic ALL)
         (declare-datatypes ((A 0) (B 0))
           (((mkA (getB B)) (baseA))
            ((mkB (getA A)))))
         (declare-const a A)
         (declare-const b B)
         (assert (= a (mkA b)))
         (assert (= b (mkB a)))
         (check-sat)",
    );
}

// ── Negative numeric model values (regression for the `UBig` parse bug) ───────
//
// cvc5 returns a negative integer's value as the signed string "-5", and a
// rational with negative numerator as "-3/4". `conv_from_cvc5` previously parsed
// these into `UBig`, which errored ("Big integer parse error: invalid digit").
// They must round-trip back to the unary-minus term form `(- n)`.

#[test]
fn get_value_negative_integer() {
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (= x (- 5)))
         (check-sat)
         (get-value (x))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 1);
                assert_eq!(vals[0].to_string(), "(- 5)");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

#[test]
fn get_value_negative_integer_nested() {
    // A negative integer nested inside a larger value must also convert, since
    // `conv_from_cvc5` recurses. Here the value of `(+ x 0)` is the negative model.
    with_script_results(
        "(set-logic QF_LIA)
         (declare-const x Int)
         (assert (= x (- 42)))
         (check-sat)
         (get-value ((+ x 1)))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 1);
                assert_eq!(vals[0].to_string(), "(- 41)");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

#[test]
fn get_value_negative_rational_pure_real() {
    // Pure-`Real` logic (no Int theory) exercises the rational branch that also
    // parsed into `UBig`; a negative numerator must round-trip.
    with_script_results(
        "(set-logic QF_LRA)
         (declare-const x Real)
         (assert (= x (- (/ 3.0 4.0))))
         (check-sat)
         (get-value (x))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 1);
                assert_eq!(vals[0].to_string(), "(/ (- 3.0) 4.0)");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

// ── Stack safety of the reverse translation ──────────────────

/// Depth the reverse translation is expected to survive, and a stack far too small to hold that
/// many native frames: the translation is only flat if it never grows one per level.
const DEEP: usize = 100_000;
const SMALL_STACK: usize = 256 * 1024;

/// Runs `f` where a per-level native frame cannot fit.
///
/// What comes back is only whether the translation succeeded: printing the result or dropping it
/// recurses too (`Display` and `Drop` for a hashconsed term are still native recursions), so `f`
/// leaks what it built rather than testing those here.
fn on_small_stack(f: impl FnOnce() -> bool + Send + 'static) -> bool {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(f)
        .expect("spawn")
        .join()
        .expect("the reverse translation overflowed the stack")
}

#[test]
fn deep_term_translation_is_flat() {
    assert!(on_small_stack(|| {
        let mut tm = TermManager::new();
        let mut ct = tm.mk_true();
        for _ in 0..DEEP {
            ct = tm.mk_term(Kind::Not, &[ct]).unwrap();
        }
        let mut ctx = Context::new();
        ctx.ensure_logic();
        let mut env = Cvc5Env::new(&mut tm, &mut ctx);
        let ok = ct.conv_from_cvc5(&mut env).is_ok();
        std::mem::forget(env);
        std::mem::forget(ct);
        std::mem::forget(ctx);
        std::mem::forget(tm);
        ok
    }));
}

#[test]
fn deep_sort_translation_is_flat() {
    assert!(on_small_stack(|| {
        let mut tm = TermManager::new();
        let mut cs = tm.integer_sort();
        for _ in 0..DEEP {
            let int_sort = tm.integer_sort();
            cs = tm.mk_array_sort(int_sort, cs).unwrap();
        }
        let mut ctx = Context::new();
        ctx.ensure_logic();
        let mut env = Cvc5Env::new(&mut tm, &mut ctx);
        let ok = cs.conv_from_cvc5(&mut env).is_ok();
        std::mem::forget(env);
        std::mem::forget(cs);
        std::mem::forget(ctx);
        std::mem::forget(tm);
        ok
    }));
}

/// Nested quantifiers go through the pattern-collecting body translation, which is a member of the
/// same cycle: nesting them must not cost native frames either.
#[test]
fn deep_nested_quantifiers_are_flat() {
    assert!(on_small_stack(|| {
        let mut tm = TermManager::new();
        let bool_sort = tm.boolean_sort();
        let mut body = tm.mk_true();
        for i in 0..DEEP {
            let v = tm.mk_var(bool_sort.clone(), &format!("x{i}")).unwrap();
            let vlist = tm.mk_term(Kind::VariableList, &[v]).unwrap();
            body = tm.mk_term(Kind::Forall, &[vlist, body]).unwrap();
        }
        let mut ctx = Context::new();
        ctx.ensure_logic();
        let mut env = Cvc5Env::new(&mut tm, &mut ctx);
        let ok = body.conv_from_cvc5(&mut env).is_ok();
        std::mem::forget(env);
        std::mem::forget(body);
        std::mem::forget(bool_sort);
        std::mem::forget(ctx);
        std::mem::forget(tm);
        ok
    }));
}

// ── Stack safety of the forward translation ──────────────────

/// The forward direction nests the same way the reverse one does: an array's element sort is a sort,
/// and a parametric sort's arguments are sorts.
#[test]
fn deep_forward_sort_translation_is_flat() {
    assert!(on_small_stack(|| {
        let mut ctx = Context::new();
        ctx.ensure_logic();
        let mut s = ctx.int_sort();
        for _ in 0..DEEP {
            let int = ctx.int_sort();
            s = ctx.array_sort(int, s);
        }
        let mut tm = TermManager::new();
        let mut env = Cvc5Env::new(&mut tm, &mut ctx);
        let ok = s.to_cvc5(&mut env).is_ok();
        std::mem::forget(env);
        std::mem::forget(s);
        std::mem::forget(ctx);
        std::mem::forget(tm);
        ok
    }));
}

/// A parametric sort's arguments are reached through the same descent, one level per link, and they
/// go through the loop that translates an argument list rather than through the array branch.
#[test]
fn deep_forward_parametric_sort_translation_is_flat() {
    assert!(on_small_stack(|| {
        let mut ctx = Context::new();
        let cmds = UntypedAst
            .parse_script_str("(set-logic ALL) (declare-sort Box 1)")
            .expect("parse")
            .type_check(&mut ctx)
            .expect("type check");
        let mut s = ctx.int_sort();
        for _ in 0..DEEP {
            let name = ctx.allocate_symbol("Box");
            s = ctx.sort_n(name, vec![s]);
        }
        let mut tm = TermManager::new();
        let mut solver = Solver::new(&tm);
        let mut env = Cvc5Env::new(&mut tm, &mut ctx);
        // `Box` has to reach the solver, or the sort is unknown and the error path prints it —
        // which is a native recursion of its own, on this branch.
        let mut es = Cvc5EnvSolver::new(&mut env, &mut solver);
        for cmd in &cmds {
            cmd.to_cvc5(&mut es).expect("declare-sort");
        }
        let ok = s.to_cvc5(es.env).is_ok();
        std::mem::forget(env);
        std::mem::forget(s);
        std::mem::forget(cmds);
        std::mem::forget(ctx);
        std::mem::forget(solver);
        std::mem::forget(tm);
        ok
    }));
}

// ── Shadowing of sorts in datatype declarations ──────────────

/// A `par` parameter shadows a datatype of its name declared in the same group, which the other
/// datatypes of the group still see.
#[test]
fn shadowing_param_shadows_datatype_in_group() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatypes ((X 0) (L 1) (Y 0))
           (((mkx (vx Int)))
            (par (X) ((nil) (cons (hd X) (tl (L X)))))
            ((mky (vy X)))))
         (declare-const l (L Bool))
         (declare-const y Y)
         (assert (hd l))
         (assert (= (vx (vy y)) 1))
         (check-sat)",
    ));
}

/// A `par` parameter shadows a declared sort of its name, which is visible again afterwards.
#[test]
fn shadowing_param_shadows_declared_sort() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-sort X 0)
         (declare-datatype L (par (X) ((nil) (cons (hd X) (tl (L X))))))
         (declare-const l (L Int))
         (declare-const x X)
         (assert (= (hd l) 1))
         (assert (= x x))
         (check-sat)",
    ));
}

/// Parameters of the same name in two declarations are two parameters.
#[test]
fn shadowing_params_of_two_declarations() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatype L (par (X) ((nil) (cons (hd X) (tl (L X))))))
         (declare-datatype M (par (X) ((mk (m X)))))
         (declare-const l (L Bool))
         (declare-const v (M Int))
         (assert (hd l))
         (assert (= (m v) 1))
         (check-sat)",
    ));
}

/// A sort declared after a datatype whose parameter has its name is not shadowed.
#[test]
fn shadowing_param_out_of_scope() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-datatype L (par (X) ((nil) (cons (hd X) (tl (L X))))))
         (declare-sort X 0)
         (declare-const x X)
         (declare-const l (L X))
         (assert (= (hd l) x))
         (check-sat)",
    ));
}

/// Two datatypes of one group with a parameter of the same name: each selector gets its own
/// datatype's parameter, so `B Int` instantiates both.
#[test]
fn shadowing_params_of_two_datatypes_in_group() {
    with_script_results(
        "(set-logic ALL)
         (declare-datatypes ((A 1) (B 1))
           ((par (T) ((mkA (a T))))
            (par (T) ((mkB (b T) (ab (A T)))))))
         (declare-const x (B Int))
         (assert (= (b x) 5))
         (assert (= (a (ab x)) 7))
         (check-sat)
         (get-value ((b x) (a (ab x))))",
        &[("produce-models", "true")],
        |results| match results.last().unwrap() {
            CommandResult::GetValue(vals) => {
                assert_eq!(vals.len(), 2);
                assert_eq!(vals[0].to_string(), "5");
                assert_eq!(vals[1].to_string(), "7");
            }
            other => panic!("expected GetValue, got {other:?}"),
        },
    );
}

// ── :global-declarations ─────────────────────────────────────

/// Under `:global-declarations`, declarations survive `pop` and `reset-assertions` in the
/// translation too.
#[test]
fn global_declarations_survive_pop_and_reset() {
    assert!(check_sat(
        "(set-option :global-declarations true)
         (set-logic ALL)
         (push 1)
         (declare-const x Int)
         (declare-datatype D ((c (f Int))))
         (pop 1)
         (assert (> x 0))
         (assert (= (f (c 1)) 1))
         (check-sat)",
    ));
    assert!(check_sat(
        "(set-option :global-declarations true)
         (set-logic ALL)
         (declare-sort S 0)
         (declare-const s S)
         (declare-fun g (Int) Int)
         (reset-assertions)
         (assert (= s s))
         (assert (= (g 1) 2))
         (check-sat)",
    ));
}

/// A `define-fun` may take and return regular expressions (#180).
#[test]
fn define_fun_over_reglan() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-const s String)
         (define-fun k ((r RegLan)) Bool (str.in_re s r))
         (define-fun h ((x String)) RegLan (re.* (str.to_re x)))
         (define-const c RegLan (str.to_re \"a\"))
         (assert (k (h \"a\")))
         (assert (k c))
         (check-sat)",
    ));
}

/// `(_ divisible n)` translates to cvc5 and back (#170).
#[test]
fn divisible_translation() {
    assert!(check_sat(
        "(set-logic ALL)
         (declare-const w Int)
         (assert ((_ divisible 3) w))
         (assert (> w 4))
         (check-sat)",
    ));
    assert!(!check_sat(
        "(set-logic ALL)
         (declare-const w Int)
         (assert ((_ divisible 4) w))
         (assert (= w 6))
         (check-sat)",
    ));
    term_round_trip(
        "(set-logic ALL) (declare-const w Int)",
        "((_ divisible 3) w)",
    );
}
