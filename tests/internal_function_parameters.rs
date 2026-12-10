// Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

use yaspar_ir::ast::{
    AtsLib, CheckedApi, Context, Dialect, FreshVar, ObjectAllocatorExt, SmtLib, Typecheck,
};
use yaspar_ir::untyped::UntypedAst;

fn error<T>(result: Result<T, String>) -> String {
    match result {
        Ok(_) => panic!("expected rejection"),
        Err(message) => message,
    }
}

fn generated_parameters<D: Dialect>() {
    let mut context = Context::<D>::new_dialect();
    context.ensure_logic();

    for prefix in ["@x", ".x"] {
        for infer_output in [false, true] {
            let parameter = context.fresh_var(prefix);
            let name = context.fresh_var("identity");
            let int = context.int_sort();
            let mut function = if infer_output {
                context.build_fun_with_internal_params(name.clone(), [(parameter.clone(), int)])
            } else {
                context.build_fun_out_sort_with_internal_params(
                    name.clone(),
                    [(parameter.clone(), int.clone())],
                    int,
                )
            }
            .unwrap();
            let body = function.typed_symbol(parameter.clone()).unwrap();
            let command = function.typed_define_fun(body).unwrap();
            assert_eq!(
                command.to_string(),
                format!("(define-fun {name} (({parameter} Int)) Int {parameter})")
            );
        }
    }

    // Opting in for one builder does not change either ordinary builder.
    let int = context.int_sort();
    assert!(
        context
            .build_fun("strict_inferred", [("@x", int.clone())])
            .is_err()
    );
    assert!(
        context
            .build_fun_out_sort("strict_explicit", [(".x", int.clone())], int)
            .is_err()
    );

    // Text input still cannot declare or bind names in the generated namespace.
    for script in [
        "(declare-const @user Int)",
        "(define-fun parsed ((@x Int)) Int @x)",
        "(define-fun parsed ((|.x| Int)) Int |.x|)",
        "(assert (forall ((@x Int)) true))",
        "(assert (let ((.x true)) .x))",
    ] {
        assert!(
            UntypedAst
                .parse_script_str(script)
                .unwrap()
                .type_check(&mut context)
                .is_err(),
            "{script}"
        );
    }
}

fn other_parameter_checks<D: Dialect>() {
    let mut context = Context::<D>::new_dialect();
    context.ensure_logic();
    let int = context.int_sort();

    for name in ["@bad\\name", ".bad|name", "@bad\0name", "let", "bv42", "is"] {
        assert!(
            context
                .build_fun_out_sort_with_internal_params(
                    "invalid",
                    [(name, int.clone())],
                    int.clone(),
                )
                .is_err(),
            "accepted {name:?}"
        );
    }
    let message =
        error(context.build_fun_with_internal_params(
            "duplicate",
            [("@x", int.clone()), ("@x", int.clone())],
        ));
    assert!(message.to_lowercase().contains("duplicate"), "{message}");

    // Only parameter names have an opt-in; the function's name stays strict.
    for name in ["@function", ".function"] {
        assert!(
            context
                .build_fun_with_internal_params(name, [("@x", int.clone())])
                .is_err()
        );
    }
    let mut function = context
        .build_fun_with_internal_params("identity", [("@x", int.clone())])
        .unwrap();
    let body = function.typed_symbol("@x").unwrap();
    function.typed_define_fun(body).unwrap();
    assert!(
        context
            .build_fun_with_internal_params("identity", [(".x", int)])
            .is_err()
    );
    assert_eq!(context.user_defined_symbols().len(), 1);
}

fn body_checks<D: Dialect>() {
    let mut context = Context::<D>::new_dialect();
    context.ensure_logic();
    let int = context.int_sort();
    let boolean = context.bool_sort();
    let mut function = context
        .build_fun_out_sort_with_internal_params("wrong_result", [("@x", int.clone())], boolean)
        .unwrap();
    let body = function.typed_symbol("@x").unwrap();
    let message = error(function.typed_define_fun(body));
    assert!(
        message.contains("Bool") && message.contains("Int"),
        "{message}"
    );

    let mut function = context
        .build_fun_with_internal_params("labelled", [(".x", int)])
        .unwrap();
    let body = UntypedAst
        .parse_term_str("(! .x :named label)")
        .unwrap()
        .type_check(&mut function)
        .unwrap();
    let message = error(function.typed_define_fun(body));
    assert!(message.contains("only allowed at the top"), "{message}");
    assert!(context.user_defined_symbols().is_empty());
}

#[test]
fn generated_parameters_in_smtlib() {
    generated_parameters::<SmtLib>();
}

#[test]
fn generated_parameters_in_atslib() {
    generated_parameters::<AtsLib>();
}

#[test]
fn smtlib_keeps_other_name_checks() {
    other_parameter_checks::<SmtLib>();
}

#[test]
fn atslib_keeps_other_name_checks() {
    other_parameter_checks::<AtsLib>();
}

#[test]
fn smtlib_keeps_body_checks() {
    body_checks::<SmtLib>();
}

#[test]
fn atslib_keeps_body_checks() {
    body_checks::<AtsLib>();
}

#[test]
fn atslib_keeps_the_parameter_length_limit() {
    let mut context = Context::<AtsLib>::new_dialect();
    context.ensure_logic();
    let int = context.int_sort();
    let name = format!("@{}", "x".repeat(511));
    let message = error(context.build_fun_with_internal_params("too_long", [(name.as_str(), int)]));
    assert!(message.contains("too long"), "{message}");
}

#[cfg(feature = "cvc5-dep-1.4.x")]
#[test]
fn generated_parameters_are_bound_correctly_in_cvc5() {
    use yaspar_ir::ast::StrAllocator;
    use yaspar_ir::cvc5::{ConvertToCvc5, Cvc5Env, Cvc5EnvSolver, Solver, TermManager};

    for (assertion, expect_sat) in [
        ("(assert (= (inc 41) 42))", true),
        ("(assert (not (= (inc 41) 42)))", false),
    ] {
        let mut context = Context::new();
        let mut commands = UntypedAst
            .parse_script_str("(set-logic ALL)(declare-const x-0 Int)(assert (= x-0 0))")
            .unwrap()
            .type_check(&mut context)
            .unwrap();
        let parameter = context.fresh_var("@x");
        let name = context.allocate_symbol("inc");
        let int = context.int_sort();
        let mut function = context
            .build_fun_out_sort_with_internal_params(name, [(parameter.clone(), int.clone())], int)
            .unwrap();
        let value = function.typed_symbol(parameter).unwrap();
        let one = function.integer(1.into()).unwrap();
        let body = function.typed_simp_app("+", [value, one]).unwrap();
        commands.push(function.typed_define_fun(body).unwrap());
        commands.extend(
            UntypedAst
                .parse_script_str(assertion)
                .unwrap()
                .type_check(&mut context)
                .unwrap(),
        );

        let mut manager = TermManager::new();
        let mut solver = Solver::new(&manager);
        let mut environment = Cvc5Env::new(&mut manager, &mut context);
        let mut session = Cvc5EnvSolver::new(&mut environment, &mut solver);
        for command in commands {
            command.to_cvc5(&mut session).unwrap();
        }
        let result = session.solver.check_sat().unwrap();
        if expect_sat {
            assert!(result.is_sat());
        } else {
            assert!(result.is_unsat());
        }
    }
}
