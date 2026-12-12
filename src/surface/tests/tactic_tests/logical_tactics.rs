use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: composite native arithmetic proofs and missing-definedness controls"]
fn solve_composite_machine_equalities_require_defined_operations() {
    let fixture = crate::cli::parse_mdtest(
        std::path::Path::new("solve_proves_a_conservation_equation.md"),
        include_str!("../../../../mdtests/solve_proves_a_conservation_equation.md"),
    )
    .unwrap();
    let source = fixture.click_source.as_deref().unwrap();
    verify_c_sources(source, &[]).expect("the original conservation proofs verify");
    let shrink = source.split("theorem grow_conservation").next().unwrap();
    let equality = "capacity - amount == used + (available - amount)";
    // Without the amount bound, used=1, available=INT_MIN, amount=1
    // keeps capacity-amount defined while available-amount underflows.
    for invalid in [
        shrink.replace(equality, "capacity - amount != used + (available - amount)"),
        shrink.replace("requires amount <= available;", ""),
    ] {
        assert_ne!(invalid, shrink);
        let error = verify_c_sources(&invalid, &[])
            .expect_err("the bridge cannot prove a false or potentially undefined claim");
        assert_eq!(error.kind(), ClickErrorKind::Proof, "{error}");
        assert!(!error.message().contains("budget exhausted"), "{error}");
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_00")]
fn fixed_state_solve_closes_from_false_without_leaking_into_other_contracts() {
    let c_source = "int32 f(int32 x) { return x; }\n";
    let source = r#"
        verifying "f.c";
        int32 f(int32 x) {
            requires false;
            ensures result == 0;
        } by {
            step_until(function.exit);
            close();
        }
    "#;
    verify_c_sources(source, &[("f.c", c_source)])
        .expect("the fixed-state goal follows from its explicit false premise");
    assert!(
        verify_c_sources(
            &source.replace("requires false;", "requires true;"),
            &[("f.c", c_source)],
        )
        .is_err(),
        "a different contract must still prove its actual return value"
    );
    let shadowed = source
        .replace("int32 f(int32 x)", "int32 f(int32 false, int32 x)")
        .replace("requires false;", "requires 0u32 == 1u32;");
    let shadowed_c = "int32 f(int32 false, int32 x) { return x; }\n";
    let verified = verify_c_sources(&shadowed, &[("f.c", shadowed_c)])
        .expect("a C parameter may be named false");
    let expanded = verified[0].expanded_proof_source().unwrap();
    let (prefix, _) = shadowed.split_once(" by {").unwrap();
    verify_c_sources(&format!("{prefix} {expanded}"), &[("f.c", shadowed_c)])
        .expect("the expanded contradiction must keep its literal meaning");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_00")]
fn solve_rewrites_constructor_equality_before_disequality() {
    let click_source = r#"
            spec enum Mark { Clear, Set }

            theorem constructor_disequality(value: Mark) {
                requires value == Mark::Set;
                ensures value != Mark::Clear by {
                    close();
                }
            }
        "#;

    verify_c_sources(click_source, &[])
        .expect("solve should rewrite a constructor equality before proving disequality");
    let without_equality =
        click_source.replace("                requires value == Mark::Set;\n", "");
    assert!(
        verify_c_sources(&without_equality, &[]).is_err(),
        "solve must not prove a constructor disequality without the equality premise"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_00")]
fn solve_orients_pure_function_equality_inside_constructor_goal() {
    let click_source = r#"
            spec enum Shape {
                Empty,
                Node(Shape, Shape),
            }

            function shape_left(tree: Shape) -> Shape {
                match tree {
                    Shape::Empty => Shape::Empty,
                    Shape::Node(left, right) => left,
                }
            }

            theorem pure_function_equation(value: Shape, middle: Shape) {
                requires shape_left(value) == middle;
                ensures Shape::Node(shape_left(value), Shape::Empty) ==
                    Shape::Node(middle, Shape::Empty) by {
                    close();
                }
            }
        "#;

    verify_c_sources(click_source, &[])
        .expect("solve should orient a pure-function equality inside a constructor");
    let without_equality = click_source.replace(
        "                requires shape_left(value) == middle;\n",
        "",
    );
    assert!(
        verify_c_sources(&without_equality, &[]).is_err(),
        "solve must not prove the constructor equality without its function premise"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_00")]
fn explicit_nonnegative_add_definedness_certifies_the_whole_contract() {
    let c_source = r#"
            int32 add_nonnegative(int32 value, int32 amount) {
                return value + amount;
            }
        "#;
    let click_source = r#"verifying "add_nonnegative.c";

            int32 add_nonnegative(int32 value, int32 amount) {
                requires 0 <= amount;
                requires to_integer(value) <= to_integer(2147483647 - amount);
                ensures to_integer(result) == to_integer(value + amount);
            } by {
                have defined(value + amount);
                step();
                close();
            }
        "#;

    verify_c_sources(click_source, &[("add_nonnegative.c", c_source)])
        .expect("the final contract gate should reuse the explicitly certified safe addition");

    let without_definedness =
        click_source.replace("                have defined(value + amount);\n", "");
    assert_ne!(without_definedness, click_source);
    // Definedness is a requirement the implicit closer proves under a bare
    // `step()`; checked cold, as an expansion is, the simple step alone
    // must not rediscover the omitted overflow proof.
    verify_c_sources(&without_definedness, &[("add_nonnegative.c", c_source)])
        .expect("the implicit closer proves the step's definedness requirement");
    let error = crate::surface::proof::without_implicit_solve(|| {
        verify_c_sources(&without_definedness, &[("add_nonnegative.c", c_source)])
    })
    .expect_err("a simple statement step must not rediscover the omitted overflow proof");
    assert!(
        error.message().contains("signed overflow")
            || error.message().contains("missing exact prerequisite"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn apply_using_checks_only_with_its_explicit_premises() {
    let c_source = r#"
            int32 increment(int32 x) {
                return x + 1;
            }
        "#;
    let click_source = r#"
            verifying "increment.c";

            theorem increment_is_defined(x: int32) {
                requires x < 2147483647;
                ensures defined(x + 1) by {
                    close();
                }
            }

            int32 increment(int32 x) {
                requires x < 2147483647;
                ensures to_integer(result) == to_integer(x + 1);
            } by {
                apply(increment_is_defined(x));
                step();
                close();
            }
        "#;

    verify_c_sources(click_source, &[("increment.c", c_source)])
        .expect("explicit theorem premises should check");

    let (lemma, caller) = click_source.split_once("int32 increment").unwrap();
    let missing_premise = format!(
        "{lemma}int32 increment{}",
        caller.replace("requires x < 2147483647;", ""),
    );
    let error = verify_c_sources(&missing_premise, &[("increment.c", c_source)])
        .expect_err("the theorem requirement must be established");
    assert!(
        error.message().contains("has an unproved obligation"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_01")]
fn apply_using_uses_ambient_loadability_only_to_lower_explicit_premises() {
    let c_source = r#"
            int32 first(int32* data) {
                return data[0];
            }
        "#;
    let click_source = r#"
            verifying "first.c";

            theorem preserve_equal(x: int32, y: int32) {
                requires x == y;
                ensures x == y by {
                    close();
                }
            }

            int32 first(int32* data) {
                views data[0..1];
                ensures result == data[0];
            } by {
                have data[0] == data[0] by close();
                step();
                apply(preserve_equal(data[0], data[0]));
                close();
            }
        "#;

    verify_c_sources(click_source, &[("first.c", c_source)]).expect(
        "ambient viewability may lower an explicit premise without becoming a theorem premise",
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_01")]
fn source_expander_makes_theorem_application_premises_explicit() {
    let c_source = r#"
            int32 increment(int32 x) {
                return x + 1;
            }
        "#;
    let click_source = r#"
            verifying "increment.c";

            theorem increment_is_defined(x: int32) {
                requires x < 2147483647;
                ensures defined(x + 1) by {
                    close();
                }
            }

            int32 increment(int32 x) {
                requires x < 2147483647;
                ensures to_integer(result) == to_integer(x + 1);
            } by {
                apply(increment_is_defined(x));
                step();
                close();
            }
        "#;

    let (verified, events) = crate::instrumentation::collect(|| {
        verify_c_sources(click_source, &[("increment.c", c_source)])
    });
    verified.expect("bare theorem application should verify");
    let claim_increment_contract = crate::surface::claim_labels::claim(
        click_source,
        &[("increment.c", c_source)],
        "apply(increment_is_defined(x));",
    );
    let simple_apply_checks = events
        .iter()
        .filter(|event| {
            matches!(
                event,
                crate::instrumentation::VerificationEvent::TacticStarted(tactic)
                    if tactic.claim == claim_increment_contract
                        && tactic.tactic_name == "apply"
                        && tactic.class == "simple"
            )
        })
        .count();
    assert_eq!(
        simple_apply_checks, 1,
        "ordinary verification should record the written application once"
    );

    let expanded = expand_c_claim_source(
        click_source,
        &[("increment.c", c_source)],
        "increment",
        ContractProofClaim::Grouped,
    )
    .expect("bare theorem application should expand");

    assert!(expanded.contains("apply(increment_is_defined(x));"));
    assert!(!expanded.contains("apply(increment_is_defined(x)) using"));
    verify_c_sources(&expanded, &[("increment.c", c_source)])
        .expect("expanded theorem application should check");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_01")]
fn defined_rejects_concrete_undefined_expression() {
    let click_source = r#"
            theorem overflow_is_defined() {
                ensures defined(2147483647 + 1) by {
                    deduce();
                }
            }
        "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a concretely overflowing expression is not defined");
    assert!(
        error
            .message()
            .contains("`deduce` could not prove the current goal from only its listed premises"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_02")]
fn failed_fixed_state_close_does_not_dump_internal_memory() {
    let c_source = r#"
        int32 read(int32* data) {
            return data[0];
        }
    "#;
    let click_source = r#"
        verifying "read.c";

        int32 read(int32* data) {
            views data[0..1];
            ensures result == 1;
        } by {
            step();
            have result == 1 by {
                deduce();
            }
            close();
        }
    "#;

    let error = verify_c_sources(click_source, &[("read.c", c_source)])
        .expect_err("an unknown loaded value need not be one");
    assert!(
        error
            .message()
            .contains("could not prove the current goal from only its listed premises"),
        "{}",
        error.message()
    );
    assert!(
        !error.message().contains("SymbolicMemory {"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_02")]
fn known_computes_leaves_and_uses_exact_propagation() {
    let c_source = r#"
        int32 keep(int32 x, int32 y) {
            x = x;
            return x;
        }
    "#;
    let click_source = r#"
        verifying "keep.c";

        int32 keep(int32 x, int32 y) {
            requires x == 0;
            requires x == 0 implies y == 0;
            ensures result <= result;
        } by {
            step();
            have y == 0 by {
                apply(x == 0 implies y == 0);
            }
            step();
            close();
        }
    "#;

    verify_c_sources(click_source, &[("keep.c", c_source)])
        .expect("explicit extraction and the computational closer should verify");

    let implicit_extract = click_source.replace("apply(x == 0 implies y == 0);", "close();");
    verify_c_sources(&implicit_extract, &[("keep.c", c_source)])
        .expect("known sees the exactly propagated consequence");
    let missing_guard = implicit_extract.replace("requires x == 0;", "");
    let error = verify_c_sources(&missing_guard, &[("keep.c", c_source)])
        .expect_err("propagation must not invent a missing guard");
    assert!(
        error
            .message()
            .contains("`close()` requires the current goal as an available semantic fact"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_02")]
fn parses_local_have_proof_tactic() {
    let source = FILL3_CLICK.replace(
        "== 2;",
        "== 2 by { have n < 2147483647 by close(); step_until(function.exit); close(); }",
    );
    let file = parse(&source).expect("local have tactic should parse");
    let tactics = file.function_blocks()[0].ensures()[0]
        .proof()
        .tactics()
        .expect("expected tactics");

    // `have P by close();` is the one-step script `have P by { close(); }`.
    assert!(matches!(
        &tactics[0],
        ProofTactic::Have(ProofHave {
            proof: SourceProof::Script(script),
            ..
        }) if script.as_slice() == [ProofTactic::Close]
    ));
    assert_eq!(
        &tactics[1..],
        &[
            ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT),
            ProofTactic::Close
        ]
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_02")]
fn contract_lets_do_not_capture_later_quantifier_binders() {
    let false_claims = [
        r#"
            theorem false_c(x: int32) {
                let saved = x;
                ensures forall (x: int32) { saved == x } by {
                    intro() {
                        deduce();
                    }
                }
            }
        "#,
        r#"
            theorem false_integer(x: Integer) {
                let saved: Integer = x;
                ensures forall (x: Integer) { saved == x } by {
                    intro() {
                        deduce();
                    }
                }
            }
        "#,
        r#"
            theorem false_exists(x: Integer) {
                requires x == 0;
                let saved: Integer = x;
                ensures exists (x: Integer) { saved == 1 } by {
                    witness(1);
                    deduce();
                }
            }
        "#,
    ];

    for source in false_claims {
        let error = verify_c_sources(source, &[])
            .expect_err("a lexical alias must retain the outer binding");
        let message = error.message();
        assert!(
            message.contains(
                "`deduce` could not prove the current goal from only its listed premises"
            ) || message.contains("could not close the remaining witness obligations"),
            "{message}"
        );
    }

    let false_range = r#"
        theorem false_range(x: int32) {
            requires x == 0;
            let saved = x;
            ensures (0..2).all(|x| { saved == x });
        }
    "#;
    let error = verify_c_sources(false_range, &[])
        .expect_err("a range binder must not capture the lexical alias");
    assert!(
        error.message().contains("could not establish"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_03")]
fn capture_avoiding_contract_lets_preserve_written_proof_names_and_expansion() {
    let source = r#"
        theorem universal(x: Integer) {
            let saved: Integer = x;
            ensures forall (x: Integer) { saved == saved };
        }

        theorem existential(x: Integer) {
            let saved: Integer = x;
            ensures exists (x: Integer) { saved == x } by {
                witness(x);
                close();
            }
        }

        theorem nested_witness(x: Integer) {
            let saved: Integer = x;
            ensures exists (z: Integer) {
                forall (x: Integer) { z == saved }
            } by {
                witness(x);
                intro() {
                    have x == x by { close(); }
                    close();
                }
            }
        }
    "#;

    verify_c_sources(source, &[]).expect("written binder names should remain usable");
    let expanded = expand_c_claim_source_by_label(
        source,
        &[],
        &crate::surface::claim_labels::claim(
            source,
            &[],
            "ensures forall (x: Integer) { saved == saved };",
        ),
    )
    .expect("the hygienically renamed universal should expand");
    assert!(expanded.contains("intro()"), "{expanded}");
    verify_c_sources(&expanded, &[]).expect("the expanded proof should independently reverify");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_03")]
fn fixed_state_proof_intro_places_forall_binder_in_surface_scope() {
    let c_source = r#"
        int32 forall_scope(int32 value) {
            return value;
        }
    "#;
    let click_source = r#"
        verifying "forall_scope.c";

        int32 forall_scope(int32 value) {
            ensures forall (k: int32) {
                (k == k and value == value) implies k == k
            } by {
                step_until(function.exit);
                have forall (k: int32) {
                    (k == k and value == value) implies k == k
                } by {
                    intro() {
                        intro() {
                            have k == k by close();
                            close();
                        }
                    }
                }
                close();
            }
        }
    "#;

    verify_c_sources(click_source, &[("forall_scope.c", c_source)])
        .expect("the introduced forall binder should be available to later surface tactics");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_03")]
fn parses_proof_if_tactic() {
    let source = FILL3_CLICK.replace(
        "== 2;",
        "== 2 by { if n <= 0 { step_until(function.exit); close(); } else { step_until(function.exit); close(); } }",
    );
    let file = parse(&source).expect("proof if should parse");
    let tactics = file.function_blocks()[0].ensures()[0]
        .proof()
        .tactics()
        .expect("expected tactics");

    assert!(matches!(
        &tactics[0],
        ProofTactic::If(ProofIf {
            then_tactics,
            else_tactics,
            ..
        }) if then_tactics == &[ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT), ProofTactic::Close]
            && else_tactics == &[ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT), ProofTactic::Close]
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_03")]
fn parses_existential_proof_tactics() {
    let source = FILL3_CLICK.replace(
        "== 2;",
        "== 2 by { step_until(function.exit); let k = obtain(exists (k: int32) { k == k }); witness(k + 1); close(); }",
    );
    let file = parse(&source).expect("existential explicit proof script should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    let tactics = ensure.proof().tactics().expect("expected tactics");
    assert!(matches!(
        tactics[0],
        ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT)
    ));
    assert!(matches!(&tactics[1], ProofTactic::LetSatisfy(binding)
        if binding.bindings == [("k".to_string(), Some(ClickType::Program(InterfaceType::Int32)))]));
    assert_eq!(
        tactics[2],
        ProofTactic::Witness(ProofWitness::single(SyntaxTerm::Add(
            Box::new(SyntaxTerm::Binding("k".to_string())),
            Box::new(current_int(1)),
        )))
    );
    assert!(matches!(tactics[3], ProofTactic::Close));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_04")]
fn rejects_named_requirement() {
    let source = r#"
            verifying "id.c";

            int32 id(int32 x) {
                requires has_x: exists (k: int32) { k == x };
                ensures result == x;
            }
        "#;
    let error = parse(source).expect_err("a requirement takes no label");
    assert!(
        error.message.contains("a `requires` clause takes no label"),
        "{error:?}"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_04")]
fn parses_unnamed_ensure_clause() {
    let source = FILL3_CLICK.replace("ensures returns_second: result == 2", "ensures result == 2");
    let file = parse(&source).expect("sidecar should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert_eq!(ensure.name(), None);
    assert_eq!(
        ensure.ensure(),
        &ensure_comparison(
            current_var("result"),
            ComparisonOperator::Equal,
            current_int(2),
        )
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_04")]
fn parses_solve_tactic() {
    let source = FILL3_CLICK.replace("== 2;", "== 2 by close();");
    let file = parse(&source).expect("sidecar should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert!(
        matches!(ensure.proof(), SourceProof::Script(tactics) if matches!(tactics.as_slice(), [ProofTactic::Close]))
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_04")]
fn parses_old_memory_postcondition() {
    let source = FILL3_CLICK.replace("result == 2", "p[0] == old(p[0])");
    let file = parse(&source).expect("sidecar should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert_eq!(
        ensure.ensure(),
        &ensure_comparison(
            current_index("p", 0),
            ComparisonOperator::Equal,
            old_index("p", 0),
        )
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_05")]
fn rejects_legacy_structural_region_syntax() {
    let source = r#"
            verifying "count.c";

            int32 count() {
                loop 0 {
                    invariant i >= 0;
                }

                ensures result == 3;
            }
        "#;
    let error = parse(source).expect_err("legacy loop block syntax should fail");

    assert!(
        error.message().contains("expected `let`, `requires`"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_05")]
fn rejects_legacy_proof_tactic_region_syntax() {
    let source = FILL3_CLICK.replace(
        "== 2;",
        "== 2 by { step_until(function.exit); step_until(loop 0); }",
    );
    let error = parse(&source).expect_err("legacy proof tactic region syntax should fail");

    assert!(
        error.message().contains("expected `(`"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_05")]
fn parses_click_proposition_syntax() {
    let source = r#"
            verifying "logic.c";

            predicate nonnegative(x: int32) {
                x >= 0
            }

            int32 logic(int32 x) {
                requires x >= 0 and x < 10;
                requires nonnegative(x);
                ensures bounded: result >= 0 and result < 10;
                ensures implication: result == x implies result >= 0;
                ensures named_predicate: nonnegative(result);
                ensures quantified: forall (k: int32) {
                    0 <= k implies k >= 0
                };
            }
        "#;
    let file = parse(source).expect("proposition syntax should parse");
    let function = &file.function_blocks()[0];

    assert_eq!(file.predicate_definitions().len(), 1);
    assert_eq!(file.predicate_definitions()[0].name(), "nonnegative");
    assert!(matches!(
        function.requires()[0],
        Requirement::Proposition(SyntaxProposition::And(_, _))
    ));
    assert!(matches!(
        function.requires()[1],
        Requirement::Proposition(SyntaxProposition::PredicateCall { .. })
    ));
    assert!(matches!(
        function.ensures()[0].ensure(),
        Ensure::Proposition(SyntaxProposition::And(_, _))
    ));
    assert!(matches!(
        function.ensures()[1].ensure(),
        Ensure::Proposition(SyntaxProposition::Implies(_, _))
    ));
    assert!(matches!(
        function.ensures()[2].ensure(),
        Ensure::Proposition(SyntaxProposition::PredicateCall { .. })
    ));
    assert!(matches!(
        function.ensures()[3].ensure(),
        Ensure::Proposition(SyntaxProposition::ForAll { .. })
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_05")]
fn parses_rust_style_let_annotations() {
    let source = r#"
            function inc_with_let(x: int32) -> int32 {
                let next: int32 = x + 1;
                next
            }
        "#;
    let file = parse(source).expect("Rust-style let annotation should parse");
    let body = file.click_function_definitions()[0].body().unwrap();

    assert!(matches!(
        body,
        SyntaxTerm::Let {
            name,
            click_type: Some(ClickType::Program(InterfaceType::Int32)),
            ..
        } if name == "next"
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_06")]
fn parses_contract_level_let_bindings() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                let expected: int32 = x;

                ensures result_value: result == expected;
            }
        "#;
    let file = parse(source).expect("contract-level let should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert!(matches!(
        ensure.ensure(),
        Ensure::Proposition(SyntaxProposition::Comparison {
            right: SyntaxTerm::Let {
                name,
                click_type: Some(ClickType::Program(InterfaceType::Int32)),
                ..
            },
            ..
        }) if name == "expected"
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_06")]
fn parses_contract_level_let_where_bindings() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                let k: int32 where k == x;

                ensures result_value: result == k;
            }
        "#;
    let file = parse(source).expect("contract-level let-where should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert!(matches!(
        ensure.ensure(),
        Ensure::Proposition(SyntaxProposition::Exists {
            click_type: ClickType::Program(InterfaceType::Int32),
            name,
            body,
            ..
        }) if name == "k"
            && matches!(body.as_ref(), SyntaxProposition::And(_, _))
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_06")]
fn parses_proposition_let_where_bindings() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                ensures result_value:
                    let k: int32 where k == x;
                    result == k
;
            }
        "#;
    let file = parse(source).expect("proposition let-where should parse");
    let ensure = &file.function_blocks()[0].ensures()[0];

    assert!(matches!(
        ensure.ensure(),
        Ensure::Proposition(SyntaxProposition::Exists {
            click_type: ClickType::Program(InterfaceType::Int32),
            name,
            ..
        }) if name == "k"
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_06")]
fn rejects_contract_let_parameter_name_conflict() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                let x = 0;

                ensures result_value: result == x;
            }
        "#;
    let error = parse(source).expect_err("contract let should not reuse parameter name");

    assert!(
        error
            .message()
            .contains("contract `let` `x` conflicts with a C parameter")
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_07")]
fn rejects_unknown_predicate_call() {
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                ensures unknown(x);
            }
        "#;

    let error = parse(source).expect_err("unknown predicate should fail");

    assert!(
        error.message().contains("unknown predicate `unknown`"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_07")]
fn rejects_same_allocation_with_non_pointer_arguments() {
    let c_source = r#"
            int32 identity(int32 x) {
                return x;
            }
        "#;
    let source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                requires same_allocation(x, x);
                ensures result == x;
            }
        "#;

    let error = verify_c_sources(source, &[("identity.c", c_source)])
        .expect_err("same_allocation should require object pointers");

    assert!(
        error
            .message()
            .contains("same_allocation expects pointer arguments"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_07")]
fn rejects_redefinition_of_same_allocation() {
    let source = r#"
            predicate same_allocation(x: int32) {
                x == x
            }
        "#;

    let error = parse(source).expect_err("same_allocation should remain a built-in proposition");

    assert!(
        error
            .message()
            .contains("built-in proposition and cannot be redefined"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_07")]
fn rejects_predicate_call_with_wrong_arity() {
    let source = r#"
            verifying "identity.c";

            predicate nonnegative(x: int32) {
                x >= 0
            }

            int32 identity(int32 x) {
                ensures nonnegative(x, x);
            }
        "#;

    let error = parse(source).expect_err("wrong predicate arity should fail");

    assert!(
        error
            .message()
            .contains("predicate `nonnegative` expects 1 argument(s), got 2"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
// An assumed `requires` carries its own definedness: `sorted_pair(p)` cannot be
// true in a state where `p[0]`/`p[1]` do not denote, so assuming the
// requirement also assumes their loadability. The dual direction stays a proof
// obligation — see the two tests below.
fn verifies_opaque_predicate_from_requirement() {
    let c_source = r#"
            int32 identity_pointer_fact(int32* p) {
                return 0;
            }
        "#;
    let click_source = r#"
            verifying "identity_pointer_fact.c";

            predicate sorted_pair(p: int32*) {
                p[0] <= p[1]
            }

            int32 identity_pointer_fact(int32* p) {
                requires sorted_pair(p);
                ensures still_sorted: sorted_pair(p);
            }
        "#;

    let verified = verify_c_sources(click_source, &[("identity_pointer_fact.c", c_source)])
        .expect("exact opaque predicate fact should verify");

    assert_eq!(verified.len(), 1);
}

/// The definedness of an *assumed* requirement rides along with it, but the
/// dual direction must not: proving a heap-dependent `ensures` still owes the
/// loadability its loads need, or a proof could help itself to the readability
/// of the very memory it is making a claim about.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_08")]
fn heap_dependent_ensures_still_owes_its_loads() {
    let c_source = r#"
            int32 claim_sorted(int32* p) {
                return 0;
            }
        "#;
    let click_source = r#"
            verifying "claim_sorted.c";

            predicate sorted_pair(p: int32*) {
                p[0] <= p[1]
            }

            int32 claim_sorted(int32* p) {
                ensures sorted_pair(p);
            }
        "#;

    let error = verify_c_sources(click_source, &[("claim_sorted.c", c_source)])
        .expect_err("an ensures with no requires must not assume its own definedness");
    assert!(
        error.message().contains("unproved")
            || error
                .message()
                .contains(&crate::surface::claim_labels::claim(
                    click_source,
                    &[("claim_sorted.c", c_source)],
                    "ensures sorted_pair"
                )),
        "{}",
        error.message()
    );
}

/// A caller must establish the callee's heap-dependent precondition, including
/// the loadability its evaluation needs. This is the obligation side of the
/// definedness rule; if it ever starts passing, the `close()` side has become
/// a way to manufacture readability out of nothing.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_08")]
fn call_site_owes_the_definedness_of_a_heap_dependent_precondition() {
    let callee_source = r#"
            int32 needs_sorted(int32* p) {
                return 0;
            }
        "#;
    let caller_source = r#"
            int32 calls_it(int32* q) {
                int32 r;
                r = needs_sorted(q);
                return r;
            }
        "#;
    let click_source = r#"
            verifying "needs_sorted.c";
            verifying "calls_it.c";

            predicate sorted_pair(p: int32*) {
                p[0] <= p[1]
            }

            int32 needs_sorted(int32* p) {
                requires sorted_pair(p);
                ensures result == 0;
            }

            int32 calls_it(int32* q) {
                ensures result == 0;
            }
        "#;

    verify_c_sources(
        click_source,
        &[
            ("needs_sorted.c", callee_source),
            ("calls_it.c", caller_source),
        ],
    )
    .expect_err("the call site must establish the precondition it relies on");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_08")]
fn unfolds_predicate_requirement_to_prove_consequence() {
    let c_source = r#"
            int32 keep_pair(int32* p) {
                return 0;
            }
        "#;
    let click_source = r#"
            verifying "keep_pair.c";

            predicate sorted_pair(p: int32*) {
                p[0] <= p[1]
            }

            int32 keep_pair(int32* p) {
                requires viewable(p[0..2]);
                requires sorted_pair(p);
                ensures consequence: p[0] <= p[1] by {
                    step_until(function.exit);
                    reveal(sorted_pair(p));
                    close();
                }
            }
        "#;

    let verified = verify_c_sources(click_source, &[("keep_pair.c", c_source)])
        .expect("unfolded predicate requirement should prove its body");

    assert_eq!(verified.len(), 1);
    assert_eq!(
        verified[0].proof_tactics(),
        Some(
            [
                ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT),
                ProofTactic::Reveal(SyntaxProposition::PredicateCall {
                    name: "sorted_pair".into(),
                    arguments: vec![SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        "p".into()
                    ))]
                }),
                ProofTactic::Close,
            ]
            .as_slice()
        )
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_08")]
fn unfolds_predicate_goal_to_prove_compare_swap_sorted() {
    let c_source = r#"
            int32 compare_swap2(int32* p) {
                int32 tmp;
                if (p[1] < p[0]) {
                    tmp = p[0];
                    p[0] = p[1];
                    p[1] = tmp;
                } else {
                    tmp = 0;
                }
                return 0;
            }
        "#;
    let click_source = r#"
            verifying "compare_swap2.c";

            predicate sorted_pair(p: int32*) {
                p[0] <= p[1]
            }

            int32 compare_swap2(int32* p) {
                consumes p[0..2];
                ensures sorted: sorted_pair(p) by {
                    reveal(sorted_pair(p));
                }
            }
        "#;

    let (verified, flat_units) = proof::count_flat_proof_units(|| {
        verify_c_sources(click_source, &[("compare_swap2.c", c_source)])
    });
    let verified = verified.expect("unfolded predicate goal should prove compare-swap sortedness");

    assert_eq!(verified.len(), 2);
    assert_eq!(flat_units, 1, "the ensure proof should retain one Proof");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn unfolds_general_sorted_predicate() {
    let c_source = r#"
            int32 keep_sorted(int32* p, int32 n) {
                return 0;
            }
        "#;
    let click_source = r#"
            verifying "keep_sorted.c";

            predicate sorted(p: int32*, n: int32) {
                forall (i: int32) {
                    forall (j: int32) {
                        0 <= i and 0 <= j and i < j and j < n implies p[i] <= p[j]
                    }
                }
            }

            int32 keep_sorted(int32* p, int32 n) {
                requires n >= 0;
                requires viewable(p[0..n]);
                requires sorted(p, n);
                ensures still_sorted: sorted(p, n) by {
                    step_until(function.exit);
                    reveal(sorted(p, n));
                    close();
                }
            }
        "#;

    let (verified, flat_units) = proof::count_flat_proof_units(|| {
        verify_c_sources(click_source, &[("keep_sorted.c", c_source)])
    });
    let verified = verified.expect("general sorted predicate should unfold deterministically");

    assert_eq!(verified.len(), 1);
    assert_eq!(
        flat_units, 1,
        "the grouped predicate proof should retain one Proof"
    );

    let expanded = expand_c_claim_source(
        click_source,
        &[("keep_sorted.c", c_source)],
        "keep_sorted",
        ContractProofClaim::Ensure(0),
    )
    .expect("the retained predicate proof should expand");
    assert!(expanded.contains("reveal(sorted("), "{expanded}");
    verify_c_sources(&expanded, &[("keep_sorted.c", c_source)])
        .expect("the expanded predicate proof should independently reverify");

    let corrupted = expanded.replacen("reveal(sorted(", "reveal(missing(", 1);
    assert_ne!(
        corrupted, expanded,
        "the expansion should expose its checked reveal"
    );
    verify_c_sources(&corrupted, &[("keep_sorted.c", c_source)])
        .expect_err("a corrupted predicate reveal must be rejected");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_09")]
fn verifies_click_proposition_logic() {
    let c_source = r#"
            int32 identity(int32 x) {
                return x;
            }
        "#;
    let click_source = r#"
            verifying "identity.c";

            int32 identity(int32 x) {
                ensures prop_logic: result == x and not (result != x);
                ensures prop_implies: result == x implies result == x;
            }
        "#;

    let verified = verify_c_sources(click_source, &[("identity.c", c_source)])
        .expect("proposition logic should verify");

    assert_eq!(verified.len(), 2);
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_09")]
fn single_solve_call_and_block_have_the_same_frontier_semantics() {
    let c_source = "int32 identity(int32 x) { return x; }";
    let solve_errors = ["by close();", "by { close(); }"].map(|proof| {
        let source = format!(
            "verifying \"identity.c\"; int32 identity(int32 x) {{ ensures result == x {proof} }}"
        );
        verify_c_sources(&source, &[("identity.c", c_source)])
            .expect_err("solve at function entry should not execute")
            .message()
            .to_string()
    });
    assert_eq!(solve_errors[0], solve_errors[1]);
    assert!(
        solve_errors[0].contains("closes the outcome claims at function exit and does not execute")
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_09")]
fn every_claim_proof_form_retains_expandable_evidence() {
    let c_source = r#"
            int32 clamp(int32 p[1], int32 x) {
                if (x < 0) {
                    p[0] = 0;
                } else {
                    p[0] = x;
                }
                return p[0];
            }
        "#;
    let click_source = r#"
            verifying "clamp.c";

            int32 clamp(int32 p[1], int32 x) {
                consumes p[0..1];
                ensures result >= 0;
            }
        "#;

    let verified = verify_c_sources(click_source, &[("clamp.c", c_source)])
        .expect("every claim proof form should verify");
    for theorem in &verified {
        theorem
            .expanded_proof_certificate()
            .unwrap_or_else(|error| {
                panic!(
                    "a verified claim must retain surface-expressible evidence: {}",
                    error.message()
                )
            });
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_10")]
fn mid_execution_witness_solve_have_expands_to_a_simple_certificate() {
    let c_source = "int32 current_have(int32 x) { return x; }";
    let click_source = r#"
            verifying "current_have.c";

            int32 current_have(int32 x) {
                ensures exists (j: int32) { j == result };
            } by {
                have exists (j: int32) { j == x } by {
                    witness(x);
                    close();
                }
                step_until(function.exit);
                close();
            }
        "#;

    let verified = verify_c_sources(click_source, &[("current_have.c", c_source)]);
    let verified = verified.expect("a witness/solve have should verify");
    let expanded = verified[0].expanded_proof_tactics().unwrap_or_else(|| {
        panic!(
            "a mid-execution witness/solve have should expand: {:?}",
            verified[0].expansion_blocker()
        )
    });
    let have = expanded
        .iter()
        .find_map(|tactic| match tactic {
            ProofTactic::Have(have) => Some(have),
            _ => None,
        })
        .expect("the expansion should retain the have");
    let SourceProof::Script(body) = &have.proof else {
        panic!("the expanded have should carry an explicit script: {have:?}");
    };
    assert!(
        !body
            .iter()
            .any(|tactic| matches!(tactic, ProofTactic::Close)),
        "the expanded have body should replace its smart solve: {body:?}"
    );
    assert!(
        matches!(
            body.as_slice(),
            [ProofTactic::Witness(_), ProofTactic::CloseByFact]
        ),
        "the expansion should be the exact checked witness/known path: {body:?}"
    );
    ProofCertificate::from_proof_tactics(&expanded)
        .expect("the witness/solve have expansion should be a surface certificate");

    let have_offset = click_source
        .find("have exists (j: int32)")
        .expect("source should contain the selected have");
    let line = click_source[..have_offset]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count()
        + 1;
    let column = have_offset
        - click_source[..have_offset]
            .rfind('\n')
            .map(|offset| offset + 1)
            .unwrap_or(0)
        + 1;
    let rewritten =
        expand_c_tactic_source_at(click_source, &[("current_have.c", c_source)], line, column)
            .expect("the checked witness/solve path should expand at its source site");
    verify_c_sources(&rewritten, &[("current_have.c", c_source)])
        .expect("the serialized witness/known path should independently verify");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_10")]
fn mid_execution_choose_witness_solve_retains_the_checked_proof_path() {
    let c_source = "int32 choose_witness(int32 x) { return x; }";
    let click_source = r#"
            verifying "choose_witness.c";

            int32 choose_witness(int32 x) {
                requires exists (k: int32) { k == x };
                ensures result == x;
            } by {
                have exists (j: int32) { j == x } by {
                    let k = obtain(exists (k: int32) { k == x });
                    witness(k);
                    close();
                }
                step_until(function.exit);
                close();
            }
        "#;

    let (verified, flat_units) = proof::count_flat_proof_units(|| {
        verify_c_sources(click_source, &[("choose_witness.c", c_source)])
    });
    let verified = verified.expect("a choose/witness/solve have should verify through Proof");
    assert_eq!(flat_units, 1, "the grouped proof should retain one Proof");
    let expanded = verified[0]
        .expanded_proof_tactics()
        .expect("the checked claim should expose its retained certificate");
    let have = expanded
        .iter()
        .find_map(|tactic| match tactic {
            ProofTactic::Have(have) => Some(have),
            _ => None,
        })
        .expect("the expansion should retain the have");
    let SourceProof::Script(body) = &have.proof else {
        panic!("the expanded have should be explicit: {have:?}");
    };
    assert!(
        matches!(
            body.as_slice(),
            [
                ProofTactic::LetSatisfy(_),
                ProofTactic::Witness(_),
                ProofTactic::CloseByFact
            ]
        ),
        "the expansion should be the exact retained choose/witness/known path: {body:?}"
    );

    let have_offset = click_source
        .find("have exists (j: int32)")
        .expect("source should contain the selected have");
    let line = click_source[..have_offset]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count()
        + 1;
    let column = have_offset
        - click_source[..have_offset]
            .rfind('\n')
            .map(|offset| offset + 1)
            .unwrap_or(0)
        + 1;
    let rewritten = expand_c_tactic_source_at(
        click_source,
        &[("choose_witness.c", c_source)],
        line,
        column,
    )
    .expect("the retained choose proof should serialize at its source site");
    verify_c_sources(&rewritten, &[("choose_witness.c", c_source)])
        .expect("the serialized choose proof should independently verify");

    let corrupted = rewritten.replacen("witness(k)", "witness(0)", 1);
    assert_ne!(
        corrupted, rewritten,
        "the expansion should expose the checked witness"
    );
    verify_c_sources(&corrupted, &[("choose_witness.c", c_source)])
        .expect_err("tampering with the extracted witness must invalidate the proof");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_10")]
fn explicit_mid_execution_witness_certificate_checks_and_expands() {
    let c_source = "int32 explicit_witness(int32 x) { return x; }";
    let click_source = r#"
            verifying "explicit_witness.c";

            int32 explicit_witness(int32 x) {
                ensures result == x;
            } by {
                have exists (j: int32) { j == x } by {
                    witness(x);
                    close();
                }
                step_until(function.exit);
                close();
            }
        "#;

    let verified = verify_c_sources(click_source, &[("explicit_witness.c", c_source)])
        .expect("an explicit witness certificate should verify through the fixed-state Proof");
    let expanded = verified[0]
        .expanded_proof_tactics()
        .expect("the retained witness certificate should expand structurally");
    assert!(expanded.iter().any(|tactic| {
        matches!(
            tactic,
            ProofTactic::Have(ProofHave {
                proof: SourceProof::Script(body),
                ..
            }) if matches!(
                body.as_slice(),
                [ProofTactic::Witness(_), ProofTactic::CloseByFact]
            )
        )
    }));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_10")]
fn fixed_state_witness_retains_a_structural_surface_goal_for_solve() {
    let c_source = "int32 witness_pair(int32 x, int32 y) { return x; }";
    let click_source = r#"
            verifying "witness_pair.c";

            int32 witness_pair(int32 x, int32 y) {
                requires x == 0;
                requires y == 0;
                ensures result == x;
            } by {
                have exists (j: int32) { j == 0 and y == 0 } by {
                    witness(x);
                    close();
                }
                step_until(function.exit);
                close();
            }
        "#;

    let verified = verify_c_sources(click_source, &[("witness_pair.c", c_source)]);
    verified.expect("witness followed by structural solve should stay on Proof");

    let have_offset = click_source
        .find("have exists (j: int32)")
        .expect("source should contain the existential have");
    let position = expansion::position_at_offset(click_source, have_offset);
    let expanded = expand_c_tactic_source_at(
        click_source,
        &[("witness_pair.c", c_source)],
        position.line,
        position.column,
    )
    .expect("the retained witness proof should expand");
    let expanded_have = &expanded[expanded
        .find("have exists (j: int32)")
        .expect("expansion should retain the selected have")
        ..expanded
            .find("step_until(function.exit);")
            .expect("expansion should retain the proof suffix")];
    assert!(expanded_have.contains("witness(x)"), "{expanded_have}");
    assert!(expanded_have.contains("close();"), "{expanded_have}");
    assert!(!expanded_have.contains("solve();"), "{expanded_have}");
    verify_c_sources(&expanded, &[("witness_pair.c", c_source)])
        .expect("the expanded witness and structural proof should verify independently");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_11")]
fn mid_execution_proof_if_have_expands_to_a_simple_certificate() {
    let c_source = r#"
            int32 sign_partition(int32 x) {
                int32 y;
                y = x;
                return y;
            }
        "#;
    let click_source = r#"
            verifying "sign_partition.c";

            int32 sign_partition(int32 x) {
                ensures result <= 0 or result > 0 by {
                    step();
                    step();
                    have y <= 0 or y > 0 by {
                        if y <= 0 {
                            close();
                        } else {
                            close();
                        }
                    }
                    step();
                    close();
                }
            }
        "#;

    let verified = verify_c_sources(click_source, &[("sign_partition.c", c_source)])
        .expect("a proof-if have should verify");
    let expanded = verified[0].expanded_proof_tactics().unwrap_or_else(|| {
        panic!(
            "a mid-execution proof-if have should expand: {:?}",
            verified[0].expansion_blocker()
        )
    });
    let have = expanded
        .iter()
        .find_map(|tactic| match tactic {
            ProofTactic::Have(have) => Some(have),
            _ => None,
        })
        .expect("the expansion should retain the have");
    assert!(
        !format!("{have:?}").contains("Solve"),
        "the expanded have cases should close with simple tactics: {have:?}"
    );
    ProofCertificate::from_proof_tactics(&expanded)
        .expect("the proof-if have expansion should be a surface certificate");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_11")]
fn outcome_instantiate_uses_the_checked_proof_path() {
    let c_source = r#"
        int32 pick(int32 value) {
            return value;
        }
    "#;
    let click_source = r#"
        verifying "pick.c";

        int32 pick(int32 value) {
            requires forall (k: int32) {
                0 <= k and k < 3 implies k <= value
            };
            ensures two_le: 2 <= value;
        } by {
            step_until(function.exit);
            have 2 <= value by {
                have 0 <= 2 and 2 < 3;
                instantiate(forall (k: int32) {
                    0 <= k and k < 3 implies k <= value
                }, 2);
                close();
            }
            close();
        }
    "#;

    let verified = verify_c_sources(click_source, &[("pick.c", c_source)]);
    verified.expect("outcome instantiation should prove the bound directly through Proof");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_11")]
fn instantiate_does_not_discharge_guards_from_ambient_facts() {
    let c_source = r#"
        int32 pick(int32 value, int32 n) {
            return value;
        }
    "#;
    let click_source = r#"
        verifying "pick.c";

        int32 pick(int32 value, int32 n) {
            requires n >= 3;
            requires forall (k: int32) {
                0 <= k and k < n implies k <= value
            };
            ensures two_le: 2 <= value;
        } by {
            step();
            have 2 <= value by {
                have 0 <= 2 and 2 < n;
                instantiate(forall (k: int32) {
                    0 <= k and k < n implies k <= value
                }, 2);
                close();
            }
            close();
        }
    "#;

    verify_c_sources(click_source, &[("pick.c", c_source)])
        .expect("an ordinary have can prove the exact symbolic guard");
    let without_guard = click_source.replace("                have 0 <= 2 and 2 < n;\n", "");
    let error = crate::surface::without_proof_search(|| {
        verify_c_sources(&without_guard, &[("pick.c", c_source)]).map_err(|error| error.report())
    })
    .expect_err("instantiation must preserve the unproved symbolic guard");
    assert!(
        error.contains("`close()` requires"),
        "unexpected error: {}",
        error
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_11")]
fn constant_bound_weakenings_lower_to_named_theorem_chains() {
    let c_source = r#"
        int32 keep(int32 n) {
            return n;
        }
    "#;
    let click_source = r#"
        verifying "keep.c";

        int32 keep(int32 n) {
            requires n <= 10;
            ensures under_twenty: n < 20;
            ensures next_under_fifteen: n + 1 <= 15;
        }
    "#;

    verify_c_sources(click_source, &[("keep.c", c_source)])
        .expect("constant bound weakenings should lower to named theorem chains");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_12")]
fn cases_eliminates_a_disjunctive_premise() {
    let c_source = r#"
        int32 keep_small(int32 x) {
            return x;
        }
    "#;
    let click_source = r#"
        verifying "keep_small.c";

        int32 keep_small(int32 x) {
            requires x == 1 or x == 2;
            ensures identity: result == x;
        } by {
            step_until(function.exit);
            have x <= 2 by {
                cases {
                    x == 1 => {
                        rewrite(x, 1);
                        close();
                    }
                    x == 2 => {
                        rewrite(x, 2);
                        close();
                    }
                }
            }
            close();
        }
    "#;

    verify_c_sources(click_source, &[("keep_small.c", c_source)])
        .expect("explicit cases over the disjunctive requirement should check");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_12")]
fn cases_refuses_alternatives_that_do_not_cover_the_premise() {
    let c_source = r#"
        int32 keep_small(int32 x) {
            return x;
        }
    "#;
    let click_source = r#"
        verifying "keep_small.c";

        int32 keep_small(int32 x) {
            requires x == 1 or x == 2;
            ensures identity: result == x;
        } by {
            step_until(function.exit);
            have x <= 3 by {
                cases {
                    x == 1 => {
                        rewrite(x, 1);
                        close();
                    }
                    x == 3 => {
                        rewrite(x, 3);
                        close();
                    }
                }
            }
            close();
        }
    "#;

    let error = verify_c_sources(click_source, &[("keep_small.c", c_source)])
        .expect_err("cases must not omit the possible value x == 2");
    assert!(
        error
            .message()
            .contains("`cases` could not prove that its alternatives are exhaustive"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_12")]
fn cases_checks_each_branch_under_exactly_its_own_disjunct() {
    let c_source = r#"
        int32 keep_small(int32 x) {
            return x;
        }
    "#;
    // The branches are swapped: the left branch may only assume `x == 1`,
    // so its `rewrite(x, 2)` must fail instead of borrowing the other case.
    let click_source = r#"
        verifying "keep_small.c";

        int32 keep_small(int32 x) {
            requires x == 1 or x == 2;
            ensures identity: result == x;
        } by {
            step_until(function.exit);
            have x <= 2 by {
                cases {
                    x == 1 => {
                        rewrite(x, 2);
                        close();
                    }
                    x == 2 => {
                        rewrite(x, 1);
                        close();
                    }
                }
            }
            close();
        }
    "#;

    let error = verify_c_sources(click_source, &[("keep_small.c", c_source)])
        .expect_err("a branch must not use the other case's disjunct");
    assert!(
        error
            .message()
            .contains("`rewrite` requires its equality to be an exact available fact"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_12")]
fn pure_cases_certificate_uses_checked_proof_branches() {
    let click_source = r#"
        theorem retain_sign_case(x: int32) {
            requires x <= 0 or x > 0;

            ensures x <= 0 or x > 0 by {
                cases {
                    x <= 0 => {
                        close();
                    }
                    x > 0 => {
                        close();
                    }
                }
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("both exact case branches should join through the checked Proof API");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_13")]
fn pure_if_certificate_uses_checked_proof_branches() {
    let click_source = r#"
        theorem equality_excluded_middle(x: int32) {
            ensures x == 0 or not (x == 0) by {
                if x == 0 {
                    close();
                } else {
                    close();
                }
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("a proof condition and its exact negation should join through the Proof API");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_13")]
fn pure_have_certificate_uses_checked_proof_scope() {
    let click_source = r#"
        theorem retain_zero(x: int32) {
            requires x == 0;

            ensures x == 0 by {
                have x == 0 by {
                    close();
                }
                close();
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("a checked nested body should publish its exact fact to the enclosing Proof");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_13")]
fn pure_unfold_then_solve_retains_the_checked_proof_path() {
    let click_source = r#"
        predicate reflexive(x: int32) {
            x == x
        }

        theorem unfold_reflexive(x: int32) {
            ensures reflexive(x) by {
                reveal(reflexive(x));
                close();
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("pure unfold-then-solve should search on the unfolded Proof successor");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_13")]
fn smart_pure_have_theorem_search_retains_the_checked_scope_body_directly() {
    let click_source = r#"
        theorem restate_zero(x: int32) {
            requires x == 0;
            ensures x == 0 by {
                close();
            }
        }

        theorem retain_zero_smart(x: int32) {
            requires x == 0;

            ensures x == 0 by {
                have x == 0 by {
                    apply(restate_zero(x));
                    close();
                }
                close();
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("smart have should apply theorem steps to its nested Proof");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn smart_pure_theorem_application_discharges_exact_goal() {
    let click_source = r#"
        theorem positive_predecessor_decreases(value: int32) {
            requires 0 < value;
            requires defined(value - 1);

            ensures to_integer(value - 1) < to_integer(value);
        }

        theorem predecessor_decreases(value: int32) {
            requires 0 < value;
            requires defined(value - 1);

            ensures to_integer(value - 1) < to_integer(value) by {
                apply(positive_predecessor_decreases(value));
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("an applied pure theorem should discharge an exact matching goal");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_14")]
fn smart_fixed_state_nested_have_theorem_search_retains_checked_scopes() {
    let c_source = r#"
        int32 keep(int32 x) {
            return x;
        }
    "#;
    let click_source = r#"
        theorem restate_zero(x: int32) {
            requires x == 0;
            ensures x == 0 by {
                close();
            }
        }

        verifying "keep.c";

        int32 keep(int32 x) {
            requires x == 0;
            ensures result == 0;
        } by {
            have x == 0 by {
                have x == 0 by {
                    apply(restate_zero(x));
                    close();
                }
                close();
            }
            step_until(function.exit);
            close();
        }
    "#;

    let (verified, flat_units) =
        proof::count_flat_proof_units(|| verify_c_sources(click_source, &[("keep.c", c_source)]));
    let verified =
        verified.expect("nested fixed-state have search should verify through Proof scopes");
    assert_eq!(flat_units, 1, "the grouped proof should retain one Proof");
    let expanded = verified[0]
        .expanded_proof_tactics()
        .expect("nested checked scopes should expose a certificate");
    let expanded_debug = format!("{expanded:#?}");
    assert!(
        expanded_debug.matches("Have").count() >= 2,
        "{expanded_debug}"
    );
    assert!(expanded_debug.contains("ApplyTheorem("), "{expanded_debug}");

    let expanded_source = expand_c_claim_source(
        click_source,
        &[("keep.c", c_source)],
        "keep",
        ContractProofClaim::Grouped,
    )
    .expect("nested checked scopes should serialize");
    assert!(
        expanded_source.contains("apply(restate_zero(x));"),
        "{expanded_source}"
    );
    verify_c_sources(&expanded_source, &[("keep.c", c_source)])
        .expect("the serialized nested fixed-state scopes should independently reverify");

    let corrupted = expanded_source.replacen("have x == 0 by {", "have x != 0 by {", 1);
    assert_ne!(
        corrupted, expanded_source,
        "the expansion should expose the checked leading fixed-state scope"
    );
    verify_c_sources(&corrupted, &[("keep.c", c_source)])
        .expect_err("tampering with the extracted fixed-state goal must invalidate the proof");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_14")]
fn leading_logical_have_decomposition_stays_on_one_proof() {
    let c_source = "int32 logical_haves(int32 x, int32 y) { return x; }";
    let click_source = r#"
        verifying "logical_haves.c";

        int32 logical_haves(int32 x, int32 y) {
            requires x == 0 and y == 0;
            requires x <= 0 or x > 0;
            ensures result == x;
        } by {
            have x == 0 by {
                close();
            }
            have y == 0 by {
                close();
            }
            have x == 0 and y == 0 by {
                close();
            }
            have x == 0 implies x == 0 by {
                intro() {
                    close();
                }
            }
            have x <= 0 or x > 0 by {
                cases {
                    x <= 0 => {
                        close();
                    }
                    x > 0 => {
                        close();
                    }
                }
            }
            have x == 0 or not (x == 0) by {
                if x == 0 {
                    close();
                } else {
                    close();
                }
            }
            step_until(function.exit);
            close();
        }
    "#;

    let (verified, flat_units) = proof::count_flat_proof_units(|| {
        verify_c_sources(click_source, &[("logical_haves.c", c_source)])
    });
    let verified = verified.expect("leading logical have scopes should verify through Proof");
    assert_eq!(flat_units, 1, "the grouped proof should retain one Proof");

    let expanded = verified[0]
        .expanded_proof_tactics()
        .expect("the checked logical scopes should expose retained evidence");
    let expanded_debug = format!("{expanded:#?}");
    for operation in ["Have", "CloseByFact", "Intro", "Cases", "If"] {
        assert!(
            expanded_debug.contains(operation),
            "the expansion should retain {operation}: {expanded_debug}"
        );
    }

    let rewritten = expand_c_claim_source(
        click_source,
        &[("logical_haves.c", c_source)],
        "logical_haves",
        ContractProofClaim::Grouped,
    )
    .expect("the checked logical scopes should serialize");
    verify_c_sources(&rewritten, &[("logical_haves.c", c_source)])
        .expect("the serialized logical scopes should independently reverify");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_14")]
fn leading_universal_have_scopes_stay_on_one_proof() {
    let c_source = "int32 universal_haves(int32 x) { return x; }";
    let click_source = r#"
        verifying "universal_haves.c";

        int32 universal_haves(int32 x) {
            requires x <= 5;
            requires forall (k: int32) {
                0 <= k and k < 2 implies k <= x
            };
            ensures result == x;
        } by {
            have forall (j: int32) { j == j } by {
                intro() {
                    close();
                }
            }
            have 1 <= x by {
                have 0 <= 1 and 1 < 2;
                instantiate(forall (k: int32) {
                    0 <= k and k < 2 implies k <= x
                }, 1);
                close();
            }
            have forall (k: int32) {
                0 <= k and k < 2 implies x <= 5
            } by {
                have 0 <= 0 and 0 < 2 implies x <= 5 by {
                    intro() {
                        close();
                    }
                }
                have 0 <= 1 and 1 < 2 implies x <= 5 by {
                    intro() {
                        close();
                    }
                }
                enumerate();
            }
            have (0..2).all(|k| { x <= 5 }) by {
                have 0 <= 0 and 0 < 2 implies x <= 5 by {
                    intro() {
                        close();
                    }
                }
                have 0 <= 1 and 1 < 2 implies x <= 5 by {
                    intro() {
                        close();
                    }
                }
                enumerate();
            }
            step_until(function.exit);
            close();
        }
    "#;

    let (verified, flat_units) = proof::count_flat_proof_units(|| {
        verify_c_sources(click_source, &[("universal_haves.c", c_source)])
    });
    let verified = verified.expect("leading universal have scopes should verify through Proof");
    assert_eq!(flat_units, 1, "the grouped proof should retain one Proof");

    let expanded = verified[0]
        .expanded_proof_tactics()
        .expect("the checked universal scopes should expose retained evidence");
    let expanded_debug = format!("{expanded:#?}");
    for operation in ["Intro", "Instantiate", "Enumerate"] {
        assert!(
            expanded_debug.contains(operation),
            "the expansion should retain {operation}: {expanded_debug}"
        );
    }

    let rewritten = expand_c_claim_source(
        click_source,
        &[("universal_haves.c", c_source)],
        "universal_haves",
        ContractProofClaim::Grouped,
    )
    .expect("the checked universal scopes should serialize");
    verify_c_sources(&rewritten, &[("universal_haves.c", c_source)])
        .expect("the serialized universal scopes should independently reverify");

    let corrupted = rewritten.replacen("}, 1);", "}, 0);", 1);
    assert_ne!(
        corrupted, rewritten,
        "the expansion should expose the checked instantiation argument"
    );
    let corrupted_result = without_proof_search_for_claim(
        &crate::surface::claim_labels::claim(
            &corrupted,
            &[("universal_haves.c", c_source)],
            "have forall (j: int32) { j == j } by {",
        ),
        || {
            verify_c_sources(&corrupted, &[("universal_haves.c", c_source)])
                .map_err(|error| error.report())
        },
    );
    let error = corrupted_result
        .expect_err("tampering with a universal instantiation must invalidate the proof");
    // The instantiation at the wrong argument adds a different fact, so it
    // no longer closes the `have` goal.
    assert!(
        error.contains("`close()` requires"),
        "the checked Proof operation should reject the tamper directly: {error:?}"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_15")]
fn grouped_top_level_existential_operations_verify_without_fallback() {
    let c_source = "int32 identity(int32 x) { return x; }";
    let cases = [
        (
            "witness",
            r#"
                verifying "identity.c";

                int32 identity(int32 x) {
                    ensures exists (k: int32) { k == result };
                } by {
                    step_until(function.exit);
                    witness(result);
                    close();
                }
            "#,
        ),
        (
            "choose",
            r#"
                verifying "identity.c";

                int32 identity(int32 x) {
                    requires exists (k: int32) { k == x };
                    ensures result == x;
                } by {
                    let k = obtain(exists (k: int32) { k == x });
                    step_until(function.exit);
                    close();
                }
            "#,
        ),
    ];

    for (operation, click_source) in cases {
        verify_c_sources(click_source, &[("identity.c", c_source)]).unwrap_or_else(|error| {
            panic!("grouped top-level {operation} should verify: {error:?}")
        });
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_15")]
fn smart_pure_if_retains_checked_arm_proofs_directly() {
    let click_source = r#"
        theorem equality_case(x: int32) {
            requires x == 0;
            ensures x == 0 or not (x == 0) by {
                close();
            }
        }

        theorem inequality_case(x: int32) {
            requires not (x == 0);
            ensures x == 0 or not (x == 0) by {
                close();
            }
        }

        theorem equality_excluded_middle_smart(x: int32) {
            ensures x == 0 or not (x == 0) by {
                if x == 0 {
                    apply(equality_case(x));
                    close();
                } else {
                    apply(inequality_case(x));
                    close();
                }
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("smart if arms should search by applying steps to branch-local Proofs");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_15")]
fn smart_pure_cases_retains_checked_arm_proofs_directly() {
    let click_source = r#"
        theorem retain_sign_case_smart(x: int32) {
            requires x <= 0 or x > 0;

            ensures x <= 0 or x > 0 by {
                cases {
                    x <= 0 => {
                        close();
                    }
                    x > 0 => {
                        close();
                    }
                }
            }
        }
    "#;

    verify_c_sources(click_source, &[])
        .expect("smart cases arms should search by applying steps to branch-local Proofs");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_15")]
fn fixed_state_have_cases_certificate_uses_checked_proof_branches() {
    let c_source = r#"
        int32 keep(int32 x) {
            return x;
        }
    "#;
    let click_source = r#"
        verifying "keep.c";

        int32 keep(int32 x) {
            requires x <= 0 or x > 0;
            ensures sign: x <= 0 or x > 0;
        } by {
            step_until(function.exit);
            have x <= 0 or x > 0 by {
                cases {
                    x <= 0 => {
                        close();
                    }
                    x > 0 => {
                        close();
                    }
                }
            }
            close();
        }
    "#;

    verify_c_sources(click_source, &[("keep.c", c_source)])
        .expect("fixed-state have cases should check through branch-local Proofs");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_16")]
fn smart_fixed_state_have_if_retains_checked_arm_proofs_directly() {
    let c_source = r#"
        int32 keep(int32 x) {
            return x;
        }
    "#;
    let click_source = r#"
        theorem equality_case(x: int32) {
            requires x == 0;
            ensures x == 0 or not (x == 0) by {
                close();
            }
        }

        theorem inequality_case(x: int32) {
            requires not (x == 0);
            ensures x == 0 or not (x == 0) by {
                close();
            }
        }

        verifying "keep.c";

        int32 keep(int32 x) {
            ensures excluded_middle: x == 0 or not (x == 0);
        } by {
            step_until(function.exit);
            have x == 0 or not (x == 0) by {
                if x == 0 {
                    apply(equality_case(x));
                    close();
                } else {
                    apply(inequality_case(x));
                    close();
                }
            }
            close();
        }
    "#;

    let verified = verify_c_sources(click_source, &[("keep.c", c_source)]);
    let verified = verified
        .expect("smart fixed-state-have arms should retain their checked Proof descendants");
    let expanded = verified[0]
        .expanded_proof_tactics()
        .expect("the retained branch-local theorem paths should expand");
    assert!(
        format!("{expanded:?}").contains("ApplyTheorem("),
        "{expanded:#?}"
    );
    let expanded_source = expand_c_claim_source(
        click_source,
        &[("keep.c", c_source)],
        "keep",
        ContractProofClaim::Grouped,
    )
    .expect("the checked fixed-state branch paths should serialize");
    assert!(
        expanded_source.contains("apply(equality_case(x));")
            && expanded_source.contains("apply(inequality_case(x));"),
        "{expanded_source}"
    );
    verify_c_sources(&expanded_source, &[("keep.c", c_source)])
        .expect("the serialized fixed-state branch paths should independently reverify");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_16")]
fn leading_universal_contradiction_scope_stays_on_proof() {
    let c_source = "int32 impossible_universal(int32 x) { return x; }";
    let click_source = r#"
        verifying "impossible_universal.c";

        int32 impossible_universal(int32 x) {
            requires x == 0;
            requires x != 0;
            ensures result == x;
        } by {
            have forall (k: int32) { k == k } by {
                close();
            }
            step_until(function.exit);
            close();
        }
    "#;

    let (verified, flat_units) = proof::count_flat_proof_units(|| {
        verify_c_sources(click_source, &[("impossible_universal.c", c_source)])
    });
    verified.expect("a checked contradiction should close the leading universal scope");
    assert_eq!(flat_units, 1, "the grouped proof should retain one Proof");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_16")]
fn enumerate_closes_a_constant_bounded_universal_goal() {
    let c_source = r#"
        int32 keep(int32 x) {
            return x;
        }
    "#;
    let click_source = r#"
        verifying "keep.c";

        int32 keep(int32 x) {
            requires x <= 5;
            ensures bounded: forall (k: int32) { 0 <= k and k < 2 implies x <= 5 };
        } by {
            step_until(function.exit);
            have forall (k: int32) { 0 <= k and k < 2 implies x <= 5 } by {
                have 0 <= 0 and 0 < 2 implies x <= 5 by { intro() { close(); } }
                have 0 <= 1 and 1 < 2 implies x <= 5 by { intro() { close(); } }
                enumerate();
            }
            close();
        }
    "#;

    verify_c_sources(click_source, &[("keep.c", c_source)])
        .expect("written instances should close the bounded universal by enumeration");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_16")]
fn enumerate_requires_each_in_range_instance_as_an_available_fact() {
    let c_source = r#"
        int32 keep(int32 x) {
            return x;
        }
    "#;
    // The `k == 0` instance (`0 <= x`) is neither written nor an available
    // fact, so the enumeration must fail instead of deriving the missing
    // case by search.
    let click_source = r#"
        verifying "keep.c";

        int32 keep(int32 x) {
            requires 1 <= x;
            ensures bounded: forall (k: int32) { 0 <= k and k < 2 implies k <= x };
        } by {
            step_until(function.exit);
            have forall (k: int32) { 0 <= k and k < 2 implies k <= x } by {
                have 0 <= 1 and 1 < 2 implies 1 <= x by { intro() { close(); } }
                enumerate();
            }
            close();
        }
    "#;

    let error = verify_c_sources(click_source, &[("keep.c", c_source)])
        .expect_err("a missing in-range instance must fail the enumeration");
    assert!(
        error
            .message()
            .contains("`enumerate()` could not prove `0 <= x`"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_17")]
fn enumerate_requires_a_constant_bounded_universal_goal() {
    let c_source = r#"
        int32 keep(int32 x) {
            return x;
        }
    "#;
    // The binder has no constant upper bound, so there is no finite
    // instantiation table to check.
    let click_source = r#"
        verifying "keep.c";

        int32 keep(int32 x) {
            requires x <= 5;
            ensures bounded: forall (k: int32) { 0 <= k and k < x implies x <= 5 };
        } by {
            step_until(function.exit);
            have forall (k: int32) { 0 <= k and k < x implies x <= 5 } by {
                enumerate();
            }
            close();
        }
    "#;

    let error = verify_c_sources(click_source, &[("keep.c", c_source)])
        .expect_err("an unbounded universal goal must not enumerate");
    assert!(
        error
            .message()
            .contains("`enumerate` requires a universal goal"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_17")]
fn disjunctive_premise_solve_expands_to_a_replayable_certificate() {
    let c_source = r#"
        int32 select_first(int32* left, int32* right, int32 choose_left) {
            int32* selected;
            if (choose_left != 0) {
                selected = left;
            } else {
                selected = right;
            }
            return selected[0];
        }
    "#;
    let click_source = r#"
        verifying "select_first.c";

        int32 select_first(int32* left, int32* right, int32 choose_left) {
            views left[0..1];
            views right[0..1];

            ensures result == left[0] or result == right[0] by {
                step();
                branch ensuring {
                    fact selected == left or selected == right;
                    views selected[0..1];
                } {
                    true => {
                        step();
                        have selected == left or selected == right by {
                            have selected == left by { close(); }
                            close();
                        }
                    }
                    false => {
                        step();
                        have selected == left or selected == right by {
                            have selected == right by { close(); }
                            close();
                        }
                    }
                }
                step();
                close();
            }
        }
    "#;

    let verified = verify_c_sources(click_source, &[("select_first.c", c_source)])
        .expect("the disjunctive-premise postcondition should verify");
    let expanded = verified[0].expanded_proof_tactics().unwrap_or_else(|| {
        panic!(
            "the disjunctive-premise solve should expand: {:?}",
            verified[0].expansion_blocker()
        )
    });
    // Shared read comparison can now cite the retained disjunction directly,
    // so eliminating it again with `cases` is unnecessary. The stronger
    // requirement is an explicit certificate that cold-checks without search.
    assert!(
        !format!("{expanded:?}").contains("Solve"),
        "the emitted certificate must not retain discovery tactics: {expanded:?}"
    );
    ProofCertificate::from_proof_tactics(&expanded)
        .expect("the disjunctive-premise expansion should be a surface certificate");
    let expanded_source = expand_checked_grouped_claim(click_source, &verified, "select_first")
        .expect("the checked disjunctive proof should print");
    crate::surface::proof::without_implicit_solve(|| {
        verify_c_sources(&expanded_source, &[("select_first.c", c_source)])
    })
    .expect("the printed disjunctive certificate must cold-check without search");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn explicit_pointer_translation_checks_only_named_premises() {
    let source = r#"
        theorem translated(p: int32*, arr: int32*, i: int32, n: int32) {
            requires p == arr + i;
            requires i < n;
            ensures p + 1 == arr + (i + 1) by {
                deduce(p == arr + i, i < n);
            }
        }
    "#;
    verify_c_sources(source, &[]).unwrap_or_else(|e| panic!("{}", e.message()));
    for omitted in ["deduce(p == arr + i)", "deduce(i < n)"] {
        let missing = source.replace("deduce(p == arr + i, i < n)", omitted);
        assert!(
            verify_c_sources(&missing, &[]).is_err(),
            "unnamed ambient premises must not be used"
        );
    }
    let unavailable = source.replace("requires i < n;", "requires i <= n;");
    assert!(verify_c_sources(&unavailable, &[]).is_err());
    let wrong = source.replace("ensures p + 1", "ensures p + 2");
    assert!(verify_c_sources(&wrong, &[]).is_err());
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_17")]
fn pure_rewrite_rejects_an_int32_equality_that_is_not_available() {
    // `offset == 1` is not an available fact, so the explicit rewrite
    // certificate must be rejected instead of substituting an unproven
    // equality inside the pointer goal.
    let click_source = r#"
        theorem pointer_add_wrong_offset(
            base: int32*,
            offset: int32,
            target: int32*
        ) {
            requires base == target;
            requires offset == 0;

            ensures base + offset == target by {
                rewrite(offset, 1);
                close();
            }
        }
    "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a rewrite by an unproven equality must fail check");
    assert!(
        error
            .message()
            .contains("`rewrite` requires its equality to be an exact available fact"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_18")]
fn branching_pure_disjunction_lowers_to_left_right_certificate() {
    let click_source = r#"
        theorem int32_sign_split(x: int32) {
            ensures x <= 0 or x > 0 by {
                if x <= 0 {
                    close();
                } else {
                    close();
                }
            }
        }
    "#;

    verify_c_sources(click_source, &[]).expect(
        "each branch proves its polarity-equivalent disjunct, so the smart branching proof should lower to left/right",
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_18")]
fn known_rejects_a_disjunction_neither_side_of_which_is_a_fact() {
    // The then-branch assumes `x <= 3`, which is neither `x <= 0` nor
    // `x > 5`; `close()` looks the two sides up and derives nothing.
    let click_source = r#"
        theorem neither_side_is_a_fact(x: int32) {
            ensures x <= 0 or x > 5 by {
                if x <= 3 {
                    close();
                } else {
                    close();
                }
            }
        }
    "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a disjunction with no available side must fail check");
    assert!(
        error.message().contains("is not available"),
        "unexpected error: {}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_18")]
fn smart_nonstrict_then_strict_transitivity_closes_a_pure_goal() {
    let click_source = r#"
        theorem below_from_le_lt(x: int32, y: int32) {
            requires 0 <= x;
            requires x < y;

            ensures 0 < y by {
                close();
            }
        }
    "#;

    verify_c_sources(click_source, &[]).expect(
        "a non-strict leg followed by a strict leg should close through `integer::int32_less_equal_less_than_transitive`",
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_18")]
fn apply_le_lt_transitive_requires_its_nonstrict_leg_listed() {
    // Without `0 <= x` as an available fact the theorem's first requirement
    // has no proof, so the explicit application must fail instead of
    // rubber-stamping the missing leg.
    let click_source = r#"
        theorem less_equal_less_than_transitive(first: int32, middle: int32, last: int32) {
            requires first <= middle;
            requires middle < last;

            ensures first < last;
        }

        theorem below_missing_leg(x: int32, y: int32) {
            requires x < y;

            ensures 0 < y by {
                apply(less_equal_less_than_transitive(0, x, y));
                close();
            }
        }
    "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a transitivity application missing its non-strict leg must fail");
    assert!(
        error.message().contains("has an unproved obligation"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_19")]
fn smart_rewrite_folds_substituted_constants_to_a_strict_constant_bound() {
    // Substituting `x == 0` inside `x + 1` leaves the two-constant `0 + 1`,
    // which the rewrite folds so the strict constant bound closes through
    // the named successor rule against the listed `2 <= bound`.
    let click_source = r#"
        theorem successor_of_zero_below_bound(x: int32, bound: int32) {
            requires x == 0;
            requires 2 <= bound;

            ensures x + 1 < bound by {
                close();
            }
        }
    "#;

    verify_c_sources(click_source, &[]).expect(
        "the folded constant successor should close through the strict constant lower bound",
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_19")]
fn apply_lt_le_transitive_rejects_a_false_constant_leg() {
    // `2 < 2` is false, so the constant leg cannot be discharged by
    // normalization and the application must fail.
    let click_source = r#"
        theorem less_than_less_equal_transitive(first: int32, middle: int32, last: int32) {
            requires first < middle;
            requires middle <= last;

            ensures first < last;
        }

        theorem false_constant_leg(bound: int32) {
            requires 2 <= bound;

            ensures 2 < bound by {
                apply(less_than_less_equal_transitive(2, 2, bound));
                close();
            }
        }
    "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a false constant leg must not be rubber-stamped");
    assert!(
        error.message().contains("has an unproved obligation"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_19")]
fn apply_predecessor_upper_bound_closes_from_both_listed_legs() {
    let click_source = r#"
        theorem nonnegative_predecessor_upper_bound(value: int32, bound: int32) {
            requires 0 <= value;
            requires value <= bound;

            ensures to_integer(value - 1) <= to_integer(bound);
        }

        theorem predecessor_keeps_bound(value: int32, bound: int32) {
            requires 0 <= value;
            requires value <= bound;

            ensures to_integer(value - 1) <= to_integer(bound) by {
                apply(nonnegative_predecessor_upper_bound(value, bound));
            }
        }
    "#;

    verify_c_sources(click_source, &[]).expect(
        "a nonnegative value's predecessor should keep its upper bound through \
         an applied predecessor-bound theorem",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn outcome_predecessor_upper_bound_writes_a_rewritten_nonnegative_leg() {
    // The decrement's kernel derivation pins `p->low` through the written
    // equality, so the nonnegativity leg of the predecessor rule is not a
    // selected premise. The outcome planner must write that leg as a nested
    // `have` closed by explicit rewrites, not silently absorb the
    // derivation.
    let c_source = r#"
        struct pair {
            int32 low;
            int32 high;
        };

        void drop_one(struct pair* pair) {
            pair->low = pair->low - 1;
        }
    "#;
    let click_source = r#"
        predicate ordered_pair(pair: struct pair*) {
            0 <= pair->low and pair->low <= pair->high
        }

        verifying "drop_one.c";

        void drop_one(struct pair* pair) {
            requires ordered_pair(pair);
            requires pair->low == 1;
            owns *pair;

            ensures ordered_pair(pair);
        } by {
            reveal(ordered_pair(pair));
            step_until(function.exit);
            close();
        }
    "#;

    let verified = verify_c_sources(click_source, &[("drop_one.c", c_source)]);
    verified.unwrap_or_else(|error| {
        panic!(
            "the outcome conjunction should split and close its predecessor bound: {}",
            error.message()
        )
    });
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn apply_predecessor_upper_bound_requires_its_nonnegative_leg_listed() {
    // Without `0 <= value` established, the theorem's first requirement has
    // no proof, so the explicit application must fail instead of
    // rubber-stamping the missing leg.
    let click_source = r#"
        theorem nonnegative_predecessor_upper_bound(value: int32, bound: int32) {
            requires 0 <= value;
            requires value <= bound;

            ensures value - 1 <= bound;
        }

        theorem predecessor_missing_leg(value: int32, bound: int32) {
            requires value <= bound;

            ensures value - 1 <= bound by {
                apply(nonnegative_predecessor_upper_bound(value, bound));
                close();
            }
        }
    "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a predecessor bound application missing its nonnegative leg must fail");
    assert!(
        error.message().contains("has an unproved obligation"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_20")]
fn apply_predecessor_upper_bound_rejects_a_false_nonnegative_leg() {
    // `0 <= -1` is false, so the nonnegative leg cannot be discharged by
    // normalization and the application must fail.
    let click_source = r#"
        theorem nonnegative_predecessor_upper_bound(value: int32, bound: int32) {
            requires 0 <= value;
            requires value <= bound;

            ensures value - 1 <= bound;
        }

        theorem predecessor_false_leg(bound: int32) {
            requires -1 <= bound;

            ensures -1 - 1 <= bound by {
                apply(nonnegative_predecessor_upper_bound(-1, bound));
                close();
            }
        }
    "#;

    let error = verify_c_sources(click_source, &[])
        .expect_err("a false nonnegative leg must not be rubber-stamped");
    assert!(
        error.message().contains("has an unproved obligation"),
        "{}",
        error.message()
    );
}

const THREE_WAY_CASES: &str = r#"
theorem three_way(x: int32) {
    requires x == 1 or x == 2 or x == 3;
    ensures x >= 1 by {
        cases {
            x == 1 => {
                rewrite(x, 1);
                close();
            }
            x == 2 => {
                close();
            }
            x == 3 => {
                rewrite(x, 3);
                close();
            }
        }
    }
}
"#;

/// `cases` takes one arm per disjunct, any number from two: three arms
/// eliminate `x == 1 or x == 2 or x == 3`, and expansion of the smart
/// tactic in the middle arm keeps every arm in place and reverifies.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_20")]
fn three_arm_cases_verifies_and_expands() {
    verify_c_sources(THREE_WAY_CASES, &[]).unwrap_or_else(|error| panic!("{}", error.message()));
    let expanded = expand_c_claim_source_by_label(
        THREE_WAY_CASES,
        &[],
        &crate::surface::claim_labels::claim(THREE_WAY_CASES, &[], "ensures x >= 1 by {"),
    )
    .unwrap_or_else(|error| panic!("{}", error.message()));
    for arm in ["x == 1 => {", "x == 2 => {", "x == 3 => {"] {
        assert!(expanded.contains(arm), "{expanded}");
    }
    assert!(!expanded.contains("solve();"), "{expanded}");
    verify_c_sources(&expanded, &[])
        .unwrap_or_else(|error| panic!("{}\n{expanded}", error.message()));
}

/// Reordering the alternatives is valid, but each body must still prove its
/// goal from its own written assumption rather than the old arm position.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_20")]
fn reordered_cases_check_bodies_under_their_written_assumptions() {
    let reordered = THREE_WAY_CASES
        .replacen("x == 1 => {", "x == 0 => {", 1)
        .replacen("x == 2 => {", "x == 1 => {", 1)
        .replacen("x == 0 => {", "x == 2 => {", 1);
    let error = verify_c_sources(&reordered, &[])
        .expect_err("the first body still cites x == 1 while its arm assumes x == 2");
    assert!(
        error
            .message()
            .contains("`rewrite` requires its equality to be an exact available fact"),
        "{}",
        error.message()
    );
    let corrected = reordered.replacen("rewrite(x, 1);", "rewrite(x, 2);", 1);
    verify_c_sources(&corrected, &[]).expect("reordered exhaustive alternatives work");
}

/// `outcomes` names its arms like `match` does, so they may come in either
/// order, each exactly once.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_21")]
fn parses_outcomes_arms_in_either_order() {
    let source = FILL3_CLICK.replace(
        "== 2;",
        "== 2 by { outcomes { threw => { close(); } returned => { step_until(function.exit); close(); } } }",
    );
    let file = parse(&source).expect("outcomes arms in either order should parse");
    let tactics = file.function_blocks()[0].ensures()[0]
        .proof()
        .tactics()
        .expect("expected tactics");
    assert!(matches!(
        &tactics[0],
        ProofTactic::CallOutcomes(ProofCallOutcomes {
            returned_tactics,
            threw_tactics,
            ..
        }) if returned_tactics == &[ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT), ProofTactic::Close]
            && threw_tactics == &[ProofTactic::Close]
    ));

    let duplicate = FILL3_CLICK.replace(
        "== 2;",
        "== 2 by { outcomes { returned => { close(); } returned => { close(); } } }",
    );
    let error = parse(&duplicate).expect_err("an arm written twice is refused");
    assert!(
        error
            .message()
            .contains("duplicate `outcomes` arm `returned`"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_21")]
fn pure_machine_witness_instantiates_supported_c_binders() {
    let source = r#"
        theorem split_sum(n: int32) {
            requires 0 <= n and n <= 100;
            ensures exists (a: int32, b: int32) { a + b == n and 0 <= a and 0 <= b } by {
                witness(n, 0);
                close();
            }
        }
        theorem pointer_witness(p: int32*) {
            ensures exists (q: int32*) { q == p } by {
                witness(p);
                close();
            }
        }
    "#;
    verify_c_sources(source, &[]).expect("pure witness accepts machine and pointer binders");
    let false_claim = source.replace("witness(n, 0)", "witness(n, 1)");
    assert!(
        verify_c_sources(&false_claim, &[]).is_err(),
        "the instantiated body must still be proved"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: mixed-type witness expansion, alpha-renaming, and cold replay"]
fn positional_witnesses_preserve_mixed_types_and_cold_replay() {
    for proof in [
        "witness(n, m, p);",
        "witness(n); have m == m; witness(m, p);",
    ] {
        let source = format!(
            r#"
            theorem positional(n: int32, m: Integer, p: int32*) {{
                ensures answer: exists (first: int32, second: Integer, third: int32*) {{
                    first == n and second == m and third == p
                }} by {{ {proof} close(); }}
            }}
        "#
        );
        for source in [
            source.clone(),
            source
                .replace("first", "renamed")
                .replace("second", "another"),
        ] {
            verify_c_sources(&source, &[]).expect("positional witnesses ignore binder spelling");
            let expanded = expand_c_claim_source_by_label(
                &source,
                &[],
                &crate::surface::claim_labels::claim(&source, &[], "ensures answer:"),
            )
            .expect("mixed positional witnesses expand");
            assert!(expanded.contains("witness("), "{expanded}");
            assert!(!expanded.contains("solve("), "{expanded}");
            crate::surface::proof::without_implicit_solve(|| verify_c_sources(&expanded, &[]))
                .expect("positional expansion cold-replays without search");
        }
    }
    let bindings = [
        ("i: Integer", "3"),
        ("m: int32", "4"),
        ("f: Flag", "Flag::Set"),
    ];
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let declarations = order.map(|index| bindings[index].0).join(", ");
        let arguments = order.map(|index| bindings[index].1).join(", ");
        let source = format!(
            "spec enum Flag {{ Set }} theorem ordered() {{ ensures answer: exists ({declarations}) {{ i == 3 and m == 4 and f == Flag::Set }} by {{ witness({arguments}); close(); }} }}"
        );
        verify_c_sources(&source, &[])
            .expect("each positional value keeps its declared binder type");
        let expanded = expand_c_claim_source_by_label(
            &source,
            &[],
            &crate::surface::claim_labels::claim(&source, &[], "ensures answer:"),
        )
        .unwrap();
        crate::surface::proof::without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .expect("mixed binder orders cold-replay without search");
    }
    for source in [
        "spec enum Flag { Set } theorem bad() { ensures exists (i: Integer, f: Flag) { i == 3 and f == Flag::Set } by { witness(Flag::Set, 3); close(); } }",
        "theorem bad() { ensures exists (x: int32) { x == 3 } by { witness(3, 4); close(); } }",
        "theorem bad() { ensures exists (x: Integer, y: Integer) { x == 3 and y == 4 } by { witness(4, 3); close(); } }",
    ] {
        assert!(verify_c_sources(source, &[]).is_err(), "{source}");
    }
}

#[test]
fn machine_witness_substitution_keeps_the_checked_producer() {
    use crate::kernel::{
        ExecutionValue, KernelTerm, KernelTermExport, KernelType, MachineIntegerType, ProgramType,
        Proposition, Sort, Term, Variable,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(10993621);
    let ty = KernelType::Program(ProgramType::UInt32);
    let root = KernelTerm::fixture_call(ty.clone(), "checked_witness".into(), vec![]);
    let body = Proposition::Predicate {
        name: "seen".into(),
        arguments: vec![Term::ProgramValue(
            ExecutionValue::Shared(KernelTerm::variable(ty, variable)).into(),
        )],
    };
    let goal = crate::kernel::quantifiers::close_exists(
        "w".into(),
        variable,
        Sort::ProgramInteger(MachineIntegerType::UInt32),
        &body,
    )
    .unwrap();
    let exports = KernelTermExport::machine_export_count();
    let result = crate::surface::checking::apply_witness_tactic(
        ExecutionValue::Shared(root.clone()),
        goal.clone(),
        "goal",
        0,
        1,
    )
    .unwrap();
    let Proposition::Predicate { arguments, .. } = result else {
        panic!("substituted witness body")
    };
    assert!(
        matches!(arguments.as_slice(), [Term::ProgramValue(value)] if value.root() == Some(&root))
    );
    let wrong = KernelTerm::fixture_call(
        KernelType::Program(ProgramType::Int32),
        "wrong_witness".into(),
        vec![],
    );
    assert!(
        crate::surface::checking::apply_witness_tactic(
            ExecutionValue::Shared(wrong.clone()),
            goal,
            "goal",
            0,
            1
        )
        .is_err()
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_native_argument() && !wrong.has_cached_native_argument());
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_21")]
fn pure_machine_witness_rejects_wrong_types_with_binder_and_types() {
    for (source, expected, actual) in [
        (
            r#"spec enum Flag { Clear } theorem bad(n: Flag) { ensures exists (x: int32) { x == 0 } by { witness(n); close(); } }"#,
            "int32",
            "Flag",
        ),
        (
            r#"theorem bad(n: Integer) { ensures exists (x: int32) { x == 0 } by { witness(n); close(); } }"#,
            "int32",
            "Integer",
        ),
        (
            r#"theorem bad(p: int32*) { ensures exists (x: int32) { x == 0 } by { witness(p); close(); } }"#,
            "int32",
            "int32*",
        ),
        (
            r#"theorem bad(n: int32) { ensures exists (x: int32*) { x == x } by { witness(n); close(); } }"#,
            "int32*",
            "int32",
        ),
        (
            r#"theorem bad(p: int64*) { ensures exists (x: int32*) { x == x } by { witness(p); close(); } }"#,
            "int32*",
            "int64*",
        ),
    ] {
        let error = verify_c_sources(source, &[]).expect_err("witness type must match its binder");
        let message = error.message();
        assert!(message.contains("witness `x`"), "{message}");
        assert!(
            message.contains(&format!("expected {expected}")),
            "{message}"
        );
        assert!(message.contains(&format!("got {actual}")), "{message}");
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_21")]
fn pure_machine_witness_preserves_lexical_bindings_and_pointer_types() {
    for pointer_type in [
        "void*", "int8*", "uint8*", "int16*", "uint16*", "int32*", "uint32*", "int64*", "uint64*",
        "int32**",
    ] {
        let source = format!(
            "theorem retain(p: {pointer_type}) {{ let saved = p; ensures exists (p: {pointer_type}) {{ p == saved }} by {{ witness(p); close(); }} }}"
        );
        verify_c_sources(&source, &[])
            .unwrap_or_else(|error| panic!("{pointer_type}: {}", error.message()));
    }
    let source = "theorem retain(n: int32) { let saved = n; ensures exists (n: int32) { n == saved } by { witness(n); close(); } }";
    verify_c_sources(source, &[])
        .expect("a witness keeps its lexical alias despite binder shadowing");
    let position = expansion::position_at_offset(source, source.find("close();").unwrap());
    let expanded = expand_c_tactic_source_at(source, &[], position.line, position.column)
        .expect("the proof after a pure machine witness expands");
    verify_c_sources(&expanded, &[]).expect("the expanded witness proof re-verifies");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn pure_machine_witness_preserves_binder_widths() {
    for scalar_type in [
        "int8", "int16", "int32", "uint8", "uint16", "uint32", "int64", "uint64",
    ] {
        let source = format!(
            "theorem retain(n: {scalar_type}) {{ ensures exists (x: {scalar_type}) {{ x == n }} by {{ witness(n); close(); }} }}"
        );
        verify_c_sources(&source, &[])
            .unwrap_or_else(|error| panic!("{scalar_type}: {}", error.message()));
        // Type bounds are supplied by the typed binder's introduction;
        // only the written forall needs an intro, at every machine width.
        let source = format!(
            "theorem retain(n: {scalar_type}) {{ ensures forall (x: {scalar_type}) {{ exists (y: {scalar_type}) {{ y == x }} }} by {{ intro() {{ witness(x); close(); }} }} }}"
        );
        verify_c_sources(&source, &[])
            .unwrap_or_else(|error| panic!("{scalar_type} universal: {}", error.message()));
        let position = expansion::position_at_offset(&source, source.find("close();").unwrap());
        let expanded = expand_c_tactic_source_at(&source, &[], position.line, position.column)
            .expect("typed witness proof expands");
        verify_c_sources(&expanded, &[]).expect("expanded typed witness proof re-verifies");
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_22")]
fn pure_machine_witness_rejects_different_widths_and_signedness() {
    for (binder, witness) in [
        ("int64", "int32"),
        ("uint8", "int8"),
        ("uint8", "uint16"),
        ("int64", "uint64"),
    ] {
        let source = format!(
            "theorem bad(n: {witness}) {{ ensures exists (x: {binder}) {{ x == x }} by {{ witness(n); close(); }} }}"
        );
        let error =
            verify_c_sources(&source, &[]).expect_err("witness must have the exact binder type");
        assert!(
            error.message().contains("wrong type"),
            "{}",
            error.message()
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn pure_witness_captures_declaration_aliases_and_reverifies_expansion() {
    for (ty, annotation) in [
        ("int32*", ""),
        ("int32", ""),
        ("int64", ""),
        ("uint8", ""),
        ("Integer", ": Integer"),
    ] {
        let source = format!(
            r#"
            theorem retain(p: {ty}) {{
                let saved{annotation} = p;
                let again{annotation} = saved;
                ensures exists (p: {ty}) {{ p == saved }} by {{
                    witness(again);
                    close();
                }}
            }}
            theorem captured(p: {ty}) {{
                let saved{annotation} = p;
                ensures forall (p: {ty}) {{ exists (q: {ty}) {{ q == saved }} }} by {{
                    intro() {{
                        witness(saved);
                        close();
                    }}
                }}
            }}
            theorem shadow_alias(p: {ty}) {{
                let saved{annotation} = p;
                ensures forall (saved: {ty}) {{ exists (q: {ty}) {{ q == saved }} }} by {{
                    intro() {{
                        witness(saved);
                        close();
                    }}
                }}
            }}
            theorem nested(p: {ty}) {{
                let saved{annotation} = p;
                ensures forall (p: {ty}) {{ exists (saved: {ty}) {{ saved == p }} }} by {{
                    intro() {{
                        witness(p);
                        close();
                    }}
                }}
            }}
        "#
        );
        verify_c_sources(&source, &[]).unwrap_or_else(|error| panic!("{ty}: {}", error.message()));
        for label in [
            "‸ensures exists (p: ",
            "‸ensures forall (p: {ty}) {{ exists (q: ",
            "‸ensures forall (saved: ",
            "‸ensures forall (p: {ty}) {{ exists (saved: ",
        ] {
            let label = label.replace("{ty}", ty).replace("{{", "{");
            let expanded = expand_c_claim_source_by_label(
                &source,
                &[],
                &crate::surface::claim_labels::claim(&source, &[], &label),
            )
            .expect("alias witness proof should expand");
            verify_c_sources(&expanded, &[]).expect("expanded alias witness should reverify");
        }
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_22")]
fn pure_witness_aliases_preserve_outer_binding_and_do_not_prove_false_bodies() {
    for (ty, annotation) in [("int32", ""), ("Integer", ": Integer")] {
        let source = format!(
            r#"
            theorem false_claim(p: {ty}) {{
                requires p == 0;
                let saved{annotation} = p;
                ensures forall (p: {ty}) {{ exists (q: {ty}) {{ q == p }} }} by {{
                    intro() {{
                        witness(saved);
                        deduce();
                    }}
                }}
            }}
        "#
        );
        let error = verify_c_sources(&source, &[])
            .expect_err("outer alias cannot equal every introduced value");
        assert!(
            error
                .message()
                .contains("could not close the remaining witness obligations"),
            "{ty}: {}",
            error.message()
        );
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_22")]
fn pure_witness_declaration_aliases_keep_literal_types_and_source_scope() {
    let source = r#"
        theorem literals() {
            let machine = 0;
            let integer: Integer = 0;
            ensures exists (n: int32) { n == 0 } by { witness(machine); close(); }
            ensures exists (n: Integer) { n == 0 } by { witness(integer); close(); }
        }
        spec enum Flag { Clear }
        theorem algebraic(p: Flag) {
            let saved = p;
            ensures exists (q: Flag) { q == saved } by { witness(saved); close(); }
        }
    "#;
    verify_c_sources(source, &[]).expect("aliases retain their C, Integer and algebraic types");
    let captured = r#"
        function double(x: Integer) -> Integer { x + x }
        theorem capture(p: Integer) {
            let saved: Integer = p;
            let twice = double(saved);
            ensures forall (p: Integer) { exists (q: Integer) { q == twice } } by {
                intro() {
                    witness(twice);
                    close();
                }
            }
        }
    "#;
    let expanded = expand_c_claim_source_by_label(
        captured,
        &[],
        &crate::surface::claim_labels::claim(
            captured,
            &[],
            "ensures forall (p: Integer) { exists (q: Integer) { q == twice } } by {",
        ),
    )
    .expect("an inferred Integer alias can capture a function of an outer binding");
    assert!(expanded.contains("witness(twice)"), "{expanded}");
    assert!(!expanded.contains("binder("), "{expanded}");
    verify_c_sources(&expanded, &[]).expect("the expanded witness keeps its lexical scope");

    let later = r#"
        theorem later(p: int32) {
            ensures exists (q: int32) { q == p } by { witness(saved); close(); }
            let saved = p;
        }
    "#;
    let error = verify_c_sources(later, &[]).expect_err("a later declaration is not in scope");
    assert!(
        error.message().contains("unbound variable `saved`"),
        "{}",
        error.message()
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/tests/tactic_tests/logical_tactics.rs");
}

const TERMINAL_BINDINGS_C: &str =
    "int32 identity(int32 n) { return n; } int32 f(int32 n) { return identity(n); }";
const TERMINAL_BINDINGS_CLICK: &str = r#"
        verifying "terminal_bindings.c";
        int32 identity(int32 n) { ensures result == n; }
        int32 f(int32 n) {
            ensures returned: result == n;
        } by {
            if n >= 0 {
                let { result: positive } = step(identity);
                have positive == n;
                step_until(function.exit);
                have result == positive;
                close();
            } else {
                let { result: negative } = step(identity);
                have negative == n;
                step_until(function.exit);
                have result == negative;
                close();
            }
        }
    "#;

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_23")]
fn terminal_if_tactics_keep_their_call_bindings_in_their_own_arms() {
    let source = TERMINAL_BINDINGS_CLICK;
    let sources = [("terminal_bindings.c", TERMINAL_BINDINGS_C)];
    let verified = verify_c_sources(source, &sources)
        .expect("each checked call alias remains in its own arm after execute");
    let expanded = expand_checked_grouped_claim(source, &verified, "f").unwrap();
    verify_c_sources(&expanded, &sources)
        .expect("the expanded call-binding proof checks independently");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_23")]
fn terminal_if_tactics_refuse_sibling_bindings_and_false_results() {
    let source = TERMINAL_BINDINGS_CLICK;
    let sources = [("terminal_bindings.c", TERMINAL_BINDINGS_C)];
    for invalid in [
        source.replace("have result == negative;", "have result == positive;"),
        source.replace(
            "ensures returned: result == n;",
            "ensures returned: result != n;",
        ),
    ] {
        let error = verify_c_sources(&invalid, &sources)
            .expect_err("sibling aliases and false results are refused");
        assert_eq!(error.kind(), ClickErrorKind::Proof, "{error}");
        assert!(!error.message().contains("budget exhausted"), "{error}");
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by logical_tactics_batch_23")]
fn terminal_if_tactics_keep_claim_local_existential_witnesses() {
    let source = TERMINAL_BINDINGS_CLICK;
    let sources = [("terminal_bindings.c", TERMINAL_BINDINGS_C)];
    let existential = source
        .replace(
            "ensures returned: result == n;",
            "requires exists (k: int32) { k == n }; ensures exists (j: int32) { j == result };",
        )
        .replace(
            "close();\n            }",
            "let w = obtain(exists (w: int32) { w == n }); witness(w); close();\n            }",
        );
    verify_c_sources(&existential, &sources)
        .expect("post-execution existence proofs retain their own obtained witnesses");
}

#[cfg(feature = "fast-gate")]
test_batches! {
    file: "logical_tactics.rs",
    marker: "logical_tactics_batch_",
    logical_tactics_batch_00: [
        fixed_state_solve_closes_from_false_without_leaking_into_other_contracts,
        solve_rewrites_constructor_equality_before_disequality,
        solve_orients_pure_function_equality_inside_constructor_goal,
        explicit_nonnegative_add_definedness_certifies_the_whole_contract,
    ],
    logical_tactics_batch_01: [
        apply_using_uses_ambient_loadability_only_to_lower_explicit_premises,
        source_expander_makes_theorem_application_premises_explicit,
        defined_rejects_concrete_undefined_expression,
    ],
    logical_tactics_batch_02: [
        failed_fixed_state_close_does_not_dump_internal_memory,
        known_computes_leaves_and_uses_exact_propagation,
        parses_local_have_proof_tactic,
        contract_lets_do_not_capture_later_quantifier_binders,
    ],
    logical_tactics_batch_03: [
        capture_avoiding_contract_lets_preserve_written_proof_names_and_expansion,
        fixed_state_proof_intro_places_forall_binder_in_surface_scope,
        parses_proof_if_tactic,
        parses_existential_proof_tactics,
    ],
    logical_tactics_batch_04: [
        rejects_named_requirement,
        parses_unnamed_ensure_clause,
        parses_solve_tactic,
        parses_old_memory_postcondition,
    ],
    logical_tactics_batch_05: [
        rejects_legacy_structural_region_syntax,
        rejects_legacy_proof_tactic_region_syntax,
        parses_click_proposition_syntax,
        parses_rust_style_let_annotations,
    ],
    logical_tactics_batch_06: [
        parses_contract_level_let_bindings,
        parses_contract_level_let_where_bindings,
        parses_proposition_let_where_bindings,
        rejects_contract_let_parameter_name_conflict,
    ],
    logical_tactics_batch_07: [
        rejects_unknown_predicate_call,
        rejects_same_allocation_with_non_pointer_arguments,
        rejects_redefinition_of_same_allocation,
        rejects_predicate_call_with_wrong_arity,
    ],
    logical_tactics_batch_08: [
        heap_dependent_ensures_still_owes_its_loads,
        call_site_owes_the_definedness_of_a_heap_dependent_precondition,
        unfolds_predicate_requirement_to_prove_consequence,
        unfolds_predicate_goal_to_prove_compare_swap_sorted,
    ],
    logical_tactics_batch_09: [
        verifies_click_proposition_logic,
        single_solve_call_and_block_have_the_same_frontier_semantics,
        every_claim_proof_form_retains_expandable_evidence,
    ],
    logical_tactics_batch_10: [
        mid_execution_witness_solve_have_expands_to_a_simple_certificate,
        mid_execution_choose_witness_solve_retains_the_checked_proof_path,
        explicit_mid_execution_witness_certificate_checks_and_expands,
        fixed_state_witness_retains_a_structural_surface_goal_for_solve,
    ],
    logical_tactics_batch_11: [
        mid_execution_proof_if_have_expands_to_a_simple_certificate,
        outcome_instantiate_uses_the_checked_proof_path,
        instantiate_does_not_discharge_guards_from_ambient_facts,
        constant_bound_weakenings_lower_to_named_theorem_chains,
    ],
    logical_tactics_batch_12: [
        cases_eliminates_a_disjunctive_premise,
        cases_refuses_alternatives_that_do_not_cover_the_premise,
        cases_checks_each_branch_under_exactly_its_own_disjunct,
        pure_cases_certificate_uses_checked_proof_branches,
    ],
    logical_tactics_batch_13: [
        pure_if_certificate_uses_checked_proof_branches,
        pure_have_certificate_uses_checked_proof_scope,
        pure_unfold_then_solve_retains_the_checked_proof_path,
        smart_pure_have_theorem_search_retains_the_checked_scope_body_directly,
    ],
    logical_tactics_batch_14: [
        smart_fixed_state_nested_have_theorem_search_retains_checked_scopes,
        leading_logical_have_decomposition_stays_on_one_proof,
        leading_universal_have_scopes_stay_on_one_proof,
    ],
    logical_tactics_batch_15: [
        grouped_top_level_existential_operations_verify_without_fallback,
        smart_pure_if_retains_checked_arm_proofs_directly,
        smart_pure_cases_retains_checked_arm_proofs_directly,
        fixed_state_have_cases_certificate_uses_checked_proof_branches,
    ],
    logical_tactics_batch_16: [
        smart_fixed_state_have_if_retains_checked_arm_proofs_directly,
        leading_universal_contradiction_scope_stays_on_proof,
        enumerate_closes_a_constant_bounded_universal_goal,
        enumerate_requires_each_in_range_instance_as_an_available_fact,
    ],
    logical_tactics_batch_17: [
        enumerate_requires_a_constant_bounded_universal_goal,
        disjunctive_premise_solve_expands_to_a_replayable_certificate,
        pure_rewrite_rejects_an_int32_equality_that_is_not_available,
    ],
    logical_tactics_batch_18: [
        branching_pure_disjunction_lowers_to_left_right_certificate,
        known_rejects_a_disjunction_neither_side_of_which_is_a_fact,
        smart_nonstrict_then_strict_transitivity_closes_a_pure_goal,
        apply_le_lt_transitive_requires_its_nonstrict_leg_listed,
    ],
    logical_tactics_batch_19: [
        smart_rewrite_folds_substituted_constants_to_a_strict_constant_bound,
        apply_lt_le_transitive_rejects_a_false_constant_leg,
        apply_predecessor_upper_bound_closes_from_both_listed_legs,
    ],
    logical_tactics_batch_20: [
        apply_predecessor_upper_bound_rejects_a_false_nonnegative_leg,
        three_arm_cases_verifies_and_expands,
        reordered_cases_check_bodies_under_their_written_assumptions,
    ],
    logical_tactics_batch_21: [
        parses_outcomes_arms_in_either_order,
        pure_machine_witness_instantiates_supported_c_binders,
        pure_machine_witness_rejects_wrong_types_with_binder_and_types,
        pure_machine_witness_preserves_lexical_bindings_and_pointer_types,
    ],
    logical_tactics_batch_22: [
        pure_machine_witness_rejects_different_widths_and_signedness,
        pure_witness_aliases_preserve_outer_binding_and_do_not_prove_false_bodies,
        pure_witness_declaration_aliases_keep_literal_types_and_source_scope,
    ],
    logical_tactics_batch_23: [
        terminal_if_tactics_keep_their_call_bindings_in_their_own_arms,
        terminal_if_tactics_refuse_sibling_bindings_and_false_results,
        terminal_if_tactics_keep_claim_local_existential_witnesses,
    ],
}

#[test]
fn solve_trivial_disjuncts_expand_and_replay() {
    check_trivial_disjuncts_expand_and_replay(&["true or n == 1u64", "n == 1u64 or n + 0u64 == n"]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn solve_nested_trivial_disjuncts_expand_and_replay() {
    check_trivial_disjuncts_expand_and_replay(&[
        "n == 1u64 or (n == 2u64 or true)",
        "n == 1u64 implies (n == 2u64 or n == 1u64)",
    ]);
}

fn check_trivial_disjuncts_expand_and_replay(goals: &[&str]) {
    for goal in goals {
        let source = format!("theorem trivial(n: uint64) {{ ensures {goal} by close(); }}");
        // Selected expansion verifies the source before producing its certificate.
        let position = crate::surface::expansion::position_at_offset(
            &source,
            source.find("close();").unwrap(),
        );
        let expanded = expand_c_tactic_source_at(&source, &[], position.line, position.column)
            .expect("the direct disjunct has an explicit proof");
        assert!(!expanded.contains("solve();"), "{expanded}");
        crate::surface::proof::without_implicit_solve(|| verify_c_sources(&expanded, &[]))
            .expect("the disjunct certificate cold-replays");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn solve_trivial_disjuncts_reject_false_goals() {
    for goal in [
        "false or n == 1u64",
        "n == 1u64 or false",
        "(n == 1u64 implies false) or n == 2u64",
    ] {
        let source = format!("theorem invalid(n: uint64) {{ ensures {goal} by close(); }}");
        verify_c_sources(&source, &[]).expect_err("neither disjunct holds for every n");
    }
}

#[test]
fn local_predicate_unfold_opens_only_the_selected_application() {
    let source = r#"
        predicate positive(x: int32) { x > 0 }
        theorem selected() {
            requires positive(1);
            ensures 1 > 0 by { reveal(positive(1)); close(); }
        }
        theorem goal(x: int32) {
            requires x > 0;
            ensures positive(x) by { reveal(positive(x)); close(); }
        }
    "#;
    without_implicit_solve(|| verify_click_theorems(source)).unwrap();
    let not_a_mode = r#"
        predicate positive(x: int32) { x > 0 }
        theorem later() {
            ensures true by {
                reveal(positive(1));
                have positive(2) by { close(); }
                close();
            }
        }
    "#;
    crate::surface::without_proof_search(|| {
        verify_click_theorems(not_a_mode).map_err(|error| error.report())
    })
    .expect_err("unfolding one application must leave the other application opaque");
}

#[test]
fn local_predicate_unfold_is_one_layer_and_keeps_other_applications_opaque() {
    let source = r#"
        predicate positive(x: int32) { x > 0 }
        predicate wrapped(x: int32) { positive(x) }
        theorem selected(x: int32) {
            requires wrapped(x);
            ensures x > 0 by {
                reveal((wrapped(x)));
                reveal(positive(x));
                close();
            }
        }
    "#;
    verify_c_sources(source, &[]).expect("two local layers should expose the consequence");
    let one_layer = source.replace("reveal(positive(x));", "");
    assert!(verify_c_sources(&one_layer, &[]).is_err());
    let other_application = source.replace("reveal((wrapped(x)))", "reveal(wrapped(1))");
    assert!(verify_c_sources(&other_application, &[]).is_err());
    assert!(parse(&source.replace("reveal((wrapped(x)))", "unfold(wrapped)")).is_err());
}

#[test]
fn reveal_in_a_universal_proof_uses_an_introduced_argument() {
    let source = r#"
        predicate positive(x: int32) { x > 0 }
        theorem selected() {
            requires forall (k: int32) { k > 0 };
            ensures forall (x: int32) { positive(x) } by {
                intro() {
                    instantiate(forall (k: int32) { k > 0 }, x);
                    reveal(positive(x));
                    close();
                }
            }
        }
    "#;
    without_implicit_solve(|| verify_click_theorems(source))
        .expect("reveal accepts the predicate applied to the introduced value");
}

#[test]
fn reveal_rejects_quantified_targets() {
    for target in [
        "forall (x: int32) { x == 1 implies positive(x) }",
        "exists (x: int32) { positive(x) }",
        "(0..4).all(|x| { positive(x) })",
        "(0..4).any(|x| { positive(x) })",
    ] {
        let source = format!(
            "predicate positive(x: int32) {{ x > 0 }}
             theorem selected() {{ ensures true by {{ reveal({target}); close(); }} }}"
        );
        let error = parse(&source).expect_err("reveal must reject a quantified target");
        assert!(
            error
                .message()
                .contains("reveal requires one defined function or predicate application"),
            "{target}: {error}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn local_predicate_unfold_selects_an_explicit_snapshot_and_expands() {
    let source = r#"
        verifying "identity.c";
        predicate positive(x: int32) { x > 0 }
        int32 identity(int32 x) {
            requires positive(x);
            ensures x > 0 by {
                step_until(function.exit);
                reveal(at(function.entry, positive(x)));
                close();
            }
        }
    "#;
    let c = "int32 identity(int32 x) { return x; }";
    verify_c_sources(source, &[("identity.c", c)]).expect("the selected entry fact should open");
    let expanded = expand_c_claim_source(
        source,
        &[("identity.c", c)],
        "identity",
        ContractProofClaim::Ensure(0),
    )
    .expect("the local unfold should expand");
    verify_c_sources(&expanded, &[("identity.c", c)])
        .expect("explicit local expansion should reverify");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn local_predicate_unfold_keeps_heap_snapshots_distinct() {
    let source = r#"
        verifying "overwrite.c";
        predicate zero(p: int32[]) { p[0] == 0 }
        void overwrite(int32* p) {
            owns p[0..1];
            requires zero(p);
            ensures zero(p) by {
                step_until(function.exit);
                reveal(at(function.entry, zero(p)));
                reveal(zero(p));
                close();
            }
        }
    "#;
    let error = verify_c_sources(
        source,
        &[("overwrite.c", "void overwrite(int32* p) { p[0] = 1; }")],
    )
    .expect_err("an entry definition must not prove a predicate over changed memory");
    assert!(error.message().contains("close()"), "{error}");
}

#[test]
fn local_predicate_unfold_preserves_proposition_values() {
    let source = r#"
        predicate positive(x: int32) { x > 0 }
        theorem selected(x: int32) {
            requires x > 0;
            ensures prop { positive(x) and x == x } by {
                reveal(positive(x));
                close();
            }
            ensures prop { prop { positive(x) } and true } by {
                reveal(positive(x));
                close();
            }
        }
    "#;
    without_implicit_solve(|| verify_click_theorems(source))
        .expect("a proposition value retains the selected definition operation");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn apply_fact_checks_source_and_antecedents() {
    let source = r#"
        theorem demo(x: int32, y: int32) {
            requires x > 0;
            requires x > 0 implies y > 0;
            ensures y > 0 by {
                apply(x > 0 implies y > 0);
            }
        }
    "#;
    verify_click_theorems(source).expect("explicit modus ponens");
    for (invalid, reason) in [
        (
            source.replace("requires x > 0 implies y > 0;", ""),
            "source implication",
        ),
        (source.replace("requires x > 0;", ""), "antecedent"),
        (
            source.replace(
                "apply(x > 0 implies y > 0);",
                "apply(x > 0 implies y > 0) using { x > 0; };",
            ),
            "implication application takes no `using` list",
        ),
        (
            source.replace("apply(x > 0 implies y > 0)", "apply(x > 0)"),
            "requires an implication",
        ),
        (source.replace("ensures y > 0", "ensures y < 0"), ""),
    ] {
        let error = verify_click_theorems(&invalid).expect_err("invalid application must fail");
        assert!(error.message().contains(reason), "{reason}: {error}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn apply_fact_is_available_at_execution_frontiers_and_outcomes() {
    let c = "int32 identity(int32 x) { return x; }";
    let template = r#"
        verifying "identity.c";
        int32 identity(int32 x) {
            requires x > 1;
            requires x > 0 implies x != 0;
            ensures result != 0;
        } by {
            APPLICATION
        }
    "#;
    for application in [
        "apply(x > 0 implies x != 0); step();",
        "have h: x > 0 implies x != 0 by close(); apply(h); step();",
        "have x > 0; apply(x > 0 implies x != 0); step();",
        "step(); apply(x > 0 implies x != 0);",
        "step(); have x > 0; apply(x > 0 implies x != 0);",
    ] {
        let source = template.replace("APPLICATION", application);
        verify_c_sources(&source, &[("identity.c", c)])
            .unwrap_or_else(|error| panic!("{application}: {error}"));
    }
}

#[test]
fn reveal_preserves_the_array_argument_point_through_let_aliases() {
    let files = [("g.c", "void g(int32 a[], int32 n) { a[0] = 1; }")];
    let source = r#"
        verifying "g.c";
        function f0(p: int32[]) -> Integer {
            let q = p;
            to_integer(q[0])
        }
        void g(int32 a[], int32 n) {
            requires 0 < n;
            requires a[0] == 5;
            owns a[0..n];
        } by {
            step();
            reveal(f0(old(a)));
            have f0(old(a)) == 1;
            step_until(function.exit);
        }
    "#;
    let error =
        verify_c_sources(source, &files).expect_err("the store cannot change the entry array");
    assert!(error.message().contains("close()"), "{error}");

    let valid = source.replace("have f0(old(a)) == 1;", "have f0(old(a)) == 5;");
    verify_c_sources(&valid, &files).expect("the alias reads the entry value");
    let chained = valid
        .replace("let q = p;", "let r = p; let q = r;")
        .replace(
            "step_until(function.exit);",
            "reveal(f0(a)); have f0(a) == 1; step_until(function.exit);",
        );
    verify_c_sources(&chained, &files).expect("alias chains distinguish both program points");
}
