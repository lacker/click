use super::mixed_width_tests::native_integer;
use super::*;
use crate::kernel::VerificationSession;

const FORMATS: [MachineIntegerType; 8] = [
    MachineIntegerType::Int8,
    MachineIntegerType::UInt8,
    MachineIntegerType::Int16,
    MachineIntegerType::UInt16,
    MachineIntegerType::Int32,
    MachineIntegerType::UInt32,
    MachineIntegerType::Int64,
    MachineIntegerType::UInt64,
];
const OPS: [MachineBinaryOp; 2] = [MachineBinaryOp::ShiftLeft, MachineBinaryOp::ShiftRight];
fn input(format: MachineIntegerType, value: &OldMachineTerm, shared: bool) -> SpecValue {
    if shared {
        KernelTerm::retained_machine_operand(format, MachineOperandView::Old(value)).into()
    } else {
        format.value_from_term(value.clone()).into()
    }
}

// Compare the guards as mathematical relations, folding polarity and native
// machine comparisons while materializing operands only in this oracle.
fn native_domain(value: &Proposition) -> Proposition {
    use crate::kernel::IntegerComparisonOperator as Op;
    match value {
        Proposition::And(a, b) => {
            Proposition::And(Box::new(native_domain(a)), Box::new(native_domain(b)))
        }
        Proposition::ConditionIs(condition, truth)
            if condition.producer_view().comparison().is_some() =>
        {
            let lifted = crate::kernel::machine_integer::comparison::comparison_field_view(
                condition.producer_view(),
                *truth,
            )
            .unwrap()
            .integer_proposition();
            native_domain(&lifted)
        }
        comparison if let Some((op, [a, b], truth)) = comparison.written_integer_comparison() => {
            let (a, b, less) = match op {
                Op::LessThan => (a, b, true),
                Op::GreaterThan => (b, a, true),
                Op::LessEqual => (a, b, false),
                Op::GreaterEqual => (b, a, false),
                _ => return value.clone(),
            };
            let negated = !truth;
            let (a, b) = (native_integer(&a), native_integer(&b));
            let (a, b, less) = if negated { (b, a, !less) } else { (a, b, less) };
            Proposition::condition_is(
                if less {
                    crate::kernel::IntegerComparisonOperator::LessThan.condition(a, b)
                } else {
                    crate::kernel::IntegerComparisonOperator::LessEqual.condition(a, b)
                },
                true,
            )
        }
        _ => value.clone(),
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn program_shifts_match_native_terms_and_independently_typed_count_domains() {
    check_shift_parity(false);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.5s in the parallel gate"]
fn rust_shifts_match_native_terms_and_original_width_count_domains() {
    check_shift_parity(true);
}

fn check_shift_parity(rust: bool) {
    let _session = VerificationSession::enter();
    let mut execution = ExecutionBudget::new();
    let budget = SpecEvaluation::logical(&mut execution);
    for a in FORMATS {
        for b in FORMATS {
            let mut counts = vec![
                OldMachineTerm::Variable(Variable(995471)),
                OldMachineTerm::opaque_conversion(
                    "shift_count",
                    OldMachineTerm::Variable(Variable(995472)),
                ),
            ];
            for n in [-1i64, 0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 1 << 32] {
                if let Some(word) =
                    crate::kernel::machine_integer::range::constant_word(b, &n.into())
                {
                    counts.push(word);
                }
            }
            let (low, high) = a.format().bounds();
            let mut operands = vec![
                OldMachineTerm::Variable(Variable(995473)),
                OldMachineTerm::opaque_conversion(
                    "shift_value",
                    OldMachineTerm::Variable(Variable(995474)),
                ),
            ];
            for n in [low, high, 0.into(), 1.into()] {
                operands.push(crate::kernel::machine_integer::range::constant_word(a, &n).unwrap());
            }
            for op in OPS {
                for left in &operands {
                    for right in &counts {
                        let mut expected = if rust {
                            crate::kernel::eval::apply_spec_rust_shift(
                                op,
                                &a.value_from_term(left.clone()),
                                &b.value_from_term(right.clone()),
                                &ExecutionFacts::default(),
                                &[],
                            )
                        } else {
                            crate::kernel::eval::apply_spec_machine_arithmetic(
                                op,
                                SpecDivision::Total,
                                &a.value_from_term(left.clone()),
                                &b.value_from_term(right.clone()),
                                &ExecutionFacts::default(),
                                &[],
                            )
                        }
                        .unwrap();
                        for o in &mut expected.obligations {
                            o.proposition = native_domain(o.proposition());
                        }
                        let ExpressionOutcome::Value(expected_value) = expected.outcome else {
                            panic!()
                        };
                        for (l, r) in [(false, false), (true, false), (false, true), (true, true)] {
                            let left = input(a, left, l);
                            let right = input(b, right, r);
                            let exports = KernelTermExport::machine_export_count();
                            let mut result = if rust {
                                shifts::rust(op, &left, &right)
                            } else {
                                apply_values(Some(op), &left, &right, &budget)
                            }
                            .unwrap();
                            assert_eq!(KernelTermExport::machine_export_count(), exports);
                            let (crate::kernel::integer_c_value!(expected_word)) = &expected_value
                            else {
                                panic!()
                            };
                            let result_format = MachineIntegerType::from_program_type(
                                expected_value.program_type(),
                            )
                            .unwrap();
                            if let Some(imported) = KernelTermImport::default()
                                .machine_arithmetic(result_format, expected_word)
                            {
                                assert_eq!(
                                    result.value, imported,
                                    "native shared identity {a:?}/{b:?} {op:?}"
                                );
                            }
                            assert_eq!(
                                SpecValue::Shared(result.value).into_native(),
                                expected_value,
                                "{a:?}/{b:?} {op:?}"
                            );
                            for o in &mut result.obligations {
                                o.proposition = native_domain(o.proposition());
                            }
                            assert_eq!(
                                result.obligations, expected.obligations,
                                "domain {a:?}/{b:?} {op:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn program_shift_evaluator_retains_wide_count_refusals() {
    for op in OPS {
        let left = Box::new(SpecExpression::Value(ProgramValue::Int32(
            OldMachineTerm::Variable(Variable(995475)),
        )));
        let right = Box::new(SpecExpression::Value(ProgramValue::UInt64(
            OldMachineTerm::uint64_constant(1 << 32),
        )));
        let expression = if op == MachineBinaryOp::ShiftLeft {
            SpecExpression::ShiftLeft(left, right)
        } else {
            SpecExpression::ShiftRight(left, right)
        };
        let normalize = |mut paths: Vec<SpecExpressionPath>| {
            for path in &mut paths {
                for o in &mut path.obligations {
                    o.proposition = native_domain(o.proposition());
                }
            }
            paths
        };
        assert_eq!(
            normalize(evaluate(&expression, false)),
            normalize(evaluate(&expression, true))
        );
        let mut execution = ExecutionBudget::new();
        let budget = SpecEvaluation::logical(&mut execution);
        let result = apply_values(
            Some(op),
            &ProgramValue::Int32(OldMachineTerm::constant(1)).into(),
            &ProgramValue::UInt64(OldMachineTerm::uint64_constant(1 << 32)).into(),
            &budget,
        )
        .unwrap();
        assert!(
            result
                .obligations
                .iter()
                .any(|o| !PureFactContext::new().proves_exact(o.proposition()))
        );
    }
}

#[test]
fn rust_shift_evaluator_retains_narrow_result_and_count_refusals() {
    for format in FORMATS {
        for op in OPS {
            let leaf = SpecExpression::Value(
                format.value_from_term(OldMachineTerm::Variable(Variable(995490))),
            );
            let count = || {
                Box::new(SpecExpression::Value(ProgramValue::UInt64(
                    OldMachineTerm::uint64_constant(1),
                )))
            };
            let shift = |value| {
                if op == MachineBinaryOp::ShiftLeft {
                    SpecExpression::RustShiftLeft(Box::new(value), count())
                } else {
                    SpecExpression::RustShiftRight(Box::new(value), count())
                }
            };
            let expression = shift(shift(leaf));
            let _session = VerificationSession::enter();
            let mut execution = ExecutionBudget::new();
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope::unbound(&ExecutionState::new(), None),
                &expression,
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut execution),
            )
            .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(paths.len(), 1);
            assert!(matches!(paths[0].value, SpecValue::Shared(_)));
            assert_eq!(paths[0].value.program_type(), format.program_type());
            assert_eq!(native_results(paths), evaluate(&expression, true));
            let value = format
                .value_from_term(OldMachineTerm::Variable(Variable(995491)))
                .into();
            let count = ProgramValue::UInt64(OldMachineTerm::uint64_constant(u64::from(
                format.format().bits(),
            )))
            .into();
            let result = shifts::rust(op, &value, &count).unwrap();
            assert!(
                result
                    .obligations
                    .iter()
                    .any(|o| !PureFactContext::new().proves_exact(o.proposition()))
            );
        }
    }
    let wide = ProgramValue::Int128(OldMachineTerm::Variable(Variable(995492))).into();
    let word = ProgramValue::Int32(OldMachineTerm::constant(1)).into();
    assert!(shifts::rust(MachineBinaryOp::ShiftLeft, &wide, &word).is_none());
    assert!(shifts::rust(MachineBinaryOp::ShiftLeft, &word, &wide).is_none());
}

mod scaling_tests {
    include!("../../../scaling_tests/kernel/spec/shared_machine_shifts.rs");
}
