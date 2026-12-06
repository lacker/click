use super::algebraic_tests::{model_type, variable};
use super::*;
use crate::kernel::{IntegerTerm as I, MachineIntegerType as M, SharedIntegerTerm};

fn cached(model: &AlgebraicTerm) -> I {
    I::from_machine(
        M::Int32,
        OldMachineTerm::ClickFunctionApplication {
            name: "cached".into(),
            arguments: vec![PureFunctionArgument::algebraic(model.clone())],
        },
    )
    .unwrap()
}
fn count(model: &AlgebraicTerm) -> I {
    I::add(I::constant_i64(1), cached(model))
}
fn eq(a: I, b: I) -> Proposition {
    Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.condition(a, b),
        true,
    )
}
fn alias(a: &AlgebraicTerm, b: &AlgebraicTerm) -> Proposition {
    Proposition::Equal(
        Term::Algebraic(a.clone().into()),
        Term::Algebraic(b.clone().into()),
    )
}

#[test]
fn integer_count_facts_follow_early_and_late_model_aliases() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type(
        "IntegerModel",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let a = variable(&ty, 920_101);
    let b = variable(&ty, 920_102);
    let same = alias(&a, &b);
    let total = I::Variable(Variable(920_103));
    let premise = eq(total.clone(), count(&a));
    let goal = eq(total, count(&b));
    for early in [false, true] {
        let mut context = PureFactContext::new();
        if early {
            context = context.assume_proposition(same.clone());
            assert!(!context.contains_known(&goal));
        }
        context = context.assume_proposition(premise.clone());
        if !early {
            assert!(!context.contains_known(&goal));
            context = context.assume_proposition(same.clone());
        }
        assert!(context.contains_known(&goal));
    }
}

fn operations(x: &SharedIntegerTerm) -> Vec<I> {
    let two: SharedIntegerTerm = I::constant_i64(2).into();
    vec![
        I::Negate(x.clone()),
        I::Add(x.clone(), two.clone()),
        I::Subtract(x.clone(), two.clone()),
        I::Multiply(x.clone(), two.clone()),
        I::TruncatingQuotient(x.clone(), two.clone()),
        I::TruncatingRemainder(x.clone(), two),
    ]
}

#[test]
fn integer_value_aliases_reach_operations_calls_and_input_checkpoints() {
    let _session = crate::kernel::VerificationSession::enter();
    let x: SharedIntegerTerm = I::Variable(Variable(920_111)).into();
    let y: SharedIntegerTerm = I::Variable(Variable(920_112)).into();
    let mut graph = EqualityGraph::default();
    for (a, b) in operations(&x).iter().zip(operations(&y).iter()) {
        assert!(!graph.are_integer_equal(a, b));
    }
    let sibling = graph.clone();
    let mut checkpoint = graph.input_root();
    graph.add_integer_comparison(Op::Equal, [&x, &y], true);
    assert!(checkpoint.append_inputs_from(&graph));
    let call = |value: I| {
        I::PureFunctionApplication(SharedPureApplication::intern(
            "integer_call".into(),
            vec![PureFunctionArgument::Integer(value.into())],
        ))
    };
    for (a, b) in operations(&x).into_iter().zip(operations(&y)) {
        assert!(graph.are_integer_equal(&a, &b));
        assert!(graph.are_integer_equal(&call(a.clone()), &call(b.clone())));
        assert!(checkpoint.are_integer_equal(&a, &b));
        assert!(!sibling.are_integer_equal(&a, &b));
    }
    assert!(!graph.are_integer_equal(&operations(&x)[0], &operations(&x)[1]));
}

#[test]
fn integer_order_truth_follows_aliases_without_merging_unrelated_true_facts() {
    let _session = crate::kernel::VerificationSession::enter();
    let x: SharedIntegerTerm = I::Variable(Variable(920_121)).into();
    let y: SharedIntegerTerm = I::Variable(Variable(920_122)).into();
    let endpoint = I::constant_i64(5).into();
    for op in [
        Op::Equal,
        Op::NotEqual,
        Op::LessThan,
        Op::LessEqual,
        Op::GreaterThan,
        Op::GreaterEqual,
    ] {
        for value in [true, false] {
            let mut graph = EqualityGraph::default();
            graph.add_integer_comparison(op, [&x, &endpoint], value);
            assert!(!graph.knows_integer_comparison(op, [&y, &endpoint], value));
            graph.add_integer_equality(&x, &y);
            assert!(graph.knows_integer_comparison(op, [&y, &endpoint], value));
            assert!(!graph.knows_integer_comparison(op, [&y, &endpoint], !value));
            assert!(!graph.are_integer_equal(&I::constant_i64(5), &I::constant_i64(6)));
        }
    }
}

#[test]
fn integer_observations_keep_machine_types_and_read_states() {
    let _session = crate::kernel::VerificationSession::enter();
    let bits = OldMachineTerm::var(Variable(920_131));
    let signed = I::from_machine(M::Int32, bits.clone()).unwrap();
    let unsigned = I::from_machine(M::UInt32, bits).unwrap();
    let graph = EqualityGraph::default();
    assert!(!graph.are_integer_equal(&signed, &unsigned));
    let p = Address::symbolic(Variable(920_132));
    let before = intern_memory(
        SymbolicMemory::new().store(p.clone(), ProgramValue::Int32(OldMachineTerm::constant(7))),
    );
    let after = intern_memory(
        before
            .memory()
            .clone()
            .store(p.clone(), ProgramValue::Int32(OldMachineTerm::constant(9))),
    );
    let read = |memory| {
        I::from_machine(
            M::Int32,
            OldMachineTerm::read_named(memory, Box::new(p.clone()), LoadKind::Int32),
        )
        .unwrap()
    };
    assert!(!graph.are_integer_equal(
        &read(ProgramPoint::at(&before)),
        &read(ProgramPoint::at(&after))
    ));
}

#[test]
fn graph_admits_shared_order_and_overflow_without_exporting_their_operands() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, OverflowOperation,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = M::Int32;
    let [a, b] = [986010, 986011]
        .map(|id| KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(id)));
    let term = KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Multiply, [a, b.clone()]);
    let operands = [term, b];
    let order = KernelTerm::boolean_comparison_raw(ty, CompareRelation::LessThan, operands.clone());
    let overflow = KernelTerm::boolean_overflow_raw(ty, OverflowOperation::Add, operands.clone());
    let views = operands.each_ref().map(MachineOperandView::Shared);
    let before = KernelTermExport::machine_export_count();
    for truth in [true, false] {
        let mut graph = EqualityGraph::default();
        for root in [&order, &overflow] {
            let field = StoredConditionTerm::from_root(root.clone()).unwrap();
            assert!(graph.add_condition(&field, truth));
        }
        assert!(graph.knows_machine_comparison(ty, CompareRelation::LessThan, views, truth));
        assert!(!graph.knows_machine_comparison(ty, CompareRelation::LessThan, views, !truth));
        assert!(graph.knows_int32_add_overflow_views(views, truth));
        assert!(!graph.knows_int32_add_overflow_views(views, !truth));
    }
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

fn check_nested_word_call_predicate(
    store: impl Fn([MachineOperandView<'_>; 2]) -> StoredConditionTerm,
    knows: impl Fn(&EqualityGraph, [MachineOperandView<'_>; 2], bool) -> bool,
) {
    use crate::kernel::{KernelTerm, KernelTermExport, WrittenWordSlot};

    let _session = crate::kernel::VerificationSession::enter();
    let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
    let point = state.program_point();
    let address = Address::symbolic(Variable(997_721));
    let kind = LoadKind::Int32;
    let sibling = OldMachineTerm::uint32_constant(7);
    let call = |name: &str, arguments| OldMachineTerm::PureFunctionApplication {
        name: name.into(),
        arguments,
    };
    let outer = |point: ProgramPoint, sibling: OldMachineTerm, reverse: bool| {
        let read = OldMachineTerm::read_named(point, address.clone(), kind);
        let mut slots = vec![call("inner_word", vec![read]), sibling];
        if reverse {
            slots.reverse();
        }
        call("outer_word", slots)
    };
    let exact = outer(point.clone().for_exact_read(), sibling.clone(), false);
    let indexed = outer(
        point.clone().for_indexed_cell_read(),
        sibling.clone(),
        false,
    );
    let reversed = outer(point.clone().for_indexed_cell_read(), sibling.clone(), true);
    // The same numeric argument has different explicit written carriers.
    let alternate = outer(
        point.clone().for_indexed_cell_read(),
        OldMachineTerm::constant(7),
        false,
    );
    assert_eq!(exact, indexed);
    assert_ne!(indexed, alternate);
    let endpoint = OldMachineTerm::constant(93);
    let retained = KernelTerm::owned_written_machine_operand(M::Int32, indexed.clone());
    let retained_reversed = KernelTerm::owned_written_machine_operand(M::Int32, reversed.clone());
    let retained_alternate = KernelTerm::owned_written_machine_operand(M::Int32, alternate.clone());
    let retained_endpoint = KernelTerm::int32_literal(93);
    let admitted = store([&exact, &endpoint].map(MachineOperandView::Old));
    let citation = store([&retained, &retained_endpoint].map(MachineOperandView::Shared));
    assert_eq!(citation, admitted);
    let mut parent = EqualityGraph::default();
    // Give the parent an unrelated fact of the same kind and truth so the
    // cold negative tests must inspect its actual numeric classes.
    let other = call("unrelated_word", vec![]);
    assert!(parent.add_condition(
        &store([&other, &endpoint].map(MachineOperandView::Old)),
        true
    ));
    let mut branch = parent.clone();
    let mut sibling_branch = parent.clone();
    assert!(branch.add_condition(&admitted, true));
    assert!(sibling_branch.add_condition(
        &store([&alternate, &endpoint].map(MachineOperandView::Old)),
        true
    ));

    // Compare to the legacy native query in a different graph snapshot.
    let hot = branch.clone();
    let parent_hot = parent.clone();
    let sibling_hot = sibling_branch.clone();
    let native = [&indexed, &endpoint].map(MachineOperandView::Old);
    let expected = [
        knows(&hot, native, true),
        knows(&hot, native, false),
        knows(&hot, [native[1], native[0]], true),
        knows(
            &hot,
            [&reversed, &endpoint].map(MachineOperandView::Old),
            true,
        ),
        knows(
            &hot,
            [&alternate, &endpoint].map(MachineOperandView::Old),
            true,
        ),
        knows(&parent_hot, native, true),
        knows(&sibling_hot, native, true),
    ];
    assert_eq!(expected, [true, false, false, false, false, false, false]);

    let exports = KernelTermExport::machine_export_count();
    let node_count = |graph: &EqualityGraph| graph.state.lock().unwrap().terms.node_count();
    let counts = [&branch, &parent, &sibling_branch].map(node_count);
    let (operator, views) = citation.producer_view().machine_predicate().unwrap();
    assert!(matches!(views[0], MachineOperandView::Shared(root) if root.id() == retained.id()));
    assert!(
        matches!(views[1], MachineOperandView::Shared(root) if root.id() == retained_endpoint.id())
    );
    assert_eq!(
        [
            knows(&branch, views, true),
            knows(&branch, views, false),
            knows(&branch, [views[1], views[0]], true),
            knows(
                &branch,
                [&retained_reversed, &retained_endpoint].map(MachineOperandView::Shared),
                true
            ),
            knows(
                &branch,
                [&retained_alternate, &retained_endpoint].map(MachineOperandView::Shared),
                true
            ),
            knows(&parent, views, true),
            knows(&sibling_branch, views, true),
        ],
        expected,
    );
    if matches!(operator, BitvectorComparisonOp::Compare(..)) {
        use crate::kernel::proof::term_rewrite::TermRewrite;

        // Exercise the actual cited comparison consumer with the ambient
        // branch separate from the graph that contains the selected evidence.
        let facts = std::collections::HashMap::new();
        let result = TermRewrite::for_cited_conditions_with_graph(&facts, &branch, &parent)
            .rewrite_written_field(&citation);
        assert_eq!(result.producer_view().constant(), Some(true));
    }
    assert_eq!([&branch, &parent, &sibling_branch].map(node_count), counts);
    let (_, slots) = views[0].word_call().unwrap();
    let Some(WrittenWordSlot::Call(inner)) = slots.retained_word_slot(0) else {
        panic!("expected the original unsized child");
    };
    assert!(matches!(
        slots.nested_call(0),
        Some((None, "inner_word", _))
    ));
    assert_eq!(slots.argument(1).unwrap().0, Some(M::UInt32));
    assert_eq!(
        slots.get(1).unwrap().written_literal_bits(),
        Some((M::UInt32, 7))
    );
    let [WrittenWordSlot::Read(read, output)] = inner.parts().1 else {
        panic!("expected the selected child read");
    };
    let (selected, cell, selected_kind) = read.written_read_parts();
    assert!(!selected.is_exact_read());
    let indexed_point = point.clone().for_indexed_cell_read();
    let exact_point = point.for_exact_read();
    assert!(selected.written_read_key() == indexed_point.written_read_key());
    assert!(selected.written_read_key() != exact_point.written_read_key());
    assert_eq!((cell, selected_kind), (&address, kind));
    assert!(output.get().is_none());
    assert!(!inner.has_native_output());
    assert!(!retained.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    // A late numeric equality can make the alternate spelling provable only
    // in the branch where that equality was admitted.
    assert!(branch.add_int32_equality(&exact, &alternate));
    let alternate_views = [&retained_alternate, &retained_endpoint].map(MachineOperandView::Shared);
    let exports = KernelTermExport::machine_export_count();
    assert!(knows(&branch, alternate_views, true));
    assert!(!knows(&parent, alternate_views, true));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn nested_word_call_order_reads_existing_numeric_classes_cold() {
    check_nested_word_call_predicate(
        |operands| {
            StoredConditionTerm::written_machine_comparison(
                M::Int32,
                CompareRelation::LessThan,
                operands,
            )
        },
        |graph, operands, truth| {
            graph.knows_machine_comparison(M::Int32, CompareRelation::LessThan, operands, truth)
        },
    );
}

#[test]
fn nested_word_call_overflow_reads_existing_numeric_classes_cold() {
    check_nested_word_call_predicate(
        |operands| {
            StoredConditionTerm::written_overflow(
                M::Int32,
                crate::kernel::OverflowOperation::Add,
                operands,
            )
        },
        EqualityGraph::knows_int32_add_overflow_views,
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/integer_tests.rs");
}

#[test]
fn literal_integer_identities_join_classes_without_rewriting_terms() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = I::var(Variable(929001));
    let y = I::var(Variable(929002));
    let zero: SharedIntegerTerm = I::constant_i64(0).into();
    let one: SharedIntegerTerm = I::constant_i64(1).into();
    let premise = eq(x.clone(), y.clone());
    let context = PureFactContext::new().assume_proposition(premise.clone());
    for operation in [
        I::Add(x.clone().into(), zero.clone()),
        I::Add(zero.clone(), x.clone().into()),
        I::Subtract(x.clone().into(), zero.clone()),
        I::Multiply(x.clone().into(), one.clone()),
        I::Multiply(one, x.clone().into()),
    ] {
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(operation.clone().into(), y.clone().into()),
            true,
        );
        assert!(context.contains_known(&goal));
        assert!(!PureFactContext::new().contains_known(&goal));
        assert_ne!(operation, x);
    }
    for operation in [
        I::Multiply(x.clone().into(), zero.clone()),
        I::Multiply(zero.clone(), x.into()),
    ] {
        assert!(context.contains_known(&Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.written(operation.into(), zero.clone()),
            true
        )));
    }
}

#[test]
fn fold_endpoint_congruence_keeps_the_bound_body_exact() {
    use crate::kernel::{IntegerRangeFoldIndex, MachineBinaryOp as Op};
    let _session = crate::kernel::VerificationSession::enter();
    let endpoint = OldMachineTerm::var(Variable(989_781));
    let predecessor = OldMachineTerm::logical_machine_binary(
        M::Int32,
        Op::Subtract,
        endpoint.clone(),
        OldMachineTerm::constant(1),
    );
    let restored = OldMachineTerm::logical_machine_binary(
        M::Int32,
        Op::Add,
        predecessor,
        OldMachineTerm::constant(1),
    );
    let body = I::Variable(Variable(989_782));
    let fold = |end: OldMachineTerm, body: I| I::RangeFold {
        index: IntegerRangeFoldIndex::Int32 {
            start: crate::kernel::SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0)),
            end: crate::kernel::SharedIntegerRangeEndpoint::intern(end),
        },
        initial: I::constant_i64(0).into(),
        accumulator: Variable(989_782),
        item: Variable(989_783),
        body: body.into(),
    };
    let graph = EqualityGraph::default();
    assert!(graph.are_int32_equal(&restored, &endpoint));
    assert!(graph.are_integer_equal(
        &fold(restored.clone(), body.clone()),
        &fold(endpoint.clone(), body.clone())
    ));
    assert!(!graph.are_integer_equal(&fold(restored, body), &fold(endpoint, I::constant_i64(1))));
}

#[test]
fn integer_residue_projection_matches_the_legacy_wrapped_consequences() {
    use crate::kernel::machine_integer::{
        Operation, modular::wrapped_equality_of_integer_equality,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let observe = |n| I::from_machine(M::Int32, OldMachineTerm::var(Variable(n))).unwrap();
    let (x, y, z) = (observe(982700), observe(982701), observe(982702));
    let mut expressions = vec![x.clone(), I::Negate(x.clone().into())];
    for op in Operation::ALL {
        for right in [I::constant_i64(0), I::constant_i64(1), y.clone()] {
            expressions.push(op.exact(x.clone(), right));
        }
    }
    expressions
        .push(Operation::Add.exact(x.clone(), Operation::Subtract.exact(y.clone(), x.clone())));
    expressions
        .push(Operation::Subtract.exact(Operation::Add.exact(x.clone(), y.clone()), x.clone()));
    for left in expressions {
        for right in [I::constant_i64(0), I::constant_i64(4294967296), z.clone()] {
            let condition = crate::kernel::IntegerComparisonOperator::Equal
                .written(left.clone().into(), right.clone().into());
            let Some(wrapped) =
                wrapped_equality_of_integer_equality(condition.producer_view(), true)
            else {
                continue;
            };
            let projected =
                crate::kernel::machine_integer::comparison::structural_boolean_comparison_view(
                    wrapped.producer_view(),
                )
                .expect("projected word equality");
            assert_eq!(projected.relation, CompareRelation::Equal);
            assert!(!projected.negated);
            let [a, b] = projected
                .operands
                .each_ref()
                .map(|side| side.operand_view());
            let mut graph = EqualityGraph::default();
            graph.add_integer_equality(&left.clone().into(), &right.clone().into());
            assert!(
                graph.are_int32_equal(a, b),
                "missing {wrapped:?} from {condition:?}"
            );
            let parent = graph.clone();
            graph.add_int32_equality(
                &OldMachineTerm::var(Variable(982702)),
                &OldMachineTerm::constant(7),
            );
            assert!(parent.are_int32_equal(a, b));
        }
    }
}

#[test]
fn integer_residue_consequence_needs_its_source() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(982703));
    let y = OldMachineTerm::var(Variable(982704));
    let source = eq(
        I::Subtract(
            I::from_machine(M::Int32, x.clone()).unwrap().into(),
            I::from_machine(M::Int32, y.clone()).unwrap().into(),
        ),
        I::constant_i64(0),
    );
    let goal = Proposition::condition_is(
        StoredConditionTerm::int32_equal(
            OldMachineTerm::subtract(x, y),
            OldMachineTerm::constant(0),
        ),
        true,
    );
    let context = PureFactContext::new().assume_proposition(source.clone());
    assert!(context.contains_known(&goal));
    assert!(!context.restricted_to_facts(&[], &[]).contains_known(&goal));
}

#[test]
fn constant_residue_projection_preserves_the_operation_alias_route() {
    use crate::kernel::machine_integer::{
        comparison::native_comparison_through_integer_operations,
        modular::wrapped_equality_of_integer_equality,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let x = I::from_machine(M::Int32, OldMachineTerm::var(Variable(982709))).unwrap();
    let exact = I::Subtract(x.clone().into(), x.into());
    let condition = crate::kernel::IntegerComparisonOperator::Equal
        .written(exact.into(), I::constant_i64(0).into());
    assert!(wrapped_equality_of_integer_equality(condition.producer_view(), true).is_none());
    let (native, truth, bounds) =
        native_comparison_through_integer_operations(condition.producer_view(), true)
            .expect("the old operation alias route");
    let mut context = PureFactContext::new();
    for bound in bounds {
        for premise in bound.stating_facts() {
            context = context.assume_proposition(premise);
        }
    }
    let context = context.assume_condition_field(condition, true);
    assert!(context.contains_known(&Proposition::condition_is(native, truth)));
}

#[test]
fn cited_mathematical_guards_share_native_and_retained_call_observations() {
    use crate::kernel::{KernelTerm, SharedMachineIntegerTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let call = |shared, name: &str| OldMachineTerm::ClickFunctionApplication {
        name: name.into(),
        arguments: vec![if shared {
            PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
                M::UInt64,
                OldMachineTerm::uint64_constant(7),
            ))
        } else {
            PureFunctionArgument::Value(ProgramValue::UInt64(OldMachineTerm::uint64_constant(7)))
        }],
    };
    let difference = |shared| {
        OldMachineTerm::written_binary(
            M::UInt64,
            crate::kernel::MachineBinaryOp::Subtract,
            call(shared, "guard_padded_length"),
            call(shared, "guard_decimal_length"),
        )
    };
    // The second shape exercises the shared graph's opaque If atom, whose
    // exact producer differs only in the pure-call argument representation.
    for conditional in [false, true] {
        let endpoint = |shared| {
            if conditional {
                OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(982798)),
                    then_term: Box::new(difference(shared)),
                    else_term: Box::new(OldMachineTerm::uint64_constant(2)),
                }
            } else {
                difference(shared)
            }
        };
        let native = I::from_machine(M::UInt64, endpoint(false)).unwrap();
        let retained = I::Machine(
            SharedMachineIntegerTerm::from_shared(
                M::UInt64,
                KernelTerm::retained_native_machine_operand(M::UInt64, &endpoint(true)),
            )
            .expect("shared arithmetic"),
        );
        let left = I::from_machine(M::UInt64, OldMachineTerm::var(Variable(982799))).unwrap();
        for truth in [false, true] {
            let left: SharedIntegerTerm = left.clone().into();
            let native: SharedIntegerTerm = native.clone().into();
            let retained: SharedIntegerTerm = retained.clone().into();
            let mut graph = EqualityGraph::default();
            graph.add_integer_comparison(Op::LessThan, [&left, &native], truth);
            assert!(graph.knows_integer_comparison(Op::LessThan, [&left, &retained], truth));
            assert!(!graph.knows_integer_comparison(Op::LessThan, [&left, &retained], !truth));
        }
    }
}

#[test]
fn narrow_call_bounds_preserve_retained_argument_observation_identity() {
    use crate::kernel::{KernelTerm, SharedMachineIntegerTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let length = |name: &str| OldMachineTerm::ClickFunctionApplication {
        name: name.into(),
        arguments: vec![PureFunctionArgument::Value(ProgramValue::UInt64(
            OldMachineTerm::var(Variable(982811)),
        ))],
    };
    let subtract = |left, right| {
        OldMachineTerm::written_binary(
            M::UInt64,
            crate::kernel::MachineBinaryOp::Subtract,
            left,
            right,
        )
    };
    let index = subtract(
        OldMachineTerm::var(Variable(982812)),
        subtract(length("padded_length"), length("decimal_length")),
    );
    let retained = SharedMachineIntegerTerm::from_shared(
        M::UInt64,
        KernelTerm::retained_native_machine_operand(M::UInt64, &index),
    )
    .expect("retained index");
    let observed = SharedMachineIntegerTerm::intern(M::UInt64, index);
    let bound = |index| {
        crate::kernel::StoredConditionTerm::machine_compare(
            M::UInt8,
            crate::kernel::CompareRelation::LessEqual,
            OldMachineTerm::literal_word(M::UInt8, 48),
            OldMachineTerm::ClickFunctionApplication {
                name: "decimal_digit".into(),
                arguments: vec![PureFunctionArgument::SharedMachine(index)],
            },
        )
    };
    let premise = bound(observed);
    let query = bound(retained);
    let selected =
        PureFactContext::new().assume_proposition(Proposition::condition_is(premise.clone(), true));
    let widened =
        crate::kernel::machine_integer::comparison::narrow_fact_widening(query.producer_view())
            .expect("narrow comparison");
    assert_eq!(
        selected.decide_boolean_operand(query.producer_view()),
        Some(true),
        "native narrow authority"
    );
    assert_eq!(
        selected.decide_boolean_operand(widened.producer_view()),
        Some(true),
        "widened authority"
    );
    let mut graph = EqualityGraph::default();
    graph.add_condition(&premise, true);
    assert!(
        graph.knows_bool_value(widened.producer_view(), true),
        "widened graph authority"
    );
}

#[test]
fn negated_integer_literals_keep_their_terms_and_share_known_facts() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = I::var(Variable(993501));
    for number in [-19, 0, 4] {
        let raw = I::Negate(I::constant_i64(number).into());
        let literal = I::constant_i64(-number);
        assert_ne!(raw, literal);
        let premise = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(raw.clone().into(), x.clone().into()),
            true,
        );
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .written(literal.clone().into(), x.clone().into()),
            true,
        );
        for (premise, goal) in [(premise.clone(), goal.clone()), (goal, premise)] {
            assert!(!PureFactContext::new().contains_known(&goal));
            assert!(
                PureFactContext::new()
                    .assume_proposition(premise)
                    .contains_known(&goal)
            );
        }
        assert!(EqualityGraph::default().are_integer_equal(&raw, &literal));
    }
    let symbolic = I::Negate(I::Multiply(x.clone().into(), x.into()).into());
    assert!(!EqualityGraph::default().are_integer_equal(&symbolic, &I::constant_i64(-4)));
}

fn integer_le(a: I, b: I) -> Proposition {
    Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::LessEqual.written(a.into(), b.into()),
        true,
    )
}

/// An operand known to be `0` or `1` gives `c - y`, `y * c` and the other
/// zero/unit identities their literal reading whichever comes first, the
/// operation or the literal, and whether or not a query has registered the
/// written `c - 0` spelling. An unknown operand gives none.
#[test]
fn integer_unit_identities_follow_operand_classes_without_an_early_query() {
    let _session = crate::kernel::VerificationSession::enter();
    let c = I::constant_i64(2_147_483_646);
    let x = || I::from_machine(M::Int32, OldMachineTerm::var(Variable(929_111))).unwrap();
    let word = OldMachineTerm::var(Variable(929_112));
    let y = || I::from_machine(M::Int32, word.clone()).unwrap();
    let plain_y = I::var(Variable(929_113));
    let word_is = |value: u32| {
        Proposition::condition_is(
            crate::kernel::StoredConditionTerm::int32_equal(
                word.clone(),
                OldMachineTerm::constant(value),
            ),
            true,
        )
    };
    let sh = |t: I| -> SharedIntegerTerm { t.into() };
    // (premise bound, literal premise, early written spelling, goal)
    let cases: Vec<(I, Proposition, I)> = vec![
        (
            I::Subtract(sh(c.clone()), sh(y())),
            word_is(0),
            I::Subtract(sh(c.clone()), sh(I::constant_i64(0))),
        ),
        (
            I::Subtract(sh(c.clone()), sh(plain_y.clone())),
            eq(plain_y.clone(), I::constant_i64(0)),
            I::Subtract(sh(c.clone()), sh(I::constant_i64(0))),
        ),
        (
            I::Add(sh(y()), sh(c.clone())),
            word_is(0),
            I::Add(sh(I::constant_i64(0)), sh(c.clone())),
        ),
        (
            I::Multiply(sh(c.clone()), sh(y())),
            word_is(1),
            I::Multiply(sh(c.clone()), sh(I::constant_i64(1))),
        ),
    ];
    for (index, (bound, literal, early)) in cases.into_iter().enumerate() {
        let premise = integer_le(x(), bound);
        let goal = integer_le(x(), c.clone());
        let early = integer_le(x(), early);
        for literal_first in [false, true] {
            let context = if literal_first {
                PureFactContext::new()
                    .assume_proposition(literal.clone())
                    .assume_proposition(premise.clone())
            } else {
                PureFactContext::new()
                    .assume_proposition(premise.clone())
                    .assume_proposition(literal.clone())
            };
            let cold = context.contains_known(&goal);
            assert!(
                context.contains_known(&early),
                "case {index} {literal_first}"
            );
            assert_eq!(
                cold,
                context.contains_known(&goal),
                "case {index} {literal_first}"
            );
            assert!(cold, "case {index} {literal_first}");
        }
        // The operand's value is the premise: without it nothing joins.
        let unknown = PureFactContext::new().assume_proposition(premise.clone());
        assert!(!unknown.contains_known(&goal));
        assert!(!unknown.contains_known(&goal));
    }
    // A zero factor joins the product to zero, not to the other factor.
    let product = I::Multiply(sh(y()), sh(c.clone()));
    let context = PureFactContext::new()
        .assume_proposition(integer_le(x(), product))
        .assume_proposition(word_is(0));
    assert!(context.contains_known(&integer_le(x(), I::constant_i64(0))));
    assert!(!context.contains_known(&integer_le(x(), I::constant_i64(-1))));
    // Another literal is not an identity.
    let context = PureFactContext::new()
        .assume_proposition(integer_le(x(), I::Subtract(sh(c.clone()), sh(y()))))
        .assume_proposition(word_is(2));
    assert!(!context.contains_known(&integer_le(x(), c.clone())));
}
