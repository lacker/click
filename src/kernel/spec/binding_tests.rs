use super::*;
use crate::kernel::VerificationSession;

fn name(name: &str) -> SpecExpression {
    SpecExpression::ProgramExpression(ProgramExpression::Variable(name.into()))
}
fn word(value: u64) -> SpecExpression {
    SpecExpression::value(ProgramValue::UInt64(
        crate::kernel::RetainedUInt64::literal(value),
    ))
}
fn add(left: SpecExpression, right: SpecExpression) -> SpecExpression {
    SpecExpression::Add(Box::new(left), Box::new(right))
}
fn bind(name: &str, value: SpecExpression, body: SpecExpression) -> SpecExpression {
    SpecExpression::Let {
        name: name.into(),
        value: Box::new(value),
        body: Box::new(body),
    }
}
fn evaluate(scope: SpecScope<'_>, expression: &SpecExpression) -> SpecExpressionPath {
    let mut execution = ExecutionBudget::new();
    let mut paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        scope,
        expression,
        &PureFactContext::new(),
        &mut SpecEvaluation::logical(&mut execution),
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    paths.pop().unwrap()
}

#[test]
fn shared_let_values_keep_identity_shadowing_and_state_scope() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new().with_local(
        "x",
        crate::kernel::test_terms::uint64_variable_value(992400),
    );
    let old = ExecutionState::new().with_local("v", ProgramValue::uint64_literal(99));
    let scope = SpecScope::unbound(&state, Some(&old));
    let value = add(name("x"), word(1));
    let expected = evaluate(scope, &value);
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        evaluate(scope, &bind("v", value.clone(), name("v"))),
        expected
    );
    // `old` keeps the existing state-local name interpretation, even when
    // the current evaluation shadows that name with a retained value.
    assert_eq!(
        evaluate(
            scope,
            &bind(
                "v",
                value.clone(),
                SpecExpression::LoopEntryState(Box::new(name("v")))
            )
        )
        .value,
        word_value(99),
    );
    let shadowed = bind(
        "v",
        value.clone(),
        add(bind("v", word(7), name("v")), name("v")),
    );
    assert_eq!(
        evaluate(scope, &shadowed),
        evaluate(scope, &add(word(7), value))
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(state.locals.binding("v").is_none());
}

#[test]
fn unused_shared_binding_keeps_its_shift_domain() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new().with_local(
        "x",
        crate::kernel::test_terms::uint64_variable_value(992401),
    );
    let scope = SpecScope::unbound(&state, None);
    for count in [word(3), word(64), name("x")] {
        let value = SpecExpression::ShiftLeft(Box::new(name("x")), Box::new(count));
        let evaluated = evaluate(scope, &value);
        let exports = KernelTermExport::machine_export_count();
        let unused = evaluate(scope, &bind("ignored", value, word(0)));
        assert_eq!(unused.obligations, evaluated.obligations);
        assert_eq!(
            unused.value.shared(),
            Some(&KernelTerm::machine_word(MachineIntegerType::UInt64, 0))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

fn word_value(value: u64) -> SpecValue {
    ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(value)).into()
}

#[test]
fn native_expression_reads_only_selected_shared_bindings() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new().with_local(
        "x",
        crate::kernel::test_terms::uint64_variable_value(992402),
    );
    let scope = SpecScope::unbound(&state, None);
    let body = SpecExpression::ProgramExpression(ProgramExpression::Add(
        Box::new(ProgramExpression::Variable("v".into())),
        Box::new(ProgramExpression::value(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::literal(2),
        ))),
    ));
    let actual = evaluate(scope, &bind("v", add(name("x"), word(1)), body));
    let expected = evaluate(scope, &add(add(name("x"), word(1)), word(2)));
    assert_eq!(actual.value.observe(), expected.value.observe());
}

#[test]
fn native_fold_binders_shadow_shared_let_bindings() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new()
        .with_local("x", crate::kernel::test_terms::int32_variable_value(992403));
    let fold = SpecExpression::RangeFold {
        start: Box::new(SpecExpression::value(int32(0))),
        end: Box::new(SpecExpression::value(int32(2))),
        initial: Box::new(SpecExpression::value(int32(0))),
        accumulator: "v".into(),
        item: "i".into(),
        body: Box::new(add(name("v"), SpecExpression::value(int32(1)))),
    };
    let value = add(name("x"), SpecExpression::value(int32(1)));
    let result = evaluate(SpecScope::unbound(&state, None), &bind("v", value, fold));
    let Some(KernelTermNode::Fold(fold)) = result.value.shared().map(KernelTerm::node) else {
        panic!("expected a retained fold");
    };
    let checked = fold.bounded_int32_result().unwrap();
    assert_eq!(
        MachineOperandView::Shared(&checked).literal(),
        Some(OldMachineTerm::constant(2))
    );
}

#[test]
fn fold_binding_scope_preserves_old_state_and_restores_outer_values() {
    let _session = VerificationSession::enter();
    let state = ExecutionState::new().with_local("v", int32(7));
    let old = ExecutionState::new().with_local("v", int32(99));
    let fold = SpecExpression::RangeFold {
        start: Box::new(SpecExpression::value(int32(0))),
        end: Box::new(SpecExpression::value(int32(2))),
        initial: Box::new(SpecExpression::value(int32(0))),
        accumulator: "v".into(),
        item: "i".into(),
        body: Box::new(SpecExpression::LoopEntryState(Box::new(name("v")))),
    };
    let scope = SpecScope::unbound(&state, Some(&old));
    let body = add(fold, name("v"));
    assert_eq!(evaluate(scope, &body).value.into_native(), int32(106));
    assert_eq!(evaluate(scope, &name("v")).value.into_native(), int32(7));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/binding_tests.rs");
}

#[test]
fn generated_fold_slots_are_distinct_for_every_allocation_parity() {
    let mut allocated = std::collections::BTreeSet::new();
    for number in 0..32 {
        let binding = GeneratedBinderId::from_spelling(number).binding_name();
        for role in [0, 1] {
            let variable = spec_fold_bound_variable(&binding, role);
            assert_eq!(spec_fold_bound_variable(&binding, role), variable);
            assert!(
                allocated.insert(variable),
                "different bindings or roles must never alias"
            );
        }
    }
}

/// A tagged pointer word bound to a generated name is held by its native
/// descriptor. Like the native value, that root is no plain machine operand:
/// a comparison reads its numeric word, and never hands the descriptor to
/// the native-syntax order (rbtree's `__rb_parent_color` after a reveal).
#[test]
fn generated_pointer_integer_bindings_compare_by_their_numeric_words() {
    use crate::kernel::{Pointer, PointerIntegerKind, PointerIntegerValue};
    let _session = VerificationSession::enter();
    let tagged = |variable, block| {
        ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(
                crate::kernel::uint64(OldMachineTerm::var(Variable(variable))).unwrap(),
            ),
            pointer: Box::new(Pointer::new(
                Address::symbolic(Variable(block)),
                ProgramType::Int32Pointer,
            )),
            kind: PointerIntegerKind::Tagged,
        })
    };
    let (left, right) = (tagged(1_040_101, 1_040_102), tagged(1_040_103, 1_040_104));
    let bound = |value: &ProgramValue| {
        let mut state = ExecutionState::new();
        let mut values = crate::persistent::PersistentMap::default();
        let name = crate::kernel::GeneratedBinderId::fresh().binding_name();
        bindings::bind_value(
            &name,
            SpecValue::Native(value.clone()),
            &mut state,
            &mut values,
        );
        let root = values.get(&name).expect("generated binding").clone();
        assert!(matches!(root.node(), KernelTermNode::NativeDescriptor(_)));
        SpecValue::Shared(root)
    };
    let (shared_left, shared_right) = (bound(&left), bound(&right));
    let native = SpecValue::Native(left)
        .comparison_in(ComparisonOperator::Equal, &SpecValue::Native(right), false)
        .unwrap();
    assert!(native.is_some());
    assert_eq!(
        shared_left
            .comparison_in(ComparisonOperator::Equal, &shared_right, false)
            .unwrap(),
        native
    );
    assert!(shared_left.is_pointer_integer() && shared_left.machine().is_none());
}
