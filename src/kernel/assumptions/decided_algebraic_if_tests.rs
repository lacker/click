//! An equality between an algebraic `if` and a constructor decides the
//! condition when one branch applies a different constructor.

use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

pub(super) fn option_type() -> AlgebraicType {
    let key = AlgebraicValueType::Algebraic {
        name: "Option".into(),
        arguments: vec![],
    };
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "None".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Some".into(),
            fields: vec![AlgebraicValueType::Program(ProgramType::UInt32)],
        },
    ]
    .into();
    AlgebraicType {
        rigid: false,
        name: "Option".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
    }
}
fn term(node: AlgebraicTermNode) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: option_type(),
        node,
    }
}
fn none() -> AlgebraicTerm {
    term(AlgebraicTermNode::Constructor {
        variant: "None".into(),
        fields: vec![],
    })
}
pub(super) fn some(variable: u64) -> AlgebraicTerm {
    term(AlgebraicTermNode::Constructor {
        variant: "Some".into(),
        fields: vec![AlgebraicValue::Program(ProgramValue::UInt32(
            OldMachineTerm::Variable(Variable(variable)),
        ))],
    })
}
pub(super) fn tag(variable: u64) -> OldConditionTerm {
    OldConditionTerm::Compare {
        format: MachineIntegerType::Int32,
        relation: CompareRelation::Equal,
        left: Box::new(OldMachineTerm::Variable(Variable(variable))),
        right: Box::new(OldMachineTerm::constant(0)),
    }
}
/// `if tag == 0 { None } else { Some(payload) }`, a Rust option's view.
pub(super) fn view(tag_variable: u64, payload: u64) -> AlgebraicTerm {
    term(AlgebraicTermNode::If {
        condition: crate::kernel::StoredConditionTerm::from_native_input(tag(tag_variable)),
        then_term: Box::new(none()),
        else_term: Box::new(some(payload)),
    })
}
pub(super) fn equal(left: AlgebraicTerm, right: AlgebraicTerm) -> Proposition {
    Proposition::Equal(Term::Algebraic(left.into()), Term::Algebraic(right.into()))
}
fn values_equal(left: u64, right: u64) -> OldConditionTerm {
    OldConditionTerm::Compare {
        format: MachineIntegerType::Int32,
        relation: CompareRelation::Equal,
        left: Box::new(OldMachineTerm::Variable(Variable(left))),
        right: Box::new(OldMachineTerm::Variable(Variable(right))),
    }
}

#[test]
fn an_if_equal_to_the_other_branchs_constructor_decides_its_condition() {
    let context = PureFactContext::new().assume_proposition(equal(view(1, 2), some(3)));
    assert_eq!(context.decide(&tag(1)), Some(false));
    assert_eq!(context.decide(&values_equal(2, 3)), Some(true));
    let mirrored = PureFactContext::new().assume_proposition(equal(none(), view(1, 2)));
    assert_eq!(mirrored.decide(&tag(1)), Some(true));
}

#[test]
fn an_if_whose_branches_share_the_constructor_decides_nothing() {
    let both = term(AlgebraicTermNode::If {
        condition: crate::kernel::StoredConditionTerm::from_native_input(tag(1)),
        then_term: Box::new(some(4)),
        else_term: Box::new(some(2)),
    });
    let context = PureFactContext::new().assume_proposition(equal(both, some(3)));
    assert_eq!(context.decide(&tag(1)), None);
}

#[test]
fn a_later_fact_reads_a_decided_conditional_at_its_branch() {
    let context = PureFactContext::new()
        .assume_proposition(equal(view(1, 2), some(3)))
        .assume_proposition(equal(
            term(AlgebraicTermNode::Variable(Variable(5))),
            view(1, 2),
        ));
    assert!(context.pure_facts().contains(&equal(
        term(AlgebraicTermNode::Variable(Variable(5))),
        some(2)
    )));
}

#[test]
fn decided_overflow_guard_reads_its_selected_branch_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let guard = StoredConditionTerm::signed_add_overflows(
        OldMachineTerm::Variable(Variable(985206)),
        OldMachineTerm::Variable(Variable(985207)),
    );
    let view = term(AlgebraicTermNode::If {
        condition: guard.clone(),
        then_term: Box::new(none()),
        else_term: Box::new(some(985208)),
    });
    let context = PureFactContext::new().assume_proposition(equal(view.clone(), some(985208)));
    let result = term(AlgebraicTermNode::Variable(Variable(985209)));
    assert_eq!(
        context.reduce_by_decided_conditions(&equal(result.clone(), view)),
        Some(equal(result, some(985208)))
    );
    assert!(guard.root().unwrap().cached_condition_output().is_none());
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/decided_algebraic_if_tests.rs");
}

#[test]
fn decided_machine_guard_preserves_its_stored_comparison() {
    let _session = crate::kernel::VerificationSession::enter();
    let guard = StoredConditionTerm::signed_less_than(
        OldMachineTerm::Variable(Variable(985210)),
        OldMachineTerm::Variable(Variable(985211)),
    );
    let view = term(AlgebraicTermNode::If {
        condition: guard.clone(),
        then_term: Box::new(none()),
        else_term: Box::new(some(985212)),
    });
    let context = PureFactContext::new().assume_proposition(equal(view.clone(), some(985212)));
    let result = term(AlgebraicTermNode::Variable(Variable(985213)));
    assert_eq!(
        context.reduce_by_decided_conditions(&equal(result.clone(), view)),
        Some(equal(result, some(985212)))
    );
    assert!(guard.available_written().is_none());
}

#[test]
fn decided_native_guards_reduce_shared_remainders_without_export() {
    use crate::kernel::{
        IntegerTerm, KernelTermExport, KernelTermImport, SharedMachineIntegerTerm,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = MachineIntegerType::UInt64;
    let n = OldMachineTerm::uint64_add(
        OldMachineTerm::Variable(Variable(985201)),
        OldMachineTerm::Variable(Variable(985202)),
    );
    let guard =
        StoredConditionTerm::uint64_less_than(n.clone(), OldMachineTerm::uint64_constant(5));
    let selected = term(AlgebraicTermNode::If {
        condition: guard,
        then_term: none().into(),
        else_term: some(985203).into(),
    });
    let context = PureFactContext::new().assume_proposition(equal(selected, none()));
    let observe = |native| {
        IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTermImport::default()
                    .machine_arithmetic(ty, &native)
                    .unwrap(),
            )
            .unwrap(),
        )
    };
    let proposition = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.condition(
            observe(OldMachineTerm::uint64_remainder(
                n.clone(),
                OldMachineTerm::uint64_constant(5),
            )),
            IntegerTerm::constant_i64(0),
        ),
        true,
    );
    let expected = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal
            .condition(observe(n), IntegerTerm::constant_i64(0)),
        true,
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        context.reduce_by_decided_conditions(&proposition),
        Some(expected)
    );
    let missing = PureFactContext::new().assume_proposition(equal(view(985204, 985205), none()));
    assert_eq!(missing.reduce_by_decided_conditions(&proposition), None);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
