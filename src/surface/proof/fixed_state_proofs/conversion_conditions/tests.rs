//! Message-shape regressions for the unestablished-condition refusal.
//!
//! The `.click` fixtures in `mdtests/` pin the two forms a source file can
//! reach. These cover the expression forms whose call sites no `.click` source
//! currently reaches, and the spellings a reader depends on.

use super::*;
use crate::kernel::binary_node;
use crate::kernel::{
    CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation, StoredConditionTerm,
};
use crate::surface::tests::raw_machine_comparison;

/// `probe(p, index)` with `p` an external `int32*` argument and `index`
/// symbolic: the shape a pure theorem's parameters reach a lowering in.
fn indexed_pointer_site() -> (ProgramValueBindings, ExecutionState) {
    let pointer = ProgramValue::typed_pointer(
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(100_000)), 4),
        ),
        ProgramType::Int32Pointer,
    );
    let values = ProgramValueBindings::from([
        ("p".to_string(), pointer),
        (
            "index".to_string(),
            ProgramValue::Int32(OldMachineTerm::Variable(Variable(1))),
        ),
    ]);
    (values, ExecutionState::new())
}

/// The pointer `p` was passed, as the kernel holds it.
fn pointer_base(values: &ProgramValueBindings) -> Address {
    let ProgramValue::Pointer(pointer) = &values["p"] else {
        unreachable!("the probe binds `p` to a pointer");
    };
    pointer.address().clone()
}

/// The cell `(p + index) as (int32 *)[0]`, as the kernel indexes it.
fn indexed_cell(values: &ProgramValueBindings) -> Address {
    use crate::kernel::OffsetTree;
    Address::new(
        pointer_base(values).base.clone(),
        AddressOffset::raw_add(
            AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(100_000)), 4),
            AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(1)), 4),
        ),
    )
}

fn unproved(proposition: Proposition) -> Vec<crate::kernel::ProofObligation> {
    vec![crate::kernel::ProofObligation::verification_condition(
        proposition,
    )]
}

/// A witness value or theorem argument is an expression, not a proposition;
/// the refusal must call it one and still name its subterm and its repair.
#[test]
fn an_expression_form_names_itself_its_cell_and_its_repair() {
    let (values, state) = indexed_pointer_site();
    let expression = SyntaxTerm::Call {
        name: "to_integer".to_string(),
        arguments: vec![SyntaxTerm::ProgramExpression(
            ProgramExpression::TypedLoad {
                pointer: Box::new(ProgramExpression::Add(
                    Box::new(ProgramExpression::Variable(("p".to_string()).into())),
                    Box::new(ProgramExpression::Variable(("index".to_string()).into())),
                )),
                value_type: ProgramType::Int32,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            },
        )],
    };
    let site = StatedSite::new(StatedForm::Expression(&expression), &state, &values);
    let message = refuse_unproved_conversion_bounds(
        &unproved(Proposition::MemoryLoadable {
            point: Default::default(),
            memory: state.memory().clone(),
            base: indexed_cell(&values),
            bytes: (OldMachineTerm::constant(4)).into(),
            wide: false,
        }),
        &PureFactContext::new(),
        &site,
    )
    .expect_err("an unproved mandatory condition is refused");
    assert!(message.starts_with("the expression `"), "{message}");
    assert!(
        message.contains(
            "its subterm `(p + index) as (int32 *)[0]` denotes a value only where 1 condition"
        ),
        "{message}"
    );
    assert!(
        message.contains("the 4 bytes at `(p + index) as (int32 *)[0]` must be viewable"),
        "{message}"
    );
    assert!(
        message.contains("`viewable((p + index) as (int32 *)[0..0 + 1])`"),
        "{message}"
    );
    assert!(message.contains("premises consulted: none"), "{message}");
}

/// A segment bound or resource quantity is a C fragment. Its refusal reads the
/// same, and the premises it consulted are listed in the user's names.
#[test]
fn a_program_expression_form_lists_the_premises_it_consulted() {
    let (values, state) = indexed_pointer_site();
    let expression = ProgramExpression::Variable(("index".to_string()).into());
    let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
    let assumptions = PureFactContext::new()
        .assume_proposition(Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                &OldMachineTerm::constant(0),
                &OldMachineTerm::Variable(Variable(1)),
            ),
            true,
        ))
        .assume_proposition(Proposition::MemoryLoadable {
            point: Default::default(),
            memory: state.memory().clone(),
            base: pointer_base(&values),
            bytes: (binary_node!(
                Int32,
                Multiply,
                Box::new(OldMachineTerm::Variable(Variable(1))),
                Box::new(OldMachineTerm::constant(4)),
            ))
            .into(),
            wide: false,
        });
    let message = refuse_unproved_conversion_bounds(
        &unproved(Proposition::MemoryLoadable {
            point: Default::default(),
            memory: state.memory().clone(),
            base: indexed_cell(&values),
            bytes: (OldMachineTerm::constant(4)).into(),
            wide: false,
        }),
        &assumptions,
        &site,
    )
    .expect_err("an unproved mandatory condition is refused");
    assert!(message.starts_with("the expression `index`:"), "{message}");
    assert!(message.contains("premises consulted (2,"), "{message}");
    assert!(message.contains("`0 <= index`"), "{message}");
    // The range premise over the same object is the one a reader believes
    // covers the cell, so the refusal has to name it as consulted.
    assert!(
        message.contains("why that was not enough: `viewable((p as (int32 *))[0..index])`"),
        "{message}"
    );
}

/// An overflow guard names the operation it is about, in the spelling the
/// statement uses and without the composing printer's outer parentheses.
#[test]
fn an_overflow_guard_names_its_operation_without_wrapping_parentheses() {
    let (values, state) = indexed_pointer_site();
    let expression = ProgramExpression::Variable(("index".to_string()).into());
    let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
    let message = refuse_unproved_conversion_bounds(
        &unproved(Proposition::condition_is(
            StoredConditionTerm::written_overflow(
                MachineIntegerType::Int32,
                OverflowOperation::Subtract,
                [
                    &OldMachineTerm::Variable(Variable(1)),
                    &OldMachineTerm::constant(1),
                ]
                .map(MachineOperandView::Old),
            ),
            false,
        )),
        &PureFactContext::new(),
        &site,
    )
    .expect_err("an unproved mandatory condition is refused");
    assert!(
        message.contains("`index - 1` must not overflow"),
        "{message}"
    );
    assert!(message.contains("`defined(index - 1)`"), "{message}");
}

/// A condition the premises do prove is reported as established rather than
/// omitted, so the reader can see what the statement already has.
#[test]
fn established_conditions_are_named_beside_the_missing_one() {
    let (values, state) = indexed_pointer_site();
    let expression = ProgramExpression::Variable(("index".to_string()).into());
    let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
    let guard = Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            MachineIntegerType::Int32,
            OverflowOperation::Subtract,
            [
                &OldMachineTerm::Variable(Variable(1)),
                &OldMachineTerm::constant(1),
            ]
            .map(MachineOperandView::Old),
        ),
        false,
    );
    let loadable = Proposition::MemoryLoadable {
        point: Default::default(),
        memory: state.memory().clone(),
        base: indexed_cell(&values),
        bytes: (OldMachineTerm::constant(4)).into(),
        wide: false,
    };
    let message = refuse_unproved_conversion_bounds(
        &unproved(Proposition::And(
            Box::new(guard.clone()),
            Box::new(loadable),
        )),
        &PureFactContext::new().assume_proposition(guard),
        &site,
    )
    .expect_err("an unproved mandatory condition is refused");
    assert!(
        message.contains("establish 1 of them, not this one"),
        "{message}"
    );
    assert!(
        message.contains("established: `index - 1` must not overflow"),
        "{message}"
    );
    assert!(
        message.contains(
            "not established: the 4 bytes at `(p + index) as (int32 *)[0]` must be viewable"
        ),
        "{message}"
    );
}

/// Every refusal says why it has no line or column, so a reader stops looking
/// for one.
#[test]
fn every_refusal_says_no_span_is_available() {
    let (values, state) = indexed_pointer_site();
    let expression = ProgramExpression::Variable(("index".to_string()).into());
    let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
    let message = refuse_unproved_conversion_bounds(
        &unproved(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(false),
            true,
        )),
        &PureFactContext::new(),
        &site,
    )
    .expect_err("an unproved mandatory condition is refused");
    assert!(
        message.contains("no line or column is available"),
        "{message}"
    );
}

/// An assumable obligation is the evaluation's own consequence, not a
/// condition of it, and is never refused here.
#[test]
fn an_assumable_obligation_is_not_refused() {
    let (values, state) = indexed_pointer_site();
    let expression = ProgramExpression::Variable(("index".to_string()).into());
    let site = StatedSite::new(StatedForm::ProgramExpression(&expression), &state, &values);
    let assumable = vec![crate::kernel::ProofObligation::new(
        Proposition::MemoryLoadable {
            point: Default::default(),
            memory: state.memory().clone(),
            base: indexed_cell(&values),
            bytes: (OldMachineTerm::constant(4)).into(),
            wide: false,
        },
    )];
    assert!(refuse_unproved_conversion_bounds(&assumable, &PureFactContext::new(), &site).is_ok());
}

/// `icount(p, 0, index) == (0..index).fold(0, |acc, k| acc + to_integer(p[k]))`,
/// the defining equation a function `unfold` lowers.
fn fold_defining_equation() -> SyntaxProposition {
    let read = SyntaxTerm::ArrayIndex {
        base: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            ("p".to_string()).into(),
        ))),
        indexes: vec![SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            ("k".to_string()).into(),
        ))],
        dimensions: vec![1],
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(ProgramExpression::Add(
                Box::new(ProgramExpression::Variable(("p".to_string()).into())),
                Box::new(ProgramExpression::Variable(("k".to_string()).into())),
            )),
            value_type: ProgramType::Int32,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
    };
    SyntaxProposition::Comparison {
        left: SyntaxTerm::Call {
            name: "icount".to_string(),
            arguments: vec![
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    ("p".to_string()).into(),
                )),
                SyntaxTerm::IntegerLiteral("0".to_string()),
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    ("index".to_string()).into(),
                )),
            ],
        },
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::RangeFold {
            start: Box::new(SyntaxTerm::IntegerLiteral("0".to_string())),
            end: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                ("index".to_string()).into(),
            ))),
            initial: Box::new(SyntaxTerm::IntegerLiteral("0".to_string())),
            accumulator: "acc".to_string().into(),
            item: "k".to_string().into(),
            body: Box::new(SyntaxTerm::Add(
                Box::new(SyntaxTerm::Binding("acc".to_string())),
                Box::new(SyntaxTerm::Call {
                    name: "to_integer".to_string(),
                    arguments: vec![read],
                }),
            )),
        },
    }
}

/// A fold body that evaluated to more than one value: the refusal must name the
/// fold's own binder, the body it could not evaluate once, and the read that
/// body performs, all in the spelling the source uses.
#[test]
fn a_split_fold_body_names_its_binder_its_body_and_its_read() {
    let (values, state) = indexed_pointer_site();
    let proposition = fold_defining_equation();
    let site = StatedSite::new(StatedForm::Proposition(&proposition), &state, &values);
    let message = describe_dropped_fold_body(
        &crate::kernel::DroppedFoldBody {
            body_paths: 2,
            unavailable_body_fact: None,
            item: Variable(1 << 41),
        },
        &PureFactContext::new(),
        &site,
    );
    assert!(message.starts_with("the proposition `"), "{message}");
    assert!(
        message.contains("its subterm `acc + to_integer(p[k])`, the body of the fold over `k`"),
        "{message}"
    );
    assert!(
        message.contains("must denote one value for every `k` in that range"),
        "{message}"
    );
    assert!(
        message.contains("not established: the body evaluated to 2 values, not one"),
        "{message}"
    );
    assert!(
        message.contains("the body reads, once per item: `p[k]`"),
        "{message}"
    );
    assert!(message.contains("premises consulted: none"), "{message}");
    assert!(message.contains("to repair: "), "{message}");
}

/// A fold body that evaluated to one value under a condition on its own item:
/// the refusal must quote that condition and say why a condition raised under
/// the binder is not a fact about this state.
#[test]
fn a_conditional_fold_body_quotes_the_condition_it_carried_out() {
    let (values, state) = indexed_pointer_site();
    let proposition = fold_defining_equation();
    let site = StatedSite::new(StatedForm::Proposition(&proposition), &state, &values);
    let message = describe_dropped_fold_body(
        &crate::kernel::DroppedFoldBody {
            body_paths: 1,
            unavailable_body_fact: Some(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &OldMachineTerm::Variable(Variable(1 << 41)),
                    &OldMachineTerm::Variable(Variable(1)),
                ),
                true,
            )),
            item: Variable(1 << 41),
        },
        &PureFactContext::new(),
        &site,
    );
    assert!(
        message.contains(
            "not established: the body evaluated to one value, but carried the \
                          condition `"
        ),
        "{message}"
    );
    assert!(
        message.contains("A condition raised under the fold's binders is about which `k` this is"),
        "{message}"
    );
}

#[test]
fn one_outer_parenthesis_pair_is_dropped_and_a_composed_one_is_kept() {
    let sum = SyntaxTerm::ProgramExpression(ProgramExpression::Add(
        Box::new(ProgramExpression::Variable(("a".to_string()).into())),
        Box::new(ProgramExpression::Variable(("b".to_string()).into())),
    ));
    assert_eq!(spelled_alone(&sum), "a + b");
    let nested = SyntaxTerm::ProgramExpression(ProgramExpression::Add(
        Box::new(ProgramExpression::Add(
            Box::new(ProgramExpression::Variable(("a".to_string()).into())),
            Box::new(ProgramExpression::Variable(("b".to_string()).into())),
        )),
        Box::new(ProgramExpression::Add(
            Box::new(ProgramExpression::Variable(("c".to_string()).into())),
            Box::new(ProgramExpression::Variable(("d".to_string()).into())),
        )),
    ));
    assert_eq!(spelled_alone(&nested), "(a + b) + (c + d)");
    let bare = SyntaxTerm::ProgramExpression(ProgramExpression::Variable(("a".to_string()).into()));
    assert_eq!(spelled_alone(&bare), "a");
}

mod scaling_tests {
    use super::*;
    use crate::surface::tests::raw_machine_comparison;
    include!(
        "../../../../scaling_tests/surface/proof/fixed_state_proofs/conversion_conditions/tests.rs"
    );
}

#[test]
fn quantified_reflexive_domain_guard_needs_no_search_or_ambient_fact() {
    let premise = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            &OldMachineTerm::Variable(Variable(760_000)),
            &OldMachineTerm::constant(10),
        ),
        true,
    );
    let guard = |conclusion| {
        crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(760_000),
            crate::kernel::Sort::ProgramInt32,
            Proposition::Implies(Box::new(premise.clone()), Box::new(conclusion)),
        )
    };
    assert!(established_condition(
        &PureFactContext::new(),
        &guard(premise.clone())
    ));
    let mut integer_guard = guard(premise.clone());
    if let Proposition::ForAll { sort, .. } = &mut integer_guard {
        *sort = crate::kernel::Sort::Integer;
    }
    assert!(!established_condition(
        &PureFactContext::new(),
        &integer_guard
    ));
    let falsehood =
        Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(false), true);
    assert!(!established_condition(
        &PureFactContext::new(),
        &guard(falsehood.clone())
    ));
    assert!(!established_condition(
        &PureFactContext::new().assume_proposition(premise.clone()),
        &guard(falsehood)
    ));
}
