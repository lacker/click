use super::*;
use crate::kernel::MachineIntegerType;
use crate::kernel::binary_node;
use crate::kernel::{
    BitvectorComparisonOp, BooleanOperandView, CompareRelation, IntegerComparisonOperator,
    KernelTermNode, MachineOperandView, StoredConditionTerm,
};
use crate::kernel::{MachineCastSpelling, cast_term};
use crate::kernel::{binary_term, unary_term};
use crate::kernel::{
    bits32_constant, constant_u32, int64_constant, native_constant, uint64_constant,
};
#[cfg(test)]
#[cfg(not(feature = "fast-gate"))]
use crate::surface::planning::solve::plan_explicit_equality_rewrites_from;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) enum NormalizedProposition {
    True,
    False,
    Proposition(Proposition),
}

pub(in crate::surface) fn normalize_proposition(
    proposition: &Proposition,
) -> NormalizedProposition {
    match proposition {
        Proposition::Equal(left, right) => match normalized_terms_equal(left, right) {
            Some(true) => NormalizedProposition::True,
            Some(false) => NormalizedProposition::False,
            None => NormalizedProposition::Proposition(Proposition::Equal(
                normalize_term(left),
                normalize_term(right),
            )),
        },
        Proposition::ConditionIs(condition, expected) => {
            match normalize_condition_without_assumptions(condition) {
                Some(actual) if actual == *expected => NormalizedProposition::True,
                Some(_) => NormalizedProposition::False,
                None => NormalizedProposition::Proposition(proposition.clone()),
            }
        }
        Proposition::And(left, right) => {
            let left = normalize_proposition(left);
            let right = normalize_proposition(right);
            match (left, right) {
                (NormalizedProposition::False, _) | (_, NormalizedProposition::False) => {
                    NormalizedProposition::False
                }
                (NormalizedProposition::True, NormalizedProposition::True) => {
                    NormalizedProposition::True
                }
                (NormalizedProposition::True, right) => right,
                (left, NormalizedProposition::True) => left,
                (left, right) => NormalizedProposition::Proposition(Proposition::And(
                    Box::new(left.into_proposition()),
                    Box::new(right.into_proposition()),
                )),
            }
        }
        Proposition::Or(left, right) => {
            let left = normalize_proposition(left);
            let right = normalize_proposition(right);
            match (left, right) {
                (NormalizedProposition::True, _) | (_, NormalizedProposition::True) => {
                    NormalizedProposition::True
                }
                (NormalizedProposition::False, NormalizedProposition::False) => {
                    NormalizedProposition::False
                }
                (NormalizedProposition::False, right) => right,
                (left, NormalizedProposition::False) => left,
                (left, right) => NormalizedProposition::Proposition(Proposition::Or(
                    Box::new(left.into_proposition()),
                    Box::new(right.into_proposition()),
                )),
            }
        }
        Proposition::Not(body) => match normalize_proposition(body) {
            NormalizedProposition::True => NormalizedProposition::False,
            NormalizedProposition::False => NormalizedProposition::True,
            body => NormalizedProposition::Proposition(Proposition::Not(Box::new(
                body.into_proposition(),
            ))),
        },
        Proposition::Implies(left, right) => {
            let left = normalize_proposition(left);
            let right = normalize_proposition(right);
            match (left, right) {
                (NormalizedProposition::False, _) | (_, NormalizedProposition::True) => {
                    NormalizedProposition::True
                }
                (NormalizedProposition::True, right) => right,
                (_, NormalizedProposition::False) => NormalizedProposition::False,
                (left, right) => NormalizedProposition::Proposition(Proposition::Implies(
                    Box::new(left.into_proposition()),
                    Box::new(right.into_proposition()),
                )),
            }
        }
        _ => NormalizedProposition::Proposition(proposition.clone()),
    }
}

pub(in crate::surface) use crate::kernel::proof::equality_rewrite::rewrite_proposition_by_exact_equality;

impl NormalizedProposition {
    fn into_proposition(self) -> Proposition {
        match self {
            Self::True => Proposition::condition_is(StoredConditionTerm::constant(true), true),
            Self::False => Proposition::condition_is(StoredConditionTerm::constant(false), true),
            Self::Proposition(proposition) => proposition,
        }
    }
}

pub(in crate::surface) fn normalized_terms_equal(left: &Term, right: &Term) -> Option<bool> {
    let left = normalize_term(left);
    let right = normalize_term(right);
    if left == right {
        return Some(true);
    }
    match (&left, &right) {
        (Term::Bitvector32(left), Term::Bitvector32(right)) => Some(
            evaluate_bitvector_constant(&normalize_bitvector(left.old_form()))?
                == evaluate_bitvector_constant(&normalize_bitvector(right.old_form()))?,
        ),
        (Term::Condition(left), Term::Condition(right)) => Some(
            normalize_condition_without_assumptions(left)?
                == normalize_condition_without_assumptions(right)?,
        ),
        _ => None,
    }
}

pub(in crate::surface) fn normalize_term(term: &Term) -> Term {
    match term {
        term_source_0 @ Term::ProgramValue(_)
            if let Some(value @ ProgramValue::PointerInteger(_)) =
                term_source_0.program_value_native() =>
        {
            normalize_term(&Term::ProgramValue(value.numeric_value().clone().into()))
        }
        Term::Condition(condition) => match normalize_condition_without_assumptions(condition) {
            Some(value) => Term::Condition(StoredConditionTerm::constant(value)),
            None => term.clone(),
        },
        Term::Bitvector32(term) => Term::Bitvector32(term.map_native(normalize_bitvector)),
        term_source_0 @ Term::ProgramValue(_)
            if let Some(ProgramValue::Int32(term)) = term_source_0.program_value_native() =>
        {
            Term::ProgramValue(ProgramValue::Int32(normalize_bitvector(term)).into())
        }
        term_source_0 @ Term::ProgramValue(_)
            if let Some(ProgramValue::Int64(term)) = term_source_0.program_value_native() =>
        {
            Term::ProgramValue(ProgramValue::Int64(normalize_bitvector(term)).into())
        }
        term_source_0 @ Term::ProgramValue(_)
            if let Some(ProgramValue::UInt64(term)) = term_source_0.program_value_native() =>
        {
            Term::ProgramValue(ProgramValue::UInt64(normalize_bitvector(term)).into())
        }
        _ => term.clone(),
    }
}

pub(in crate::surface) fn normalize_condition_without_assumptions(
    condition: &StoredConditionTerm,
) -> Option<bool> {
    if condition.producer_view().overflow().is_some() {
        return None;
    }
    if let Some(root) = condition.root() {
        match root.node() {
            KernelTermNode::BoolLiteral(value) => return Some(*value),
            KernelTermNode::IntegerCompare { .. } => {
                return normalize_integer_comparison(BooleanOperandView::Shared(root));
            }
            KernelTermNode::BoolCompare { .. } => {
                if let Some(value) =
                    crate::kernel::machine_integer::comparison::closed_condition_value(
                        BooleanOperandView::Shared(root),
                    )
                {
                    return Some(value);
                }
            }
            KernelTermNode::BoolIf { .. } | KernelTermNode::BoolEqual { .. } => {
                return crate::kernel::SelectedFacts::from_propositions(&[])
                    .decide_selected_field(condition);
            }
            // Surface leaves these predicates undecided, even for reflexive addresses.
            KernelTermNode::Variable(_)
            | KernelTermNode::Call { .. }
            | KernelTermNode::AddressEqual { .. }
            | KernelTermNode::AddressOffsetEqual { .. }
            | KernelTermNode::FloatCompare { .. }
            | KernelTermNode::FloatClassify { .. } => return None,
            _ => {}
        }
    }
    if let Some((BitvectorComparisonOp::Compare(format, relation), operands)) =
        condition.written_machine_predicate_operands()
    {
        // A closed predicate can expose more constant readings through its
        // written operands than through its shared roots.
        return crate::kernel::machine_integer::comparison::literal_machine_comparison_value(
            format,
            relation,
            operands.map(MachineOperandView::Old),
        )
        .or_else(|| normalize_machine_comparison(format, relation, operands));
    }
    match condition.try_old_form()? {
        written @ (OldConditionTerm::PointerEqual(..) | OldConditionTerm::AlgebraicEqual(..)) => {
            crate::kernel::SelectedFacts::from_propositions(&[]).decide_selected_condition(written)
        }
        _ => None,
    }
}

fn normalize_integer_comparison(view: BooleanOperandView<'_>) -> Option<bool> {
    use IntegerComparisonOperator as Op;
    let (operator, [left, right]) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)?;
    if matches!(operator, Op::Equal | Op::NotEqual) && left == right {
        return Some(operator == Op::Equal);
    }
    let (KernelTermNode::IntegerLiteral(left), KernelTermNode::IntegerLiteral(right)) =
        (left.root().node(), right.root().node())
    else {
        return None;
    };
    Some(match operator {
        Op::Equal => left == right,
        Op::NotEqual => left != right,
        Op::LessThan => left < right,
        Op::LessEqual => left <= right,
        Op::GreaterThan => left > right,
        Op::GreaterEqual => left >= right,
    })
}

fn normalize_machine_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [&OldMachineTerm; 2],
) -> Option<bool> {
    use MachineIntegerType as Ty;
    let read_constant: fn(&OldMachineTerm) -> Option<i128> = match (format, relation) {
        (Ty::Int32 | Ty::UInt32, CompareRelation::Equal) => {
            |term| evaluate_bitvector_constant(term).map(i128::from)
        }
        (Ty::Int32, _) => {
            |term| evaluate_bitvector_constant(term).map(|bits| i128::from(bits as i32))
        }
        (Ty::Int64, CompareRelation::Equal) => |term| {
            term.int64_as_const()
                .map(|value| value as u64)
                .or_else(|| term.uint64_as_const())
                .map(i128::from)
        },
        (Ty::Int64, _) => |term| term.int64_as_const().map(i128::from),
        (Ty::UInt64, relation) if relation != CompareRelation::Equal => {
            |term| term.uint64_as_const().map(i128::from)
        }
        _ => return None,
    };
    let [left, right] = operands.map(normalize_bitvector);
    if left == right {
        return Some(relation.holds(0, 0));
    }
    Some(relation.holds(read_constant(&left)?, read_constant(&right)?))
}

pub(in crate::surface) fn evaluate_bitvector_constant(term: &OldMachineTerm) -> Option<u32> {
    match term {
        OldMachineTerm::ThreadHandle(_) | OldMachineTerm::PureApplicationCount(_) => None,
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            ..
        } => None,
        // Rule C1: a decided `Bool` casts to 1 or 0.
        OldMachineTerm::BoolCast { value, .. } => {
            Some(u32::from(normalize_condition_without_assumptions(value)?))
        }

        bits32_constant!(value) => Some(constant_u32(*value)),
        OldMachineTerm::Variable(_)
        | int64_constant!(_)
        | uint64_constant!(_)
        | native_constant!(_, _)
        | cast_term!(Int64From32, _)
        | cast_term!(UInt64From32, _)
        | cast_term!(UInt32From64, _)
        | cast_term!(Int64FromUInt32, _)
        | cast_term!(UInt64FromInt32, _)
        | cast_term!(UInt64FromInt64, _)
        | crate::kernel::binary_wide_term!(..)
        | crate::kernel::unary_wide_term!(..)
        | OldMachineTerm::Float32Negate(_)
        | OldMachineTerm::Float32Binary { .. }
        | OldMachineTerm::Float64Negate(_)
        | OldMachineTerm::Float64Binary { .. }
        | OldMachineTerm::RangeFold { .. }
        | OldMachineTerm::PureFunctionApplication { .. }
        | OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::AlgebraicMatch { .. }
        | OldMachineTerm::IntegerAddress(_, _)
        | OldMachineTerm::MemoryLoad(_, _, _) => None,
        binary_term!(Bits32, Add, left, right) => Some(
            evaluate_bitvector_constant(left)?.wrapping_add(evaluate_bitvector_constant(right)?),
        ),
        binary_term!(Bits32, Subtract, left, right) => Some(
            evaluate_bitvector_constant(left)?.wrapping_sub(evaluate_bitvector_constant(right)?),
        ),
        binary_term!(Bits32, Multiply, left, right) => Some(
            evaluate_bitvector_constant(left)?.wrapping_mul(evaluate_bitvector_constant(right)?),
        ),
        binary_term!(Int32, Divide, left, right) => {
            let left = evaluate_bitvector_constant(left)? as i32;
            let right = evaluate_bitvector_constant(right)? as i32;
            if right == 0 || (left == i32::MIN && right == -1) {
                None
            } else {
                Some((left / right) as u32)
            }
        }
        binary_term!(UInt32, Divide, left, right) => {
            let left = evaluate_bitvector_constant(left)?;
            let right = evaluate_bitvector_constant(right)?;
            left.checked_div(right)
        }
        binary_term!(Int32, Remainder, left, right) => {
            let left = evaluate_bitvector_constant(left)? as i32;
            let right = evaluate_bitvector_constant(right)? as i32;
            if right == 0 || (left == i32::MIN && right == -1) {
                None
            } else {
                Some((left % right) as u32)
            }
        }
        binary_term!(UInt32, Remainder, left, right) => {
            let left = evaluate_bitvector_constant(left)?;
            let right = evaluate_bitvector_constant(right)?;
            left.checked_rem(right)
        }
        binary_term!(Bits32, ShiftLeft, left, right) => {
            let left = evaluate_bitvector_constant(left)? as i32;
            let right = bitvector32_shift_count(evaluate_bitvector_constant(right)?)?;
            if left < 0 {
                None
            } else {
                let shifted = (left as i64) << right;
                (shifted <= i64::from(i32::MAX)).then_some((shifted as i32) as u32)
            }
        }
        binary_term!(Int32, ShiftRight, left, right) => {
            let left = evaluate_bitvector_constant(left)? as i32;
            let right = bitvector32_shift_count(evaluate_bitvector_constant(right)?)?;
            Some((left >> right) as u32)
        }
        binary_term!(UInt32, ShiftRight, left, right) => {
            let left = evaluate_bitvector_constant(left)?;
            let right = bitvector32_shift_count(evaluate_bitvector_constant(right)?)?;
            Some(left >> right)
        }
        binary_term!(Bits32, BitwiseAnd, left, right) => {
            Some(evaluate_bitvector_constant(left)? & evaluate_bitvector_constant(right)?)
        }
        binary_term!(Bits32, BitwiseOr, left, right) => {
            Some(evaluate_bitvector_constant(left)? | evaluate_bitvector_constant(right)?)
        }
        binary_term!(Bits32, BitwiseXor, left, right) => {
            Some(evaluate_bitvector_constant(left)? ^ evaluate_bitvector_constant(right)?)
        }
        unary_term!(Bits32, BitwiseNot, value) => Some(!evaluate_bitvector_constant(value)?),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => match normalize_condition_without_assumptions(condition)? {
            true => evaluate_bitvector_constant(then_term),
            false => evaluate_bitvector_constant(else_term),
        },
        OldMachineTerm::IntegerToMachine { .. } => None,
    }
}

pub(in crate::surface) fn normalize_bitvector(term: &OldMachineTerm) -> OldMachineTerm {
    match term {
        OldMachineTerm::ThreadHandle(_) => term.clone(),
        OldMachineTerm::Constant { .. } | OldMachineTerm::Variable(_) => term.clone(),
        OldMachineTerm::IntegerToMachine { .. } => term.clone(),
        OldMachineTerm::BoolCast { value, .. } => {
            match normalize_condition_without_assumptions(value) {
                Some(value) => OldMachineTerm::constant(u32::from(value)),
                None => term.clone(),
            }
        }
        binary_term!(Int32, Add, left, right) => {
            bitvector32_add(normalize_bitvector(left), normalize_bitvector(right))
        }
        binary_term!(Int32, Subtract, left, right) => {
            bitvector32_subtract(normalize_bitvector(left), normalize_bitvector(right))
        }
        binary_term!(Int32, Multiply, left, right) => {
            bitvector32_multiply(normalize_bitvector(left), normalize_bitvector(right))
        }
        binary_term!(Int32, Divide, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_divide(left.clone(), right.clone())
                .unwrap_or_else(|_| binary_node!(Int32, Divide, Box::new(left), Box::new(right)))
        }
        binary_term!(Int32, Remainder, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_remainder(left.clone(), right.clone())
                .unwrap_or_else(|_| binary_node!(Int32, Remainder, Box::new(left), Box::new(right)))
        }
        binary_term!(Int32, ShiftLeft, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_shift_left(left.clone(), right.clone())
                .unwrap_or_else(|_| binary_node!(Int32, ShiftLeft, Box::new(left), Box::new(right)))
        }
        binary_term!(Int32, ShiftRight, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_shift_right(left.clone(), right.clone()).unwrap_or_else(|_| {
                binary_node!(Int32, ShiftRight, Box::new(left), Box::new(right))
            })
        }
        binary_term!(Int32, BitwiseAnd, left, right) => {
            bitvector32_and(normalize_bitvector(left), normalize_bitvector(right))
        }
        binary_term!(Int32, BitwiseOr, left, right) => {
            bitvector32_or(normalize_bitvector(left), normalize_bitvector(right))
        }
        binary_term!(Int32, BitwiseXor, left, right) => {
            bitvector32_xor(normalize_bitvector(left), normalize_bitvector(right))
        }
        unary_term!(Int32, BitwiseNot, value) => bitvector32_not(normalize_bitvector(value)),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => match normalize_condition_without_assumptions(condition) {
            Some(true) => normalize_bitvector(then_term),
            Some(false) => normalize_bitvector(else_term),
            None => OldMachineTerm::if_then_else_stored(
                condition.clone(),
                normalize_bitvector(then_term),
                normalize_bitvector(else_term),
            ),
        },
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => OldMachineTerm::range_fold(
            normalize_bitvector(start),
            normalize_bitvector(end),
            normalize_bitvector(initial),
            *accumulator,
            *item,
            normalize_bitvector(body),
        ),
        OldMachineTerm::PureFunctionApplication { name, arguments } => {
            OldMachineTerm::PureFunctionApplication {
                name: name.clone(),
                arguments: arguments.iter().map(normalize_bitvector).collect(),
            }
        }
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_)
        | OldMachineTerm::AlgebraicMatch { .. } => term.clone(),
        OldMachineTerm::MemoryLoad(memory, pointer, kind) => {
            OldMachineTerm::read_named(memory.clone(), pointer.clone(), *kind)
        }
        OldMachineTerm::IntegerAddress(_, _) => term.clone(),
        term => match (term.as_binary(), term.as_unary()) {
            (Some((op, left, right)), _) => {
                op.build(normalize_bitvector(left), normalize_bitvector(right))
            }
            (_, Some((op, value))) => op.build(normalize_bitvector(value)),
            _ => unreachable!("every other variant has its own arm"),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        IntegerRangeFoldIndex, IntegerTerm, MachineIntegerType, SharedIntegerRangeEndpoint,
        SharedMachineIntegerTerm,
    };
    use crate::surface::tests::raw_machine_comparison;

    mod scaling_tests {
        include!("../../scaling_tests/surface/checking/normalization/tests.rs");
    }

    #[test]
    fn normalize_undecided_scalar_conditions_without_export() {
        use crate::kernel::{
            ComparisonOperator, FloatClassification, FloatCondition, KernelTerm, KernelTermImport,
            KernelType, OverflowOperation,
        };
        let word = || Box::new(OldMachineTerm::Variable(Variable(982813)));
        let format = MachineIntegerType::Int32;
        let variable =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982813));
        let overflow = KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [variable.clone(), variable],
        );
        for root in [
            OldConditionTerm::Float32(FloatCondition::Comparison {
                operator: ComparisonOperator::Equal,
                left: word(),
                right: word(),
            }),
            OldConditionTerm::Float64(FloatCondition::Classification {
                classification: FloatClassification::Nan,
                value: word(),
            }),
        ]
        .iter()
        .map(|condition| KernelTermImport::default().condition(condition))
        .chain([
            overflow,
            StoredConditionTerm::variable(Variable(982814)).kernel_operand(),
        ]) {
            let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
            assert_eq!(normalize_condition_without_assumptions(&stored), None);
            assert!(!root.has_cached_native_argument());
        }
    }

    #[test]
    fn normalize_stored_word_comparisons_matches_the_written_formats() {
        use crate::kernel::{KernelTerm, KernelTermImport};
        use CompareRelation as Rel;
        use MachineIntegerType as Ty;

        let _session = crate::kernel::VerificationSession::enter();
        let word = OldMachineTerm::Variable(Variable(982815));
        let add = |left, right| binary_node!(Int32, Add, Box::new(left), Box::new(right));
        let cases = [
            (
                Ty::Int32,
                Rel::Equal,
                [add(word.clone(), OldMachineTerm::constant(0)), word.clone()],
                Some(true),
            ),
            (
                Ty::Int32,
                Rel::LessThan,
                [
                    add(
                        OldMachineTerm::constant(1),
                        OldMachineTerm::constant(u32::MAX - 2),
                    ),
                    OldMachineTerm::constant(0),
                ],
                Some(true),
            ),
            (
                Ty::Int32,
                Rel::LessEqual,
                [word.clone(), word.clone()],
                Some(true),
            ),
            (
                Ty::Int64,
                Rel::GreaterThan,
                [word.clone(), word.clone()],
                Some(false),
            ),
            (
                Ty::UInt32,
                Rel::GreaterEqual,
                [word.clone(), word.clone()],
                None,
            ),
            (Ty::UInt64, Rel::Equal, [word.clone(), word.clone()], None),
            (
                Ty::UInt8,
                Rel::LessEqual,
                [word.clone(), word.clone()],
                None,
            ),
            (Ty::Int128, Rel::Equal, [word.clone(), word], None),
            (
                Ty::Int32,
                Rel::LessThan,
                [
                    OldMachineTerm::constant(u32::MAX),
                    OldMachineTerm::constant(1),
                ],
                Some(true),
            ),
            (
                Ty::UInt64,
                Rel::LessThan,
                [
                    OldMachineTerm::uint64_constant(u64::MAX),
                    OldMachineTerm::uint64_constant(1),
                ],
                Some(false),
            ),
            (
                Ty::Int64,
                Rel::Equal,
                [
                    OldMachineTerm::int64_constant(-1),
                    OldMachineTerm::uint64_constant(u64::MAX),
                ],
                Some(true),
            ),
        ];
        for (format, relation, [left, right], expected) in cases {
            let mut import = KernelTermImport::for_exact_field_inputs();
            let root = KernelTerm::boolean_comparison_raw(
                format,
                relation,
                [&left, &right].map(|operand| import.machine(format, operand)),
            );
            let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
            let written = StoredConditionTerm::from_native_input(OldConditionTerm::Compare {
                format,
                relation,
                left: Box::new(left),
                right: Box::new(right),
            });
            assert_eq!(normalize_condition_without_assumptions(&stored), expected);
            assert_eq!(normalize_condition_without_assumptions(&written), expected);
            assert!(root.cached_condition_output().is_none());
        }
    }

    #[test]
    fn a_call_and_its_numeric_cast_stay_undecided_without_export() {
        use crate::kernel::{KernelTerm, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let root = KernelTerm::checked_call(KernelType::Bool, "undecided".into(), vec![]);
        let field = StoredConditionTerm::from_root(root.clone()).unwrap();
        assert_eq!(normalize_condition_without_assumptions(&field), None);
        let choice = KernelTerm::boolean_if_raw([
            KernelTerm::boolean_literal(true),
            KernelTerm::boolean_literal(false),
            root.clone(),
        ]);
        assert_eq!(
            normalize_condition_without_assumptions(
                &StoredConditionTerm::from_root(choice).unwrap()
            ),
            Some(false)
        );
        let comparison =
            KernelTerm::boolean_equal_raw([root.clone(), KernelTerm::boolean_literal(false)]);
        assert_eq!(
            normalize_condition_without_assumptions(
                &StoredConditionTerm::from_root(comparison).unwrap()
            ),
            None
        );
        let word = OldMachineTerm::BoolCast {
            to: MachineIntegerType::Int32,
            value: field,
        };
        assert_eq!(evaluate_bitvector_constant(&word), None);
        assert_eq!(normalize_bitvector(&word), word);
        assert!(root.cached_condition_output().is_none());
    }

    #[test]
    fn normalize_written_integer_literals_in_both_directions() {
        use crate::kernel::{IntegerComparisonOperator as Op, KernelTerm};
        for (operator, ascending, descending) in [
            (Op::Equal, false, false),
            (Op::NotEqual, true, true),
            (Op::LessThan, true, false),
            (Op::LessEqual, true, false),
            (Op::GreaterThan, false, true),
            (Op::GreaterEqual, false, true),
        ] {
            for (left, right, expected) in [(-3, 4, ascending), (4, -3, descending)] {
                let operands = [left, right].map(|n| KernelTerm::integer_literal(n.into()));
                let root = KernelTerm::integer_comparison(operator, operands).unwrap();
                let condition = StoredConditionTerm::from_root(root).unwrap();
                assert_eq!(
                    normalize_term(&Term::Condition(condition)),
                    Term::Condition(StoredConditionTerm::constant(expected))
                );
            }
        }
    }

    /// The equality-rewrite search visits premise orders depth first, and a
    /// goal it cannot close makes it visit all of them. Under an exhausted
    /// deadline it stops at its first node.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.8s in the parallel gate"]
    fn equality_rewrite_search_observes_the_deadline() {
        let variable = |index: u64| OldMachineTerm::Variable(Variable(93_400 + index));
        let count = 6;
        let sum = (1..count).fold(variable(0), |sum, index| {
            OldMachineTerm::add(sum, variable(index))
        });
        let goal = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &sum,
                &OldMachineTerm::constant(0),
            ),
            true,
        );
        let premises = (0..count)
            .map(|index| {
                let kernel = Proposition::condition_is(
                    raw_machine_comparison(
                        MachineIntegerType::Int32,
                        CompareRelation::Equal,
                        &variable(index),
                        &variable(100 + index),
                    ),
                    true,
                );
                let surface = SyntaxProposition::Comparison {
                    left: SyntaxTerm::IntegerLiteral(index.to_string()),
                    operator: ComparisonOperator::Equal,
                    right: SyntaxTerm::IntegerLiteral((100 + index).to_string()),
                };
                (kernel, surface)
            })
            .collect::<Vec<_>>();
        let available = premises
            .iter()
            .map(|(kernel, _)| kernel.clone())
            .collect::<Vec<_>>();
        let nodes = std::cell::Cell::new(0_usize);
        let closer = |_: &Proposition| {
            nodes.set(nodes.get() + 1);
            None
        };
        let unbounded =
            plan_explicit_equality_rewrites_from(&goal, &premises, &available, &|_| false, &closer);
        assert!(unbounded.is_none());
        assert!(
            nodes.get() > 1_000,
            "an unclosable goal visits every premise order: {} nodes",
            nodes.get()
        );
        nodes.set(0);
        let expired = crate::instrumentation::with_deadline(std::time::Duration::ZERO, || {
            plan_explicit_equality_rewrites_from(&goal, &premises, &available, &|_| false, &closer)
        });
        assert!(expired.is_none());
        assert_eq!(
            nodes.get(),
            0,
            "an exhausted deadline stops the search at once"
        );
    }

    #[test]
    fn registered_pointer_rewrite_uses_observed_state() {
        // Projected identity states have no target-cell content. Rewriting
        // the address must use the observed state, including its latest
        // overwrite, rather than inventing a disconnected target load.
        for (case, stored) in [(0, 17), (1, 29)] {
            let source = Address::symbolic(Variable(910_000 + case));
            let target = Address::new(
                AddressBase::Heap(920_000 + case),
                AddressOffset::constant(4),
            );
            let identity = crate::kernel::intern_memory(
                SymbolicMemory::new().with_block(format!("rewrite-origin-{case}"), 16),
            );
            let observed = crate::kernel::intern_memory(
                identity
                    .memory()
                    .clone()
                    .store(
                        target.clone(),
                        ProgramValue::Int32(OldMachineTerm::constant(17)),
                    )
                    .store(
                        target.clone(),
                        ProgramValue::Int32(OldMachineTerm::constant(stored)),
                    ),
            );
            let load = crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at((&identity).memory()),
                &source,
                crate::kernel::LoadKind::Int32,
                4,
                &crate::kernel::ProgramPoint::starting_at((&observed).memory()),
            );
            let goal = Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &OldMachineTerm::Variable(load),
                    &OldMachineTerm::constant(17),
                ),
                true,
            );
            let equality =
                Proposition::condition_is(OldConditionTerm::address_equal(source, target), true);
            let rewritten = rewrite_proposition_by_exact_equality(
                &goal,
                &equality,
                std::slice::from_ref(&equality),
            )
            .expect("rewrite the registered load at its observed state");
            // The rewritten goal reads the target at the observed state,
            // named as a read: the read-over-write authority relates it to
            // the latest overwrite stored there.
            let Some((_, _, [left, right], true)) = rewritten.written_machine_comparison() else {
                panic!("the rewrite keeps the comparison: {rewritten:?}");
            };
            assert_eq!(right, &OldMachineTerm::constant(17));
            assert_ne!(left, &OldMachineTerm::Variable(load));
            assert_eq!(
                crate::kernel::read_over_write_value(left),
                Some(OldMachineTerm::constant(stored))
            );
        }
    }

    #[test]
    fn pointer_rewrite_reaches_through_a_loaded_pointer() {
        // `w` is the pointer read from `source`. Rewriting `source` to
        // `target` rewrites the load `w` names, so a read through `w`
        // becomes a read through the pointer read from `target`.
        let source = Address::symbolic(Variable(930_000));
        let target = Address::new(AddressBase::Heap(930_001), AddressOffset::constant(0));
        let memory = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block(AddressBase::Heap(930_001), 16),
        );
        let loaded = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((&memory).memory()),
            &source,
            crate::kernel::LoadKind::Int32,
            8,
            &crate::kernel::ProgramPoint::starting_at((&memory).memory()),
        );
        let (target_loaded, _) =
            crate::kernel::load_variable_for_term(&crate::kernel::OldMachineTerm::read_named(
                crate::kernel::ProgramPoint::at(&memory),
                target.clone(),
                crate::kernel::LoadKind::Int32,
            ))
            .expect("the target read has a name");
        let read_through = |variable| {
            crate::kernel::OldMachineTerm::read_named(
                crate::kernel::ProgramPoint::at(&memory),
                Address::new(AddressBase::Symbolic(variable), AddressOffset::constant(8)),
                crate::kernel::LoadKind::Int32,
            )
        };
        let goal = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &read_through(loaded),
                &OldMachineTerm::constant(5),
            ),
            true,
        );
        let equality =
            Proposition::condition_is(OldConditionTerm::address_equal(source, target), true);
        let rewritten = rewrite_proposition_by_exact_equality(
            &goal,
            &equality,
            std::slice::from_ref(&equality),
        )
        .expect("rewrite through the loaded pointer");
        assert_eq!(
            rewritten,
            Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &read_through(target_loaded),
                    &OldMachineTerm::constant(5)
                ),
                true,
            )
        );
    }

    #[test]
    fn pointer_rewrite_changes_every_matching_field_load_at_one_state() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let source = Address::new(
            AddressBase::Symbolic(Variable(91)),
            AddressOffset::constant(0),
        );
        let target = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::Variable(Variable(92)), 4),
        );
        let field_load = |base: &Address, displacement| {
            crate::kernel::OldMachineTerm::read_named(
                crate::kernel::ProgramPoint::at(&memory),
                base.with_offset(AddressOffset::add(
                    base.offset.clone(),
                    AddressOffset::constant(displacement),
                )),
                crate::kernel::LoadKind::Int32,
            )
        };
        let equality = Proposition::condition_is(
            OldConditionTerm::address_equal(source.clone(), target.clone()),
            true,
        );
        let goal = Proposition::And(
            Box::new(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &field_load(&source, 4),
                    &field_load(&target, 4),
                ),
                true,
            )),
            Box::new(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &field_load(&source, 8),
                    &field_load(&target, 12),
                ),
                true,
            )),
        );
        assert!(
            rewrite_proposition_by_exact_equality(&goal, &equality, &[])
                .expect_err("the equality must be available")
                .contains("exact available fact")
        );
        let rewritten = rewrite_proposition_by_exact_equality(
            &goal,
            &equality,
            std::slice::from_ref(&equality),
        )
        .expect("one cited equality rewrites both field addresses");
        let expected = Proposition::And(
            Box::new(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &field_load(&target, 4),
                    &field_load(&target, 4),
                ),
                true,
            )),
            Box::new(Proposition::condition_is(
                raw_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    &field_load(&target, 8),
                    &field_load(&target, 12),
                ),
                true,
            )),
        );
        assert_eq!(rewritten, expected);
    }

    #[test]
    fn rewrite_uses_pointer_offset_equalities_inside_pointer_goals() {
        let left = AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(41)), 4);
        let right = AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(42)), 4);
        let equality = Proposition::condition_is(
            OldConditionTerm::AddressOffsetEqual(Box::new(left.clone()), Box::new(right.clone())),
            true,
        );
        let pointer = |offset| Address::new(AddressBase::ExternalArgument, offset);
        let null = Address::new("null".into(), AddressOffset::constant(0));
        let goal = Proposition::condition_is(
            OldConditionTerm::address_equal(pointer(left), null.clone()),
            true,
        );

        assert_eq!(
            rewrite_proposition_by_exact_equality(
                &goal,
                &equality,
                std::slice::from_ref(&equality),
            )
            .unwrap(),
            Proposition::condition_is(OldConditionTerm::address_equal(pointer(right), null), true,),
        );
    }

    #[test]
    fn rewrite_substitutes_index_and_base_equalities_inside_load_addresses() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let data = OldMachineTerm::Variable(Variable(51));
        let alias = OldMachineTerm::Variable(Variable(52));
        let index = OldMachineTerm::Variable(Variable(53));
        let pointer = |offset| Address::new(AddressBase::ExternalArgument, offset);
        let load = |offset| {
            crate::kernel::OldMachineTerm::read_named(
                crate::kernel::ProgramPoint::at(&memory),
                pointer(offset),
                crate::kernel::LoadKind::Int32,
            )
        };
        let data_offset = AddressOffset::scale_int32(data.clone(), 4);
        let alias_offset = AddressOffset::scale_int32(alias.clone(), 4);
        let indexed_offset = AddressOffset::add(
            data_offset.clone(),
            AddressOffset::scale_int32(index.clone(), 4),
        );
        let goal = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &load(indexed_offset),
                &load(alias_offset.clone()),
            ),
            true,
        );
        let index_is_zero = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &index,
                &OldMachineTerm::constant(0),
            ),
            true,
        );
        let data_is_alias = Proposition::condition_is(
            OldConditionTerm::AddressOffsetEqual(Box::new(data_offset), Box::new(alias_offset)),
            true,
        );
        let available = [index_is_zero.clone(), data_is_alias.clone()];

        let indexed =
            rewrite_proposition_by_exact_equality(&goal, &index_is_zero, &available).unwrap();
        let aliased =
            rewrite_proposition_by_exact_equality(&indexed, &data_is_alias, &available).unwrap();
        assert_eq!(normalize_proposition(&aliased), NormalizedProposition::True);
    }

    #[test]
    fn rewrite_substitutes_length_and_base_equalities_inside_memory_resources() {
        let source = OldMachineTerm::Variable(Variable(61));
        let target = OldMachineTerm::Variable(Variable(62));
        let source_len = OldMachineTerm::Variable(Variable(63));
        let target_len = OldMachineTerm::Variable(Variable(64));
        let fixed = Resource::Memory(MemoryRange::new(
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(OldMachineTerm::Variable(Variable(65)), 4),
            ),
            OldMachineTerm::constant(0),
            OldMachineTerm::constant(4),
        ));
        let range = |base: OldMachineTerm, end: OldMachineTerm| {
            Resource::Memory(MemoryRange::new(
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::scale_int32(base, 4),
                ),
                OldMachineTerm::constant(0),
                end,
            ))
        };
        let goal = Proposition::ResourceSeparate {
            left: Box::new(fixed.clone()),
            right: Box::new(range(source.clone(), source_len.clone())),
        };
        let length_equality = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &source_len,
                &target_len,
            ),
            true,
        );
        let base_equality = Proposition::condition_is(
            OldConditionTerm::AddressOffsetEqual(
                Box::new(AddressOffset::scale_int32(source.clone(), 4)),
                Box::new(AddressOffset::scale_int32(target.clone(), 4)),
            ),
            true,
        );
        let available = [length_equality.clone(), base_equality.clone()];

        let resized =
            rewrite_proposition_by_exact_equality(&goal, &length_equality, &available).unwrap();
        let replaced =
            rewrite_proposition_by_exact_equality(&resized, &base_equality, &available).unwrap();
        assert_eq!(
            replaced,
            Proposition::ResourceSeparate {
                left: Box::new(fixed),
                right: Box::new(match range(source, target_len) {
                    Resource::Memory(range) => Resource::Memory(range.with_base(Address::new(
                        AddressBase::ExternalArgument,
                        AddressOffset::scale_int32(target, 4)
                    ))),
                    _ => unreachable!(),
                }),
            }
        );
    }

    #[test]
    fn integer_observation_rewrite_requires_an_available_machine_equality() {
        let memory =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block("rewrite-cell", 4));
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let load = crate::kernel::OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(&memory),
            pointer,
            crate::kernel::LoadKind::Int32,
        );
        let observed = IntegerTerm::from_machine(MachineIntegerType::Int32, load.clone())
            .expect("a symbolic int32 load is a mathematical observation");
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(IntegerTerm::constant_i64(0).into(), observed.into()),
            true,
        );
        let equality = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &load,
                &OldMachineTerm::constant(0),
            ),
            true,
        );

        let error = rewrite_proposition_by_exact_equality(&goal, &equality, &[])
            .expect_err("an equality absent from the checked facts must be rejected");
        assert!(error.contains("exact available fact"), "{error}");
    }

    #[test]
    fn integer_range_fold_rewrite_changes_only_int32_endpoints() {
        let from = OldMachineTerm::Variable(Variable(71));
        let to = OldMachineTerm::Variable(Variable(72));
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("fold", 4));
        let body = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            crate::kernel::OldMachineTerm::read_named(
                crate::kernel::ProgramPoint::at(&memory),
                Address::new("fold".into(), AddressOffset::constant(0)),
                crate::kernel::LoadKind::Int32,
            ),
        ));
        let fold = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Int32 {
                start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0)),
                end: SharedIntegerRangeEndpoint::intern(from.clone()),
            },
            IntegerTerm::constant_i64(0),
            Variable(73),
            Variable(74),
            body.clone(),
        );
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(fold.clone().into(), IntegerTerm::constant_i64(0).into()),
            true,
        );
        let equality = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &from,
                &to,
            ),
            true,
        );
        let rewritten = rewrite_proposition_by_exact_equality(
            &goal,
            &equality,
            std::slice::from_ref(&equality),
        )
        .expect("a checked endpoint equality should rewrite the Int32 fold bound");
        let expected = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Int32 {
                start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0)),
                end: SharedIntegerRangeEndpoint::intern(to),
            },
            IntegerTerm::constant_i64(0),
            Variable(73),
            Variable(74),
            body,
        );
        assert_eq!(
            rewritten,
            Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(expected.into(), IntegerTerm::constant_i64(0).into()),
                true,
            )
        );
    }

    #[test]
    fn integer_range_fold_rewrite_rejects_missing_or_integer_bound_equalities() {
        let from = OldMachineTerm::Variable(Variable(81));
        let to = OldMachineTerm::Variable(Variable(82));
        let fold = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::var(Variable(81)).into(),
            },
            IntegerTerm::constant_i64(0),
            Variable(83),
            Variable(84),
            IntegerTerm::add(
                IntegerTerm::var(Variable(83)),
                IntegerTerm::var(Variable(84)),
            ),
        );
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(fold.into(), IntegerTerm::constant_i64(0).into()),
            true,
        );
        let equality = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &from,
                &to,
            ),
            true,
        );
        let missing = rewrite_proposition_by_exact_equality(&goal, &equality, &[])
            .expect_err("an absent endpoint equality must be rejected");
        assert!(missing.contains("exact available fact"), "{missing}");
        let unchanged = rewrite_proposition_by_exact_equality(
            &goal,
            &equality,
            std::slice::from_ref(&equality),
        )
        .expect_err("machine equality must not rewrite an Integer range bound");
        assert!(unchanged.contains("does not occur"), "{unchanged}");
    }

    #[test]
    fn integer_observation_rewrite_does_not_cross_memory_states() {
        let pointer = Address::new(
            AddressBase::Concrete("rewrite-cell".into()),
            AddressOffset::constant(0),
        );
        let first_memory = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("rewrite-cell", 4).store(
                pointer.clone(),
                ProgramValue::Int32(OldMachineTerm::constant(0)),
            ),
        );
        let second_memory = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block("rewrite-cell", 4).store(
                pointer.clone(),
                ProgramValue::Int32(OldMachineTerm::constant(7)),
            ),
        );
        assert_ne!(first_memory, second_memory);
        let first_load = crate::kernel::OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(&first_memory),
            pointer.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let second_load = crate::kernel::OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(&second_memory),
            pointer,
            crate::kernel::LoadKind::Int32,
        );
        let observed = IntegerTerm::from_machine(MachineIntegerType::Int32, second_load)
            .expect("a symbolic int32 load is a mathematical observation");
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .written(IntegerTerm::constant_i64(0).into(), observed.into()),
            true,
        );
        let equality = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &first_load,
                &OldMachineTerm::constant(0),
            ),
            true,
        );

        let error = rewrite_proposition_by_exact_equality(
            &goal,
            &equality,
            std::slice::from_ref(&equality),
        )
        .expect_err("a checked equality from another memory state must not rewrite this load");
        assert!(
            error.contains("does not occur in the current goal"),
            "{error}"
        );
    }
}

#[cfg(test)]
mod partial_arithmetic_tests {
    use super::*;

    #[test]
    fn unsigned_constant_division_and_remainder_leave_zero_undefined() {
        for operator in [
            crate::kernel::MachineBinaryOp::Divide,
            crate::kernel::MachineBinaryOp::Remainder,
        ] {
            for (divisor, expected) in [
                (0, None),
                (
                    2,
                    Some(if operator == crate::kernel::MachineBinaryOp::Divide {
                        2
                    } else {
                        1
                    }),
                ),
            ] {
                let term = OldMachineTerm::machine_binary(
                    crate::kernel::MachineIntegerType::UInt32,
                    operator,
                    OldMachineTerm::uint32_constant(5),
                    OldMachineTerm::uint32_constant(divisor),
                );
                assert_eq!(evaluate_bitvector_constant(&term), expected);
            }
        }
    }
}
