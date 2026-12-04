mod machine;
use super::*;
use crate::kernel::MachineIntegerType;
use crate::kernel::binary_node;
use crate::kernel::binary_term;
use crate::kernel::{
    BooleanOperandView, CompareRelation, IntegerComparisonOperator, KernelTerm, KernelTermNode,
    MachineOperandView, StoredConditionTerm, StoredMachineTerm,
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
        (Term::Bitvector32(left), Term::Bitvector32(right)) => {
            Some(normalized_word_constant(left)? == normalized_word_constant(right)?)
        }
        (Term::Condition(left), Term::Condition(right)) => Some(
            normalize_condition_without_assumptions(left)?
                == normalize_condition_without_assumptions(right)?,
        ),
        _ => None,
    }
}

fn normalized_word_constant(term: &StoredMachineTerm) -> Option<u32> {
    read_normalized_word_constant(&normalize_stored_bitvector(term))
}

fn read_normalized_word_constant(normalized: &StoredMachineTerm) -> Option<u32> {
    if normalized.root().is_some_and(machine::opaque_word) {
        return None;
    }
    let operand = normalized.operand_view();
    if let Some(bits) = operand.written_word32() {
        return Some(bits);
    }
    if let Some((_, guard)) = operand.boolean_conversion() {
        return normalize_condition_without_assumptions(&guard).map(u32::from);
    }
    // These are symbolic conversions even when their carrier is a word.
    if operand.cast().is_some()
        || operand.integer_conversion_destination().is_some()
        || operand.conditional_view().is_some()
        || operand.fold().is_some()
        || operand.counted_application().is_some()
        || operand.word_call().is_some()
    {
        return None;
    }
    evaluate_bitvector_constant(operand)
}

fn normalize_stored_bitvector(term: &StoredMachineTerm) -> StoredMachineTerm {
    if let Some(normalized) = term.producer_root().as_ref().and_then(machine::normalize) {
        return StoredMachineTerm::from_root(normalized).expect("machine conversion");
    }
    term.map_native(normalize_bitvector)
}

pub(in crate::surface) fn normalize_term(term: &Term) -> Term {
    match term {
        Term::ProgramValue(value) => {
            use crate::kernel::{ExecutionValue, ProgramType};
            let normalizes_word = matches!(
                value.program_type(),
                ProgramType::Int32 | ProgramType::Int64 | ProgramType::UInt64
            );
            if !normalizes_word
                && value
                    .root()
                    .is_some_and(KernelTerm::is_shared_machine_operand)
            {
                return term.clone();
            }
            let value = value.retained().numeric_value();
            if !normalizes_word {
                return Term::ProgramValue(value.into());
            }
            if let Some(root) = value.producer_root().as_ref().and_then(machine::normalize) {
                return Term::ProgramValue(ExecutionValue::Shared(root).into());
            }
            match value.old_form() {
                ProgramValue::Int32(word) => {
                    Term::ProgramValue(ProgramValue::Int32(normalize_bitvector(word)).into())
                }
                ProgramValue::Int64(word) => {
                    Term::ProgramValue(ProgramValue::Int64(normalize_bitvector(word)).into())
                }
                ProgramValue::UInt64(word) => {
                    Term::ProgramValue(ProgramValue::UInt64(normalize_bitvector(word)).into())
                }
                _ => term.clone(),
            }
        }
        Term::Bitvector32(value) => Term::Bitvector32(normalize_stored_bitvector(value)),
        Term::Condition(condition) => match normalize_condition_without_assumptions(condition) {
            Some(value) => Term::Condition(StoredConditionTerm::constant(value)),
            None => term.clone(),
        },
        _ => term.clone(),
    }
}

pub(in crate::surface) fn normalize_condition_without_assumptions(
    condition: &StoredConditionTerm,
) -> Option<bool> {
    let view = condition.operand_view();
    if view.pointer_values().is_some() {
        return crate::kernel::SelectedFacts::from_propositions(&[])
            .decide_selected_field(condition);
    }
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
                let (format, relation, operands) = view.comparison()?;
                return crate::kernel::machine_integer::comparison::literal_machine_comparison_value(
                    format, relation, operands,
                )
                .or_else(|| normalize_machine_comparison(format, relation, operands));
            }
            KernelTermNode::BoolIf { .. }
            | KernelTermNode::BoolEqual { .. }
            | KernelTermNode::AlgebraicEqual { .. } => {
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
    None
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
    operands: [MachineOperandView<'_>; 2],
) -> Option<bool> {
    use MachineIntegerType as Ty;
    let read_constant: fn(&StoredMachineTerm) -> Option<i128> = match (format, relation) {
        (Ty::Int32 | Ty::UInt32, CompareRelation::Equal) => {
            |term| read_normalized_word_constant(term).map(i128::from)
        }
        (Ty::Int32, _) => {
            |term| read_normalized_word_constant(term).map(|bits| i128::from(bits as i32))
        }
        (Ty::Int64, CompareRelation::Equal) => |term| {
            let view = term.operand_view();
            view.int64_constant()
                .map(|value| value as u64)
                .or_else(|| view.uint64_constant())
                .map(i128::from)
        },
        (Ty::Int64, _) => |term| term.operand_view().int64_constant().map(i128::from),
        (Ty::UInt64, relation) if relation != CompareRelation::Equal => {
            |term| term.operand_view().uint64_constant().map(i128::from)
        }
        _ => return None,
    };
    let normalize = |operand| match operand {
        MachineOperandView::Old(word) => {
            Some(StoredMachineTerm::new(format, normalize_bitvector(word)))
        }
        MachineOperandView::Shared(root) => {
            let field = StoredMachineTerm::from_root(root.clone())?;
            if matches!(
                root.node(),
                KernelTermNode::MachineLiteral(_) | KernelTermNode::Variable(_)
            ) {
                Some(field)
            } else {
                Some(normalize_stored_bitvector(&field))
            }
        }
    };
    let [left, right] = operands.map(normalize);
    let (left, right) = (left?, right?);
    if left == right {
        return Some(relation.holds(0, 0));
    }
    Some(relation.holds(read_constant(&left)?, read_constant(&right)?))
}

/// Evaluate only the selected branch of a conditional. A symbolic operand
/// or an undefined signed operation leaves the whole word undecided.
fn evaluate_bitvector_constant(operand: MachineOperandView<'_>) -> Option<u32> {
    use crate::kernel::MachineBinaryOp as Op;
    enum Work<'a> {
        Read(MachineOperandView<'a>),
        Cache(u64),
        Binary(MachineIntegerType, Op),
        Complement,
    }
    let mut pending = vec![Work::Read(operand)];
    let mut values = Vec::<u32>::new();
    let mut cache = crate::id_hash::U64Map::default();
    while let Some(work) = pending.pop() {
        match work {
            Work::Read(mut view) => {
                if let MachineOperandView::Shared(root) = view {
                    if let Some(bits) = cache.get(&root.id()) {
                        values.push(*bits);
                        continue;
                    }
                    pending.push(Work::Cache(root.id()));
                    if let Some(input) = root
                        .retained_machine_input()
                        .or_else(|| root.written_machine_input())
                    {
                        view = MachineOperandView::Old(input);
                    }
                }
                if matches!(view, MachineOperandView::Old(OldMachineTerm::SharedLeaf(_))) {
                    return None;
                }
                crate::instrumentation::record_deterministic_work(1);
                if let Some(bits) = view.written_word32() {
                    values.push(bits);
                } else if let Some((format, op, [left, right])) = view.binary() {
                    if format.format().bits() != 32 {
                        return None;
                    }
                    pending.extend([
                        Work::Binary(format, op),
                        Work::Read(right),
                        Work::Read(left),
                    ]);
                } else if let Some((format, _, child)) = view.unary() {
                    if format.format().bits() != 32 {
                        return None;
                    }
                    pending.extend([Work::Complement, Work::Read(child)]);
                } else if let Some((_, condition)) = view.boolean_conversion() {
                    values.push(u32::from(normalize_condition_without_assumptions(
                        &condition,
                    )?));
                } else if let Some((condition, [yes, no])) = view.conditional_view() {
                    let selected =
                        if normalize_condition_without_assumptions(&condition.stored_field())? {
                            yes
                        } else {
                            no
                        };
                    pending.push(Work::Read(selected));
                } else {
                    return None;
                }
            }
            Work::Cache(id) => {
                cache.insert(id, *values.last()?);
            }
            Work::Complement => {
                let operand = values.last_mut()?;
                *operand = !*operand;
            }
            Work::Binary(format, op) => {
                let right = values.pop()?;
                let left = values.pop()?;
                let signed = format == MachineIntegerType::Int32;
                let bits = match op {
                    Op::Add => left.wrapping_add(right),
                    Op::Subtract => left.wrapping_sub(right),
                    Op::Multiply => left.wrapping_mul(right),
                    Op::Divide if signed => (left as i32).checked_div(right as i32)? as u32,
                    Op::Remainder if signed => (left as i32).checked_rem(right as i32)? as u32,
                    Op::Divide => left.checked_div(right)?,
                    Op::Remainder => left.checked_rem(right)?,
                    Op::ShiftLeft => {
                        // Both word formats use the signed left-shift rule in Surface.
                        let positive = i32::try_from(left).ok()?;
                        let shifted = i64::from(positive) << bitvector32_shift_count(right)?;
                        i32::try_from(shifted).ok()? as u32
                    }
                    Op::ShiftRight if signed => {
                        ((left as i32) >> bitvector32_shift_count(right)?) as u32
                    }
                    Op::ShiftRight => left >> bitvector32_shift_count(right)?,
                    Op::BitwiseAnd => left & right,
                    Op::BitwiseOr => left | right,
                    Op::BitwiseXor => left ^ right,
                };
                values.push(bits);
            }
        }
    }
    values.pop()
}

pub(in crate::surface) fn normalize_bitvector(term: &OldMachineTerm) -> OldMachineTerm {
    match term {
        OldMachineTerm::SharedLeaf(_) => term.clone(),
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => term.clone(),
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
                .unwrap_or_else(|_| binary_node!(Int32, Divide, left, right))
        }
        binary_term!(Int32, Remainder, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_remainder(left.clone(), right.clone())
                .unwrap_or_else(|_| binary_node!(Int32, Remainder, left, right))
        }
        binary_term!(Int32, ShiftLeft, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_shift_left(left.clone(), right.clone())
                .unwrap_or_else(|_| binary_node!(Int32, ShiftLeft, left, right))
        }
        binary_term!(Int32, ShiftRight, left, right) => {
            let left = normalize_bitvector(left);
            let right = normalize_bitvector(right);
            bitvector32_shift_right(left.clone(), right.clone())
                .unwrap_or_else(|_| binary_node!(Int32, ShiftRight, left, right))
        }
        binary_term!(Int32, BitwiseAnd, left, right) => machine::normalize_written_bitwise(
            crate::kernel::MachineBinaryOp::BitwiseAnd,
            normalize_bitvector(left),
            normalize_bitvector(right),
        ),
        binary_term!(Int32, BitwiseOr, left, right) => machine::normalize_written_bitwise(
            crate::kernel::MachineBinaryOp::BitwiseOr,
            normalize_bitvector(left),
            normalize_bitvector(right),
        ),
        binary_term!(Int32, BitwiseXor, left, right) => machine::normalize_written_bitwise(
            crate::kernel::MachineBinaryOp::BitwiseXor,
            normalize_bitvector(left),
            normalize_bitvector(right),
        ),
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0 == crate::kernel::MachineIntegerType::Int32 =>
        {
            let value = unary.written_child();
            bitvector32_not(normalize_bitvector(value))
        }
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
        OldMachineTerm::RangeFold { .. } => {
            let root = crate::kernel::KernelTermImport::for_exact_field_inputs()
                .machine(MachineIntegerType::Int32, term);
            let result = machine::normalize(&root).expect("machine fold");
            crate::kernel::KernelTermExport::machine(&result).expect("normalized machine fold")
        }
        OldMachineTerm::PureFunctionApplication { name, arguments } => {
            OldMachineTerm::PureFunctionApplication {
                name: name.clone(),
                arguments: arguments.iter().map(normalize_bitvector).collect(),
            }
        }
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_)
        | OldMachineTerm::AlgebraicMatch { .. } => term.clone(),
        OldMachineTerm::MemoryLoad(..) => {
            let (cell, kind) = crate::kernel::MachineOperandView::Old(term)
                .written_cell()
                .expect("written load");
            cell.written_scalar(kind)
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
    fn normalization_borrows_written_reads_before_they_have_a_shared_result() {
        use crate::kernel::{AddressBase, AddressOffset, ExecutionState, LoadKind};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let first = ExecutionState::new().begin_function_entry_memory();
        let second = first.clone().begin_function_entry_memory();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let kind = LoadKind::of_type(format.program_type()).unwrap();
            let points = [&first, &second]
                .map(|state| state.program_point().point_for_read(&cell, kind).unwrap());
            assert_ne!(points[0].read_version_id(), points[1].read_version_id());
            for point in points {
                assert!(point.read_version_id().is_some());
                let word = OldMachineTerm::read_named(point.clone(), Box::new(cell.clone()), kind);
                let bits = StoredMachineTerm::new(format, word.clone());
                let value: crate::kernel::StoredProgramValue = format.value_from_term(word).into();
                assert!(bits.root().is_none());
                assert!(value.root().is_none());
                let normalized_bits = normalize_stored_bitvector(&bits);
                let Term::ProgramValue(normalized_value) =
                    normalize_term(&Term::ProgramValue(value.clone()))
                else {
                    panic!("the normalized read keeps its program carrier");
                };
                for root in [normalized_bits.root(), normalized_value.root()] {
                    let root = root.expect("retained normalization result");
                    let (read_point, address, read_kind) = root.borrowed_read_descriptor().unwrap();
                    assert_eq!(read_point.read_version_id(), point.read_version_id());
                    assert_eq!(address, &cell);
                    assert_eq!(read_kind, kind);
                    assert_eq!(
                        root.ty(),
                        &crate::kernel::KernelType::Program(format.program_type())
                    );
                    assert!(!root.has_cached_machine_leaf());
                }
                assert!(!bits.has_written_output());
                assert!(!value.retained().has_written_machine_output());
            }
        }
    }

    #[test]
    fn normalizing_a_negated_float_read_through_a_low_word_keeps_the_conversion_cold() {
        use crate::kernel::{
            ExecutionState, KernelFloatType, KernelTermExport, MachineCastSpelling,
        };
        use MachineIntegerType as T;

        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let cell = Address::symbolic(Variable(985_687));
        let name = StoredMachineTerm::read_at(&state, &cell, T::Int32);
        let (point, _, _) = name.root().unwrap().borrowed_read_descriptor().unwrap();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let read = KernelTerm::float_read(format, point.clone(), cell.shared().clone());
            let negated = KernelTerm::float_negate(format, read.clone()).unwrap();
            let converted = KernelTerm::numeric_float_convert(
                ProgramType::UInt64,
                format.program_type(),
                negated,
            )
            .unwrap();
            let root = KernelTerm::machine_cast_shared(
                MachineCastSpelling::UInt32From64,
                T::UInt64,
                T::UInt32,
                converted,
            );
            let stored = StoredMachineTerm::from_root(root).unwrap();
            let machine_exports = KernelTermExport::machine_export_count();
            let float_exports = KernelTermExport::float_export_count();
            let normalized = normalize_stored_bitvector(&stored);
            assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
            assert_eq!(KernelTermExport::float_export_count(), float_exports);
            let KernelTermNode::MachineCast { operand, .. } = normalized.root().unwrap().node()
            else {
                panic!("retained low-word cast");
            };
            let KernelTermNode::FloatConvert { operand, .. } = operand.node() else {
                panic!("normalized floating conversion");
            };
            let KernelTermNode::FloatNegate { operand } = operand.node() else {
                panic!("negated selected floating read");
            };
            assert_eq!(operand, &read);
            assert_eq!(
                normalized.old_form(),
                &normalize_bitvector(stored.old_form())
            );
        }
    }

    #[test]
    fn normalizing_numeric_conversions_keeps_the_selected_float_read() {
        use crate::kernel::{ExecutionState, KernelFloatType, KernelTermExport, LoadKind};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(985_686));
        let first = ExecutionState::new().begin_function_entry_memory();
        let second = first.clone().begin_function_entry_memory();
        let points = [&first, &second].map(|state| {
            let name = StoredMachineTerm::read_at(state, &cell, MachineIntegerType::Int32);
            name.root()
                .unwrap()
                .borrowed_read_descriptor()
                .unwrap()
                .0
                .clone()
        });
        assert_ne!(points[0].read_version_id(), points[1].read_version_id());
        let machine_exports = KernelTermExport::machine_export_count();
        let float_exports = KernelTermExport::float_export_count();
        for (format, kind) in [
            (KernelFloatType::Float32, LoadKind::Float32),
            (KernelFloatType::Float64, LoadKind::Float64),
        ] {
            for point in &points {
                let read = KernelTerm::float_read(format, point.clone(), cell.shared().clone());
                let converted = KernelTerm::numeric_float_convert(
                    ProgramType::UInt64,
                    format.program_type(),
                    read.clone(),
                )
                .unwrap();
                let stored = StoredMachineTerm::from_root(converted.clone()).unwrap();
                assert_eq!(normalize_stored_bitvector(&stored).root(), Some(&converted));
                let narrowed = KernelTerm::machine_cast_shared(
                    crate::kernel::MachineCastSpelling::UInt32From64,
                    MachineIntegerType::UInt64,
                    MachineIntegerType::UInt32,
                    converted.clone(),
                );
                let stored = StoredMachineTerm::from_root(narrowed.clone()).unwrap();
                assert_eq!(normalize_stored_bitvector(&stored).root(), Some(&narrowed));
                let KernelTermNode::FloatRead(read_cell) = read.node() else {
                    panic!("selected float read");
                };
                assert_eq!(
                    read_cell.parts().0.read_version_id(),
                    point.read_version_id()
                );
                assert_eq!(read_cell.parts().1, cell.shared());
                assert_eq!(format.load_kind(), kind);
                assert!(!converted.has_cached_native_argument());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
        assert_eq!(KernelTermExport::float_export_count(), float_exports);
    }

    #[test]
    fn normalizing_other_program_carriers_leaves_their_output_cold() {
        use crate::kernel::{
            ExecutionValue, KernelFloatType, KernelTermExport, KernelType, ProgramType,
            VerificationSession,
        };
        let _session = VerificationSession::enter();
        for (format, ty) in [
            (KernelFloatType::Float32, ProgramType::Float32),
            (KernelFloatType::Float64, ProgramType::Float64),
        ] {
            let variable = KernelTerm::variable(KernelType::Program(ty), Variable(985_682));
            let root = KernelTerm::float_negate(format, variable).unwrap();
            let term = Term::ProgramValue(ExecutionValue::Shared(root.clone()).into());
            let exports = KernelTermExport::float_export_count();
            let Term::ProgramValue(normalized) = normalize_term(&term) else {
                panic!("retained floating result");
            };
            assert_eq!(normalized.root(), Some(&root));
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!root.has_cached_native_argument());
        }
    }

    #[test]
    fn normalizing_a_wide_pointer_leaves_its_selected_count_cold() {
        use crate::kernel::{
            ExecutionValue, KernelTermExport, KernelType, ProgramType, VerificationSession,
        };

        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(985_684));
        let ProgramValue::Pointer(thin) =
            ProgramValue::typed_pointer(address, ProgramType::UInt8Pointer)
        else {
            panic!("thin pointer");
        };
        let format = MachineIntegerType::UInt64;
        let guard = KernelTerm::variable(KernelType::Bool, Variable(985_685));
        let count = KernelTerm::machine_if_shared(
            format,
            [
                guard,
                KernelTerm::written_machine_literal(format, 1),
                KernelTerm::written_machine_literal(format, 5),
            ],
        );
        let pointer = thin.shared().with_element_count(count.clone());
        let root = KernelTerm::shared_pointer_value(pointer);
        let term = Term::ProgramValue(ExecutionValue::Shared(root.clone()).into());
        let exports = KernelTermExport::machine_export_count();
        let Term::ProgramValue(normalized) = normalize_term(&term) else {
            panic!("retained wide pointer");
        };
        assert_eq!(normalized.root(), Some(&root));
        assert_eq!(root.pointer_payload().unwrap().len(), Some(&count));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!count.has_cached_machine_leaf());
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn normalizing_an_opaque_machine_call_keeps_its_argument_producer() {
        use crate::kernel::{ExecutionValue, KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelType::Program(ProgramType::Int32);
        let source = KernelTerm::variable(format.clone(), Variable(985_661));
        let call =
            KernelTerm::checked_call(format, "normalization_call".into(), vec![source.clone()]);
        let term = Term::ProgramValue(ExecutionValue::Shared(call.clone()).into());
        let exports = KernelTermExport::machine_export_count();
        let Term::ProgramValue(normalized) = normalize_term(&term) else {
            panic!("machine result")
        };
        assert_eq!(normalized.root(), Some(&call));
        assert_eq!(
            normalized_word_constant(&StoredMachineTerm::from_root(call.clone()).unwrap()),
            None
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!call.has_cached_native_argument());
        assert!(!source.has_cached_native_argument());
    }

    #[test]
    fn signed_product_and_shift_normalization_preserves_selected_read_and_literal_spelling() {
        use crate::kernel::{
            KernelMemoryRead, KernelTermExport, LoadKind, MachineBinaryOp as Op,
            MachineIntegerType as T,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new();
        let cell = Address::symbolic(Variable(985_680));
        let read = KernelMemoryRead::at(state.program_point(), &cell)
            .scalar_operand(T::Int32, LoadKind::Int32);
        let one = KernelTerm::int32_literal(1);
        let unsigned_one = KernelTerm::written_machine_literal(T::UInt32, 1);
        let zero = KernelTerm::int32_literal(0);
        let raw = |op, a, b| KernelTerm::machine_binary_shared(T::Int32, op, [a, b]);
        let reduced = |root: KernelTerm| {
            normalize_stored_bitvector(&StoredMachineTerm::from_root(root).unwrap())
                .root()
                .unwrap()
                .clone()
        };
        let exports = KernelTermExport::machine_export_count();
        for input in [
            raw(Op::Multiply, one.clone(), read.clone()),
            raw(Op::Multiply, read.clone(), unsigned_one.clone()),
            raw(Op::ShiftRight, read.clone(), zero.clone()),
        ] {
            assert_eq!(reduced(input), read);
        }
        for input in [
            raw(Op::Multiply, unsigned_one, read.clone()),
            raw(Op::ShiftLeft, read.clone(), zero),
            raw(Op::ShiftRight, read.clone(), KernelTerm::int32_literal(32)),
            raw(
                Op::ShiftLeft,
                KernelTerm::int32_literal(i32::MAX as u32),
                one,
            ),
        ] {
            assert_eq!(reduced(input.clone()), input);
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_native_argument());
    }

    #[test]
    fn bitwise_normalization_keeps_both_read_points_and_literal_spelling() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op, MachineIntegerType as T};
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new();
        let cell = Address::symbolic(Variable(985_683));
        let later = state
            .clone()
            .with_memory(state.memory().clone().store(cell.clone(), int32(1)));
        let read = |state| {
            StoredMachineTerm::read_at(state, &cell, T::Int32)
                .root()
                .unwrap()
                .clone()
        };
        let a = read(&state);
        let b = read(&later);
        assert_ne!(a, b);
        let raw = |op, left, right| KernelTerm::machine_binary_shared(T::Int32, op, [left, right]);
        let normalize = |root| {
            normalize_stored_bitvector(&StoredMachineTerm::from_root(root).unwrap())
                .root()
                .unwrap()
                .clone()
        };
        let exports = KernelTermExport::machine_export_count();
        for op in [Op::BitwiseAnd, Op::BitwiseOr, Op::BitwiseXor] {
            let identity = if op == Op::BitwiseAnd { u32::MAX } else { 0 };
            let unsigned = KernelTerm::written_machine_literal(T::UInt32, u128::from(identity));
            assert_eq!(normalize(raw(op, a.clone(), unsigned.clone())), a);
            let written = raw(op, unsigned, a.clone());
            assert_eq!(normalize(written.clone()), written);
            let pair = raw(op, b.clone(), a.clone());
            assert_eq!(normalize(pair.clone()), pair);
            let expected = if op == Op::BitwiseXor {
                KernelTerm::int32_literal(0)
            } else {
                b.clone()
            };
            assert_eq!(normalize(raw(op, b.clone(), b.clone())), expected);
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!a.has_cached_native_argument());
        assert!(!b.has_cached_native_argument());
    }

    #[test]
    fn narrow_operator_normalization_keeps_selected_reads_and_matches_written_folds() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op, MachineIntegerType as T};

        let _session = crate::kernel::VerificationSession::enter();
        let first = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let second = first.clone().begin_function_entry_memory();
        let cell = Address::symbolic(Variable(985_694));
        for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
            let literal = |bits| KernelTerm::written_machine_literal(format, bits);
            let binary = |operator, left, right| {
                KernelTerm::machine_binary_shared(format, operator, [left, right])
            };
            let field = |root| StoredMachineTerm::from_root(root).expect("narrow machine root");
            let [first_read, second_read] = [&first, &second].map(|state| {
                StoredMachineTerm::read_at(state, &cell, format)
                    .root()
                    .expect("retained read")
                    .clone()
            });
            assert_ne!(first_read, second_read);
            let exports = KernelTermExport::machine_export_count();
            for preserved in [&first_read, &second_read] {
                let term = field(binary(Op::Add, preserved.clone(), literal(1)));
                assert_eq!(normalize_stored_bitvector(&term).root(), term.root());
                assert!(!term.has_written_output());
                assert!(!preserved.has_cached_native_argument());
                assert!(!preserved.has_cached_machine_leaf());
            }
            let refused = field(binary(
                Op::ShiftLeft,
                literal(1),
                KernelTerm::int32_literal(format.format().bits()),
            ));
            assert_eq!(normalize_stored_bitvector(&refused).root(), refused.root());
            assert!(!refused.has_written_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);

            for (op, left, right, written_right) in [
                (
                    Op::Add,
                    literal(format.format().mask()),
                    literal(3),
                    OldMachineTerm::literal_word(format, 3),
                ),
                (
                    Op::ShiftLeft,
                    literal(format.format().mask()),
                    KernelTerm::int32_literal(2),
                    OldMachineTerm::constant(2),
                ),
            ] {
                let normalized = normalize_stored_bitvector(&field(binary(op, left, right)));
                let word = OldMachineTerm::written_binary(
                    format,
                    op,
                    OldMachineTerm::literal_word(format, format.format().mask()),
                    written_right,
                );
                assert_eq!(normalized.old_form(), &normalize_bitvector(&word));
            }
        }
    }

    #[test]
    fn typed_operator_normalization_preserves_selected_reads_and_matches_written_reductions() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op, MachineIntegerType as T};
        let _session = crate::kernel::VerificationSession::enter();
        let first = crate::kernel::ExecutionState::new();
        let cell = Address::symbolic(Variable(985_693));
        let last = first
            .clone()
            .with_memory(first.memory().clone().store(cell.clone(), int32(7)));
        for ty in [T::UInt32, T::Int64, T::UInt64] {
            let read = |state| {
                StoredMachineTerm::read_at(state, &cell, ty)
                    .root()
                    .unwrap()
                    .clone()
            };
            let (a, b) = (read(&first), read(&last));
            let literal = |n| KernelTerm::written_machine_literal(ty, n);
            let binary = |op, a: &KernelTerm, b: &KernelTerm| {
                KernelTerm::machine_binary_shared(ty, op, [a.clone(), b.clone()])
            };
            let complement = |value| {
                KernelTerm::machine_unary_shared(
                    ty,
                    crate::kernel::MachineUnaryOp::BitwiseNot,
                    value,
                )
            };
            let field = |root| StoredMachineTerm::from_root(root).unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert_ne!(a, b);
            for source in [&a, &b] {
                let product = field(binary(Op::Multiply, source, &literal(1)));
                assert_eq!(normalize_stored_bitvector(&product).root(), Some(source));
                assert!(!product.root().unwrap().has_cached_machine_leaf());
            }
            let both = field(binary(Op::Subtract, &a, &b));
            let reduced = normalize_stored_bitvector(&both);
            assert_eq!(reduced.root(), both.root());
            assert!(!a.has_cached_machine_leaf() && !b.has_cached_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            for raw in [
                complement(complement(a.clone())),
                binary(
                    Op::BitwiseAnd,
                    &binary(Op::BitwiseOr, &a, &literal(4)),
                    &literal(7),
                ),
                binary(Op::Add, &a, &literal(0)),
                binary(Op::Subtract, &a, &a),
                binary(Op::Divide, &literal(7), &literal(0)),
                binary(Op::ShiftLeft, &literal(1), &KernelTerm::int32_literal(64)),
                binary(Op::ShiftRight, &literal(13), &KernelTerm::int32_literal(1)),
                complement(literal(0)),
            ] {
                let original = field(raw);
                let exports = KernelTermExport::machine_export_count();
                let result = normalize_stored_bitvector(&original);
                assert!(result.root().is_some());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(
                    result.old_form(),
                    &normalize_bitvector(original.old_form()),
                    "{ty:?}"
                );
            }
        }
    }

    #[test]
    fn sum_cancellation_keeps_the_remaining_read_and_written_operand_order() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op, MachineIntegerType as T};

        let _session = crate::kernel::VerificationSession::enter();
        let first = crate::kernel::ExecutionState::new();
        let cell = Address::symbolic(Variable(985_691));
        let last = first
            .clone()
            .with_memory(first.memory().clone().store(cell.clone(), int32(1)));
        let read = |state| {
            StoredMachineTerm::read_at(state, &cell, T::Int32)
                .root()
                .unwrap()
                .clone()
        };
        let (a, b) = (read(&first), read(&last));
        assert_ne!(a, b);
        let signed = KernelTerm::int32_literal(3);
        let unsigned = KernelTerm::written_machine_literal(T::UInt32, 3);
        let zero = KernelTerm::int32_literal(0);
        let add = |a: &KernelTerm, b: &KernelTerm| {
            KernelTerm::machine_binary_shared(T::Int32, Op::Add, [a.clone(), b.clone()])
        };
        let sub = |a: &KernelTerm, b: &KernelTerm| {
            KernelTerm::machine_binary_shared(T::Int32, Op::Subtract, [a.clone(), b.clone()])
        };
        let reduced = |term| {
            normalize_stored_bitvector(&StoredMachineTerm::from_root(term).unwrap())
                .root()
                .unwrap()
                .clone()
        };
        let exports = KernelTermExport::machine_export_count();
        for sum in [add(&a, &b), add(&b, &a)] {
            assert_eq!(reduced(sub(&sum, &a)), b);
            assert_eq!(reduced(sub(&sum, &b)), a);
            assert_eq!(reduced(sub(&a, &sum)), sub(&zero, &b));
            assert_eq!(reduced(add(&sub(&zero, &a), &sum)), b);
            assert_eq!(reduced(add(&sum, &sub(&zero, &b))), a);
        }
        for left in [add(&a, &signed), add(&signed, &a)] {
            for right in [add(&b, &signed), add(&signed, &b)] {
                assert_eq!(reduced(sub(&left, &right)), sub(&a, &b));
            }
        }
        let offset = sub(&b, &signed);
        assert_eq!(reduced(add(&offset, &unsigned)), b);
        assert_eq!(reduced(add(&signed, &offset)), b);
        let written = add(&unsigned, &offset);
        assert_eq!(reduced(written.clone()), written);
        assert_eq!(reduced(sub(&b, &a)), sub(&b, &a));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for root in [&a, &b] {
            assert!(!root.has_cached_native_argument());
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn complement_normalization_selects_the_read_under_a_double_complement() {
        use crate::kernel::{KernelTermExport, MachineIntegerType as T, MachineUnaryOp};
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new();
        let cell = Address::symbolic(Variable(985_686));
        let read = StoredMachineTerm::read_at(&state, &cell, T::Int32)
            .root()
            .unwrap()
            .clone();
        let complement =
            |value| KernelTerm::machine_unary_shared(T::Int32, MachineUnaryOp::BitwiseNot, value);
        let single = complement(read.clone());
        let literal = KernelTerm::written_machine_literal(T::UInt32, 0x8000_0000);
        let exports = KernelTermExport::machine_export_count();
        for (written, expected) in [
            (single.clone(), single.clone()),
            (complement(single), read.clone()),
            (complement(literal), KernelTerm::int32_literal(0x7fff_ffff)),
        ] {
            let field = StoredMachineTerm::from_root(written).unwrap();
            assert_eq!(normalize_stored_bitvector(&field).root(), Some(&expected));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_native_argument());
        assert!(!read.has_cached_machine_leaf());
    }

    #[test]
    fn a_symbolic_word_constant_checks_the_selected_branch_without_export() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op, MachineIntegerType as T};
        let _session = crate::kernel::VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new();
        let cell = Address::symbolic(Variable(985_687));
        let read = StoredMachineTerm::read_at(&state, &cell, T::Int32)
            .root()
            .unwrap()
            .clone();
        let one = KernelTerm::int32_literal(1);
        let symbolic = KernelTerm::machine_binary_shared(
            T::Int32,
            Op::Multiply,
            [read.clone(), KernelTerm::int32_literal(3)],
        );
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            read_normalized_word_constant(&StoredMachineTerm::from_root(symbolic.clone()).unwrap()),
            None
        );
        for (truth, expected) in [(true, Some(1)), (false, None)] {
            let choice = KernelTerm::machine_if_shared(
                T::Int32,
                [
                    KernelTerm::boolean_literal(truth),
                    one.clone(),
                    symbolic.clone(),
                ],
            );
            assert_eq!(
                evaluate_bitvector_constant(MachineOperandView::Shared(&choice)),
                expected
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!read.has_cached_native_argument());
        assert!(!read.has_cached_machine_leaf());
    }

    #[test]
    fn signed_division_normalization_keeps_the_selected_child_and_invalid_divisors() {
        use crate::kernel::{KernelTermExport, MachineBinaryOp as Op};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let left = KernelTerm::variable(
            crate::kernel::KernelType::Program(ProgramType::Int32),
            Variable(985_679),
        );
        let one = KernelTerm::int32_literal(1);
        let choice = KernelTerm::machine_if_shared(
            format,
            [
                KernelTerm::boolean_literal(false),
                KernelTerm::int32_literal(9),
                left.clone(),
            ],
        );
        let calculate = |op, a, b| {
            let root = KernelTerm::machine_binary_shared(format, op, [a, b]);
            let captured = StoredMachineTerm::from_root(root).unwrap();
            normalize_stored_bitvector(&captured)
                .root()
                .unwrap()
                .clone()
        };
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(calculate(Op::Divide, choice.clone(), one.clone()), left);
        assert_eq!(
            calculate(Op::Remainder, choice.clone(), one),
            KernelTerm::int32_literal(0)
        );
        for op in [Op::Divide, Op::Remainder] {
            for (a, b) in [
                (choice.clone(), KernelTerm::int32_literal(0)),
                (
                    KernelTerm::int32_literal(i32::MIN as u32),
                    KernelTerm::int32_literal(u32::MAX),
                ),
            ] {
                let expected_left = if a == choice { left.clone() } else { a.clone() };
                assert_eq!(
                    calculate(op, a, b.clone()),
                    KernelTerm::machine_binary_shared(format, op, [expected_left, b])
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!left.has_cached_native_argument());
    }

    #[test]
    fn normalizing_a_word_call_keeps_selected_and_repeated_arguments() {
        use crate::kernel::{KernelTermExport, KernelType};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let first =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(985_662));
        let other =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(985_663));
        let choice = KernelTerm::machine_if_shared(
            format,
            [
                KernelTerm::boolean_literal(false),
                other.clone(),
                first.clone(),
            ],
        );
        let call = KernelTerm::machine_word_call(
            format,
            "word_selection".into(),
            vec![choice.clone(), other.clone(), choice],
        );
        let exports = KernelTermExport::machine_export_count();
        let output =
            normalize_stored_bitvector(&StoredMachineTerm::from_root(call.clone()).unwrap());
        let KernelTermNode::MachineWordCall { name, arguments } = output.root().unwrap().node()
        else {
            panic!("word call")
        };
        assert_eq!(name, "word_selection");
        assert_eq!(arguments, &[first.clone(), other, first]);
        assert_eq!(read_normalized_word_constant(&output), None);
        assert!(!call.has_cached_native_argument());
        assert!(!output.root().unwrap().has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn selected_written_observation_normalizes_without_building_output() {
        use crate::kernel::{
            KernelTermExport, KernelType, MachineBinaryOp, ProgramType, SharedMachineIntegerTerm,
            VerificationSession,
        };

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = Variable(983_405);
        let word = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::Add,
            OldMachineTerm::var(variable),
            OldMachineTerm::constant(0),
        );
        let observed = KernelTerm::machine_observation_leaf(
            format,
            SharedMachineIntegerTerm::intern(format, word),
        );
        let guard = KernelTerm::boolean_literal(true);
        let choice = KernelTerm::machine_if_shared(
            format,
            [guard, observed.clone(), KernelTerm::int32_literal(3)],
        );
        let exports = KernelTermExport::machine_export_count();
        let output = normalize_stored_bitvector(&StoredMachineTerm::from_root(choice).unwrap());
        let expected = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        assert_eq!(output.root(), Some(&expected));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!observed.has_cached_native_argument());
    }

    #[test]
    fn machine_fold_normalization_preserves_outer_seed_and_both_callback_variables() {
        use crate::kernel::{
            KernelFold, KernelFoldIndex, KernelTermExport, KernelType, ProgramType,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let word =
            |variable| KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        let acc = Variable(983401);
        let item = Variable(983402);
        let choose = |yes, no| {
            KernelTerm::machine_if_shared(
                MachineIntegerType::Int32,
                [KernelTerm::boolean_literal(true), yes, no],
            )
        };
        let start = word(Variable(983400));
        let seed = word(item);
        let inner = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(983403),
            Variable(983404),
            [
                word(item),
                KernelTerm::int32_literal(8),
                word(acc),
                word(Variable(983404)),
            ],
        )
        .unwrap()
        .into_term();
        let make = |start, seed, body| {
            KernelFold::new(
                KernelFoldIndex::Int32,
                acc,
                item,
                [start, KernelTerm::int32_literal(6), seed, body],
            )
            .unwrap()
            .into_term()
        };
        let original = make(
            choose(start.clone(), word(Variable(983405))),
            choose(seed.clone(), word(Variable(983406))),
            choose(inner.clone(), word(Variable(983407))),
        );
        let expected = make(start, seed, inner);
        let before = KernelTermExport::machine_export_count();
        let result = normalize_stored_bitvector(&StoredMachineTerm::from_root(original).unwrap());
        assert_eq!(result.root(), Some(&expected));
        assert_eq!(read_normalized_word_constant(&result), None);
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn program_cast_and_conditional_keep_the_written_narrow_or_wide_result() {
        use crate::kernel::{ExecutionValue, KernelTermExport, KernelType, MachineCastSpelling};

        let _session = crate::kernel::VerificationSession::enter();
        for format in crate::kernel::machine_integer::FORMATS {
            if matches!(
                format,
                MachineIntegerType::Int32 | MachineIntegerType::Int64 | MachineIntegerType::UInt64
            ) {
                continue;
            }
            let guard = KernelTerm::boolean_literal(true);
            let integer =
                KernelTerm::integer_to_machine(format, KernelTerm::integer_literal(257.into()))
                    .unwrap();
            let boolean = KernelTerm::bool_cast(format, guard.clone()).unwrap();
            let cast = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                MachineIntegerType::Int32,
                format,
                KernelTerm::variable(
                    KernelType::Program(MachineIntegerType::Int32.program_type()),
                    Variable(1_006_680),
                ),
            );
            let choice =
                KernelTerm::machine_if_shared(format, [guard, cast.clone(), boolean.clone()]);
            for root in [integer, boolean, cast, choice] {
                let term = Term::ProgramValue(ExecutionValue::Shared(root.clone()).into());
                let exports = KernelTermExport::machine_export_count();
                let Term::ProgramValue(value) = normalize_term(&term) else {
                    unreachable!()
                };
                assert_eq!(value.root(), Some(&root));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn stored_cast_normalization_preserves_the_written_conversion_rule() {
        use crate::kernel::{KernelTermExport, KernelTermImport, MachineCastSpelling as Cast};
        use MachineIntegerType as Ty;
        use OldMachineTerm as Old;

        let _session = crate::kernel::VerificationSession::enter();
        let word = Old::var(Variable(982817));
        let widened = Old::legacy_cast(Cast::UInt64From32, Box::new(word.clone()));
        for (spelling, from, to, operand, expected) in [
            (
                Cast::Int64From32,
                Ty::Int32,
                Ty::Int64,
                Old::constant(u32::MAX),
                Old::int64_constant(-1),
            ),
            (
                Cast::Int64FromUInt32,
                Ty::UInt32,
                Ty::Int64,
                Old::uint32_constant(u32::MAX),
                Old::int64_constant(i64::from(u32::MAX)),
            ),
            (
                Cast::UInt64FromInt32,
                Ty::Int32,
                Ty::UInt64,
                Old::constant(u32::MAX),
                Old::uint64_constant(u64::MAX),
            ),
            (
                Cast::UInt64FromInt64,
                Ty::Int64,
                Ty::UInt64,
                Old::int64_constant(-1),
                Old::uint64_constant(u64::MAX),
            ),
            (
                Cast::UInt32From64,
                Ty::UInt64,
                Ty::UInt32,
                Old::uint64_constant(0x1_0000_0009),
                Old::constant(9),
            ),
            (
                Cast::UInt32From64,
                Ty::UInt64,
                Ty::UInt32,
                widened.clone(),
                word,
            ),
            (
                Cast::Generic,
                Ty::UInt64,
                Ty::UInt32,
                widened.clone(),
                Old::cast_node(Cast::Generic, Ty::UInt64, Ty::UInt32, widened),
            ),
        ] {
            let written = Old::cast_node(spelling, from, to, operand);
            let root = KernelTermImport::for_exact_field_inputs().machine(to, &written);
            let stored = StoredMachineTerm::from_root(root.clone()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let normalized = normalize_stored_bitvector(&stored);
            assert!(normalized.root().is_some());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(normalized.old_form(), &expected);
            assert_eq!(normalize_bitvector(&written), expected);
        }
    }

    #[test]
    fn machine_identity_normalization_keeps_a_retained_read_in_its_call() {
        use crate::kernel::{
            ExecutionState, KernelMemoryRead, KernelTermExport, LoadKind, MachineBinaryOp as Op,
            ProgramType, ProgramValue, SymbolicMemory, VerificationSession,
        };

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let cell = Address::new("local:normalized-read".into(), AddressOffset::constant(0));
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(cell.base.clone(), 4));
        let written = start.clone().with_memory(start.memory().clone().store(
            cell.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(7)),
        ));
        let point = written
            .program_point()
            .indexed_typed_version(&cell, ProgramType::Int32)
            .expect("the selected read version");
        let read =
            KernelMemoryRead::at(point.clone(), &cell).scalar_operand(format, LoadKind::Int32);
        let term = |arguments| KernelTerm::machine_word_call(format, "held_read".into(), arguments);
        let wanted = term(vec![read.clone()]);
        let mut operations = Vec::new();
        for (operator, bits, reversed) in [
            (Op::Add, 0, false),
            (Op::Add, 0, true),
            (Op::Subtract, 0, false),
            (Op::Multiply, 1, false),
            (Op::Multiply, 1, true),
        ] {
            let literal = KernelTerm::int32_literal(bits);
            let [left, right] = if reversed {
                [literal, read.clone()]
            } else {
                [read.clone(), literal]
            };
            let operation = KernelTerm::machine_binary_shared(format, operator, [left, right]);
            let stored = StoredMachineTerm::from_root(term(vec![operation.clone()])).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let normalized = normalize_stored_bitvector(&stored);
            assert_eq!(normalized.root(), Some(&wanted));
            let KernelTermNode::MachineWordCall { arguments, .. } =
                normalized.root().unwrap().node()
            else {
                panic!("the normalized call");
            };
            let (selected, address, kind) = MachineOperandView::Shared(&arguments[0])
                .written_read_point()
                .expect("the retained read");
            assert_eq!(selected.read_version_id(), point.read_version_id());
            assert_eq!(address, cell);
            assert_eq!(kind, LoadKind::Int32);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!operation.has_cached_native_argument());
            assert!(!operation.has_cached_machine_leaf());
            assert!(!read.has_cached_native_argument());
            operations.push(operation);
        }
        let operand = OldMachineTerm::read_named(point, cell, LoadKind::Int32);
        for operation in operations {
            let stored = StoredMachineTerm::from_root(operation).unwrap();
            assert_eq!(normalize_bitvector(stored.old_form()), operand);
        }
    }

    #[test]
    fn comparisons_normalize_selected_machine_arms_without_exporting_the_predicate() {
        use crate::kernel::{KernelTermExport, KernelType, VerificationSession};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let guard = KernelTerm::variable(KernelType::Bool, Variable(982827));
        let three = KernelTerm::int32_literal(3);
        let seven = KernelTerm::int32_literal(7);
        for (guard, expected) in [
            (KernelTerm::boolean_literal(true), Some(true)),
            (KernelTerm::boolean_literal(false), Some(false)),
            (guard, None),
        ] {
            let choice =
                KernelTerm::machine_if_shared(format, [guard, three.clone(), seven.clone()]);
            let condition = StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [&choice, &seven].map(MachineOperandView::Shared),
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                normalize_condition_without_assumptions(&condition),
                expected
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn boolean_cast_normalization_keeps_the_word_spelling_and_selected_guard() {
        use crate::kernel::{KernelTermExport, KernelType, VerificationSession};
        let _session = VerificationSession::enter();
        let flag = KernelTerm::variable(KernelType::Bool, Variable(982819));
        for destination in [MachineIntegerType::UInt8, MachineIntegerType::Int64] {
            for (guard, expected) in [
                (KernelTerm::boolean_literal(false), Some(0)),
                (KernelTerm::boolean_literal(true), Some(1)),
                (flag.clone(), None),
            ] {
                let cast = KernelTerm::bool_cast(destination, guard.clone()).unwrap();
                let field = StoredMachineTerm::from_root(cast.clone()).unwrap();
                let exports = KernelTermExport::machine_export_count();
                let normalized = normalize_stored_bitvector(&field);
                let root = normalized.root().unwrap();
                assert_eq!(root.ty(), cast.ty());
                assert_eq!(normalized_word_constant(&field), expected);
                match expected {
                    Some(bits) => assert_eq!(
                        normalized.operand_view().literal(),
                        Some(OldMachineTerm::constant(bits))
                    ),
                    None => assert_eq!(root, &cast),
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn normalize_undecided_scalar_conditions_without_export() {
        use crate::kernel::{
            ComparisonOperator, FloatClassification, FloatCondition, KernelTerm, KernelType,
            OverflowOperation,
        };
        let word = || Box::new(OldMachineTerm::var(Variable(982813)));
        let format = MachineIntegerType::Int32;
        let variable =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982813));
        let overflow = KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [variable.clone(), variable],
        );
        for root in [
            crate::kernel::KernelFloatType::Float32.written_predicate(
                &FloatCondition::Comparison {
                    operator: ComparisonOperator::Equal,
                    left: word(),
                    right: word(),
                },
            ),
            crate::kernel::KernelFloatType::Float64.written_predicate(
                &FloatCondition::Classification {
                    classification: FloatClassification::Nan,
                    value: word(),
                },
            ),
        ]
        .iter()
        .map(StoredConditionTerm::kernel_operand)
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
    fn raw_comparison_normalization_keeps_both_selected_read_points_cold() {
        use crate::kernel::{
            ExecutionState, KernelTermExport, LoadKind, ProgramPoint, ProgramValue, SymbolicMemory,
            VerificationSession,
        };
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let cell = Address::symbolic(Variable(982831));
        let state = ExecutionState::at_point(&ProgramPoint::starting_at(&SymbolicMemory::new()));
        let next = state.clone().with_memory(state.memory().clone().store(
            cell.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(3)),
        ));
        let states = [&state, &next];
        let points = states.map(|state| state.program_point().id().expect("recorded test point"));
        assert_ne!(points[0], points[1]);
        let reads = states.map(|state| StoredMachineTerm::read_at(state, &cell, format));
        for (right, expected) in [(0, Some(true)), (1, None)] {
            let condition = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [0, right].map(|i| reads[i].root().unwrap().clone()),
            );
            let field = StoredConditionTerm::from_root(condition.clone()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(normalize_condition_without_assumptions(&field), expected);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!condition.has_cached_machine_leaf());
            let (_, _, operands) = field.producer_view().comparison().unwrap();
            for (operand, i) in operands.into_iter().zip([0, right]) {
                let (point, address, kind) = operand.written_read_parts().unwrap();
                assert_eq!(point.read_version_id(), Some(points[i]));
                assert_eq!(address, &cell);
                assert_eq!(kind, LoadKind::Int32);
                assert!(!reads[i].root().unwrap().has_cached_machine_leaf());
            }
        }
    }

    #[test]
    fn normalize_stored_word_comparisons_matches_the_written_formats() {
        use crate::kernel::{KernelTerm, KernelTermImport};
        use CompareRelation as Rel;
        use MachineIntegerType as Ty;

        let _session = crate::kernel::VerificationSession::enter();
        let word = OldMachineTerm::var(Variable(982815));
        let add = |left, right| binary_node!(Int32, Add, left, right);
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
            let written = crate::kernel::StoredConditionTerm::written_machine_comparison(
                format,
                relation,
                [
                    crate::kernel::MachineOperandView::Old(&left),
                    crate::kernel::MachineOperandView::Old(&right),
                ],
            );
            assert_eq!(normalize_condition_without_assumptions(&stored), expected);
            assert_eq!(normalize_condition_without_assumptions(&written), expected);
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
        assert_eq!(
            evaluate_bitvector_constant(MachineOperandView::Old(&word)),
            None
        );
        assert_eq!(normalize_bitvector(&word), word);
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
        let variable = |index: u64| OldMachineTerm::var(Variable(93_400 + index));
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
                    &OldMachineTerm::var(load),
                    &OldMachineTerm::constant(17),
                ),
                true,
            );
            let equality = Proposition::condition_is(
                StoredConditionTerm::address_equal(&source, &target),
                true,
            );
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
            assert_ne!(left, &OldMachineTerm::var(load));
            assert_eq!(
                crate::kernel::read_over_write_value(left),
                Some(OldMachineTerm::constant(stored))
            );
        }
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
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(92)), 4),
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
            StoredConditionTerm::address_equal(&source.clone(), &target.clone()),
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
        let left = AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(41)), 4);
        let right = AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(42)), 4);
        let equality = Proposition::condition_is(
            StoredConditionTerm::written_offset_equal(&left.clone(), &right.clone()),
            true,
        );
        let pointer = |offset| Address::new(AddressBase::ExternalArgument, offset);
        let null = Address::new("null".into(), AddressOffset::constant(0));
        let goal = Proposition::condition_is(
            StoredConditionTerm::address_equal(&pointer(left), &null.clone()),
            true,
        );

        assert_eq!(
            rewrite_proposition_by_exact_equality(
                &goal,
                &equality,
                std::slice::from_ref(&equality),
            )
            .unwrap(),
            Proposition::condition_is(
                StoredConditionTerm::address_equal(&pointer(right), &null),
                true,
            ),
        );
    }

    #[test]
    fn rewrite_substitutes_index_and_base_equalities_inside_load_addresses() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let data = OldMachineTerm::var(Variable(51));
        let alias = OldMachineTerm::var(Variable(52));
        let index = OldMachineTerm::var(Variable(53));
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
            StoredConditionTerm::written_offset_equal(&data_offset, &alias_offset),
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
        let source = OldMachineTerm::var(Variable(61));
        let target = OldMachineTerm::var(Variable(62));
        let source_len = OldMachineTerm::var(Variable(63));
        let target_len = OldMachineTerm::var(Variable(64));
        let fixed = Resource::Memory(MemoryRange::new(
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(OldMachineTerm::var(Variable(65)), 4),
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
            StoredConditionTerm::written_offset_equal(
                &AddressOffset::scale_int32(source.clone(), 4),
                &AddressOffset::scale_int32(target.clone(), 4),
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
        let from = OldMachineTerm::var(Variable(71));
        let to = OldMachineTerm::var(Variable(72));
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
        let from = OldMachineTerm::var(Variable(81));
        let to = OldMachineTerm::var(Variable(82));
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
                assert_eq!(
                    evaluate_bitvector_constant(MachineOperandView::Old(&term)),
                    expected
                );
            }
        }
    }
}
