//! Normalize selected machine operands while keeping shared conditionals and folds.
use super::*;
use crate::kernel::{KernelTermImport, KernelType, MachineBinaryOp, MachineCastSpelling as Cast};

fn format(root: &KernelTerm) -> MachineIntegerType {
    let KernelType::Program(carrier) = root.ty() else {
        unreachable!("machine operand")
    };
    MachineIntegerType::from_program_type(*carrier).expect("machine operand")
}

/// Surface normalization treats these machine producers as opaque words.
pub(super) fn opaque_word(root: &KernelTerm) -> bool {
    use KernelTermNode as N;
    matches!(root.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some())
        && match root.node() {
            // A selected floating read has no child for Surface to simplify.
            // Its written negation also stays in place during normalization.
            N::FloatConvert { operand, .. } => match operand.node() {
                N::FloatRead(_) => true,
                N::FloatNegate { operand } => matches!(operand.node(), N::FloatRead(_)),
                _ => false,
            },
            N::Call { .. }
            | N::MemoryLoad { .. }
            | N::IntegerAddress { .. }
            | N::Match(_)
            | N::ThreadHandle(_)
            | N::Variable(_)
            | N::ApplicationCount(_)
            | N::IntegerToMachine { .. } => true,
            _ => false,
        }
}

/// The Surface word constructors leave the selected declaration or load
/// unchanged in these signed 32-bit identity operations.
fn int32_identity_leaf(root: &KernelTerm) -> Option<&KernelTerm> {
    use crate::kernel::{MachineBinaryOp as Op, WrittenMachineLeaf};
    use KernelTermNode as N;
    let KernelType::Program(crate::kernel::ProgramType::Int32) = root.ty() else {
        return None;
    };
    let N::MachineBinary {
        format: MachineIntegerType::Int32,
        operator,
        arguments: [left, right],
    } = root.node()
    else {
        return None;
    };
    let is_literal = |term, bits| {
        MachineOperandView::Shared(term).written_leaf()
            == Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, bits))
    };
    let selected = match operator {
        Op::Add | Op::Subtract if is_literal(right, 0) => left,
        Op::Add if is_literal(left, 0) => right,
        Op::Multiply if is_literal(right, 1) => left,
        Op::Multiply if is_literal(left, 1) => right,
        _ => return None,
    };
    (selected.ty() == root.ty()
        && matches!(
            selected.node(),
            N::Variable(_)
                | N::MemoryLoad {
                    written_point: true,
                    kind: crate::kernel::LoadKind::Int32,
                    ..
                }
        ))
    .then_some(selected)
}

// These Surface operations use the kernel's checked machine constructors.
fn checked_operator_children(root: &KernelTerm) -> Option<&[KernelTerm]> {
    use MachineIntegerType::{Int64, UInt32, UInt64};
    match root.node() {
        KernelTermNode::MachineBinary {
            format: UInt32 | Int64 | UInt64,
            arguments,
            ..
        } => Some(arguments),
        KernelTermNode::MachineUnary {
            format: UInt32 | Int64 | UInt64,
            operand,
            ..
        } => Some(std::slice::from_ref(operand)),
        KernelTermNode::MachineBinary {
            format,
            operator,
            arguments,
        } if format.format().bits() < 32 && crate::kernel::is_native_narrow_operator(*operator) => {
            Some(arguments)
        }
        KernelTermNode::MachineUnary {
            format, operand, ..
        } if format.format().bits() < 32 => Some(std::slice::from_ref(operand)),
        _ => None,
    }
}

/// Fold only literal operands of a narrow operator. The original narrow format
/// and the shift count's independent width survive a symbolic or refused fold.
fn normalize_narrow_operator(term: &KernelTerm, children: &[KernelTerm]) -> KernelTerm {
    use KernelTermNode as N;
    let literal = |format, child| match MachineOperandView::Shared(child).written_literal_bits() {
        Some((written, bits)) if written == format => Some(bits),
        _ => None,
    };
    let result = match (term.node(), children) {
        (
            N::MachineBinary {
                format, operator, ..
            },
            [left, right],
        ) => {
            let count = || {
                if *operator != MachineBinaryOp::ShiftLeft {
                    return None;
                }
                MachineOperandView::Shared(right)
                    .word32_constant()
                    .map(u128::from)
            };
            let folded = literal(*format, left).and_then(|left| {
                operator.evaluate_narrow(*format, left, literal(*format, right).or_else(count)?)
            });
            if let Some(bits) = folded {
                KernelTerm::written_machine_literal(*format, bits)
            } else {
                KernelTerm::machine_binary_shared(*format, *operator, [left.clone(), right.clone()])
            }
        }
        (
            N::MachineUnary {
                format, operator, ..
            },
            [operand],
        ) => {
            if let Some(bits) = literal(*format, operand) {
                KernelTerm::written_machine_literal(*format, !bits & format.format().mask())
            } else {
                KernelTerm::machine_unary_shared(*format, *operator, operand.clone())
            }
        }
        _ => unreachable!("narrow operator and its operands"),
    };
    result.with_machine_observation_type(format(term))
}

pub(super) fn normalize(root: &KernelTerm) -> Option<KernelTerm> {
    use KernelTermNode as N;
    if opaque_word(root) || matches!(root.node(), N::MachineLiteral(_)) {
        return Some(root.clone());
    }
    if let Some(leaf) = int32_identity_leaf(root) {
        return Some(leaf.clone());
    }
    if !matches!(
        root.node(),
        N::MachineIf { .. }
            | N::MachineCast { .. }
            | N::BoolCast { .. }
            | N::Fold(_)
            | N::MachineWordCall { .. }
            | N::MachineUnary {
                format: MachineIntegerType::Int32,
                ..
            }
            | N::MachineBinary {
                format: MachineIntegerType::Int32,
                ..
            }
    ) && checked_operator_children(root).is_none()
    {
        return None;
    }
    enum Work<'a> {
        Visit(&'a KernelTerm),
        Selected(&'a KernelTerm, &'a KernelTerm),
        Complement(&'a KernelTerm, &'a KernelTerm),
        Word32(&'a KernelTerm, MachineBinaryOp, &'a [KernelTerm; 2]),
        WordCall(&'a KernelTerm, &'a str, &'a [KernelTerm]),
        CheckedOperator(&'a KernelTerm, &'a [KernelTerm]),
        Both(&'a KernelTerm, &'a [KernelTerm; 3]),
        Fold(&'a KernelTerm, &'a crate::kernel::KernelFold),
        Cast(
            &'a KernelTerm,
            Cast,
            MachineIntegerType,
            MachineIntegerType,
            &'a KernelTerm,
        ),
    }
    let mut values = crate::id_hash::U64Map::<KernelTerm>::default();
    let mut pending = vec![Work::Visit(root)];
    while let Some(work) = pending.pop() {
        let (term, value) = match work {
            Work::Visit(term) => {
                if values.contains_key(&term.id()) {
                    continue;
                }
                crate::instrumentation::record_deterministic_work(1);
                let value = match term.node() {
                    N::MachineUnary {
                        format: MachineIntegerType::Int32,
                        operand,
                        ..
                    } => {
                        pending.extend([Work::Complement(term, operand), Work::Visit(operand)]);
                        continue;
                    }
                    N::MachineBinary {
                        format: MachineIntegerType::Int32,
                        operator,
                        arguments,
                    } => {
                        pending.push(Work::Word32(term, *operator, arguments));
                        pending.extend(arguments.iter().rev().map(Work::Visit));
                        continue;
                    }
                    _ if let Some(children) = checked_operator_children(term) => {
                        pending.push(Work::CheckedOperator(term, children));
                        pending.extend(children.iter().rev().map(Work::Visit));
                        continue;
                    }
                    N::MachineWordCall { name, arguments } => {
                        pending.push(Work::WordCall(term, name, arguments));
                        pending.extend(arguments.iter().rev().map(Work::Visit));
                        continue;
                    }
                    N::Fold(fold) => {
                        pending.push(Work::Fold(term, fold));
                        pending.extend(fold.arguments.iter().rev().map(Work::Visit));
                        continue;
                    }
                    N::MachineIf { arguments } => {
                        let [guard, yes, no] = arguments;
                        let guard = StoredConditionTerm::from_root(guard.clone())
                            .expect("machine conditional guard");
                        if let Some(truth) = normalize_condition_without_assumptions(&guard) {
                            let selected = if truth { yes } else { no };
                            pending.extend([Work::Selected(term, selected), Work::Visit(selected)]);
                        } else {
                            pending.extend([
                                Work::Both(term, arguments),
                                Work::Visit(no),
                                Work::Visit(yes),
                            ]);
                        }
                        continue;
                    }
                    N::MachineCast {
                        encoding,
                        source,
                        destination,
                        operand,
                    } => {
                        pending.extend([
                            Work::Cast(term, *encoding, *source, *destination, operand),
                            Work::Visit(operand),
                        ]);
                        continue;
                    }
                    N::BoolCast { operand, .. } => {
                        let guard = StoredConditionTerm::from_root(operand.clone())
                            .expect("Boolean cast operand");
                        match normalize_condition_without_assumptions(&guard) {
                            Some(truth) => KernelTerm::int32_literal(u32::from(truth))
                                .with_machine_observation_type(format(term)),
                            None => term.clone(),
                        }
                    }
                    N::MachineLiteral(_) => term.clone(),
                    _ if opaque_word(term) => term.clone(),
                    _ if let Some(leaf) = int32_identity_leaf(term) => leaf.clone(),
                    _ => {
                        let normalize_written = |input: &OldMachineTerm| {
                            KernelTermImport::for_exact_field_inputs()
                                .machine(format(term), &normalize_bitvector(input))
                        };
                        if let Some(input) = term.retained_non_call_input() {
                            normalize_written(input)
                        } else {
                            let field = StoredMachineTerm::from_root(term.clone())
                                .expect("machine operand");
                            normalize_written(field.old_form())
                        }
                    }
                };
                (term, value)
            }
            Work::Complement(term, operand) => {
                let operand = &values[&operand.id()];
                let value = match MachineOperandView::Shared(operand).written_literal_bits() {
                    Some((MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits))
                        if let Ok(bits) = u32::try_from(bits) =>
                    {
                        KernelTerm::int32_literal(!bits)
                    }
                    _ => match operand.node() {
                        N::MachineUnary {
                            format: MachineIntegerType::Int32,
                            operand: child,
                            ..
                        } => child.clone(),
                        _ => KernelTerm::machine_unary_shared(
                            MachineIntegerType::Int32,
                            crate::kernel::MachineUnaryOp::BitwiseNot,
                            operand.clone(),
                        ),
                    },
                };
                (term, value.with_machine_observation_type(format(term)))
            }
            Work::Word32(term, operator, [left, right]) => {
                let (left, right) = (&values[&left.id()], &values[&right.id()]);
                let value = normalize_word32_binary(operator, left, right);
                (term, value.with_machine_observation_type(format(term)))
            }
            Work::CheckedOperator(term, operands) => {
                let children: Vec<_> = operands
                    .iter()
                    .map(|child| values[&child.id()].clone())
                    .collect();
                let result = if matches!(
                    term.node(),
                    N::MachineBinary { format, .. } | N::MachineUnary { format, .. }
                    if format.format().bits() < 32
                ) {
                    normalize_narrow_operator(term, &children)
                } else {
                    crate::kernel::proof::equality_rewrite::rebuild_selected_machine_node(
                        term, &children,
                    )
                    .expect("checked machine operator and its operands")
                };
                (term, result)
            }
            Work::WordCall(term, name, arguments) => {
                let normalized = if arguments.iter().all(|arg| &values[&arg.id()] == arg) {
                    term.clone()
                } else {
                    KernelTerm::machine_word_call(
                        format(term),
                        name.to_owned(),
                        arguments
                            .iter()
                            .map(|arg| values[&arg.id()].clone())
                            .collect(),
                    )
                };
                (term, normalized)
            }
            Work::Selected(term, child) => (
                term,
                values[&child.id()].with_machine_observation_type(format(term)),
            ),
            Work::Fold(term, fold) => {
                let arguments = fold
                    .arguments
                    .each_ref()
                    .map(|child| values[&child.id()].clone());
                let normalized = crate::kernel::KernelFold::new(
                    fold.index,
                    fold.accumulator,
                    fold.item,
                    arguments,
                )
                .expect("normalization preserves machine fold carriers");
                let result = normalized
                    .simplify_machine()
                    .unwrap_or_else(|| normalized.into_term());
                (term, result.with_machine_observation_type(format(term)))
            }
            Work::Both(term, [guard, yes, no]) => {
                let (yes, no) = (&values[&yes.id()], &values[&no.id()]);
                let carrier = format(term);
                // Descriptor equality compares written word syntax, including opaque inputs.
                let stored = |root: &KernelTerm| {
                    StoredMachineTerm::from_root(root.clone()).expect("machine arm")
                };
                let value = if yes == no || stored(yes) == stored(no) {
                    yes.with_machine_observation_type(carrier)
                } else {
                    KernelTerm::machine_if_shared(carrier, [guard.clone(), yes.clone(), no.clone()])
                };
                (term, value)
            }
            Work::Cast(term, encoding, source, destination, operand) => {
                let value = cast(encoding, source, destination, &values[&operand.id()]);
                (term, value.with_machine_observation_type(format(term)))
            }
        };
        values.insert(term.id(), value);
    }
    values.remove(&root.id())
}

fn word32_literal(root: &KernelTerm) -> Option<(MachineIntegerType, u32)> {
    let (format, bits) = MachineOperandView::Shared(root).written_literal_bits()?;
    matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::UInt32
    )
    .then_some((format, u32::try_from(bits).ok()?))
}

/// The written Int32 sum rules can select a grandchild, including a read at
/// an earlier point. Keep the selected operand throughout cancellation.
fn normalize_sum(operator: MachineBinaryOp, left: &KernelTerm, right: &KernelTerm) -> KernelTerm {
    use MachineBinaryOp::{Add, Subtract};
    use MachineIntegerType::Int32;

    let same =
        |a, b| MachineOperandView::Shared(a).same_predicate_operand(MachineOperandView::Shared(b));
    fn parts(term: &KernelTerm, op: MachineBinaryOp) -> Option<&[KernelTerm; 2]> {
        match term.node() {
            KernelTermNode::MachineBinary {
                format: MachineIntegerType::Int32,
                operator,
                arguments,
            } if *operator == op => Some(arguments),
            _ => None,
        }
    }
    if operator == Add {
        let (a, b) = (word32_literal(left), word32_literal(right));
        if let (Some((_, a)), Some((_, b))) = (a, b) {
            return KernelTerm::int32_literal(a.wrapping_add(b));
        }
        if let Some([base, offset]) = parts(right, Subtract)
            && let Some((Int32, bits)) = a
            && word32_literal(offset) == Some((Int32, bits))
        {
            return base.clone();
        }
        if let Some([base, offset]) = parts(left, Subtract)
            && let Some((_, bits)) = b
            && word32_literal(offset) == Some((Int32, bits))
        {
            return base.clone();
        }
        for (difference, sum) in [(left, right), (right, left)] {
            if let Some([zero, negative]) = parts(difference, Subtract)
                && word32_literal(zero) == Some((Int32, 0))
                && let Some([a, b]) = parts(sum, Add)
            {
                if same(negative, a) {
                    return b.clone();
                }
                if same(negative, b) {
                    return a.clone();
                }
            }
        }
        if b.is_some_and(|(_, bits)| bits == 0) {
            return left.clone();
        }
        if a == Some((Int32, 0)) {
            return right.clone();
        }
        return KernelTerm::machine_binary_shared(Int32, Add, [left.clone(), right.clone()]);
    }

    let zero = std::cell::LazyCell::new(|| KernelTerm::int32_literal(0));
    let (mut left, mut right) = (left, right);
    loop {
        crate::instrumentation::record_deterministic_work(1);
        let (a, b) = (word32_literal(left), word32_literal(right));
        if let (Some((_, a)), Some((_, b))) = (a, b) {
            return KernelTerm::int32_literal(a.wrapping_sub(b));
        }
        if b.is_some_and(|(_, bits)| bits == 0) {
            return left.clone();
        }
        if same(left, right) {
            return (*zero).clone();
        }
        let left_sum = parts(left, Add);
        let right_sum = parts(right, Add);
        if let (Some(a), Some(b)) = (left_sum, right_sum)
            && let Some((i, j)) = [(0, 0), (0, 1), (1, 0), (1, 1)]
                .into_iter()
                .find(|&(i, j)| same(&a[i], &b[j]))
        {
            (left, right) = (&a[1 - i], &b[1 - j]);
            continue;
        }
        if let Some([a, b]) = left_sum {
            if same(a, right) {
                return b.clone();
            }
            if same(b, right) {
                return a.clone();
            }
        }
        if let Some([a, b]) = right_sum
            && let Some(rest) = if same(left, a) {
                Some(b)
            } else if same(left, b) {
                Some(a)
            } else {
                None
            }
        {
            (left, right) = (&zero, rest);
            continue;
        }
        return KernelTerm::machine_binary_shared(Int32, Subtract, [left.clone(), right.clone()]);
    }
}

/// Normalize literal pairs with the Surface arithmetic constructors. The
/// identity cases select the written child, including the signed spelling
/// required for a product's left factor.
fn normalize_word32_binary(
    operator: MachineBinaryOp,
    left: &KernelTerm,
    right: &KernelTerm,
) -> KernelTerm {
    use MachineBinaryOp as Op;
    use MachineIntegerType::Int32;

    if matches!(operator, Op::Add | Op::Subtract) {
        return normalize_sum(operator, left, right);
    }
    if matches!(operator, Op::BitwiseAnd | Op::BitwiseOr | Op::BitwiseXor) {
        return match reduce_bitwise(
            operator,
            MachineOperandView::Shared(left),
            MachineOperandView::Shared(right),
        ) {
            Some(BitwiseReduction::Left) => left.clone(),
            Some(BitwiseReduction::Right) => right.clone(),
            Some(BitwiseReduction::Bits(bits)) => KernelTerm::int32_literal(bits),
            None => {
                KernelTerm::machine_binary_shared(Int32, operator, [left.clone(), right.clone()])
            }
        };
    }
    let a = word32_literal(left);
    let b = word32_literal(right);
    if let (Some((af, a)), Some((bf, b))) = (a, b) {
        let a = OldMachineTerm::literal_word(af, u128::from(a));
        let b = OldMachineTerm::literal_word(bf, u128::from(b));
        let constant = match operator {
            Op::Multiply => Some(bitvector32_multiply(a, b)),
            Op::Divide => bitvector32_divide(a, b).ok(),
            Op::Remainder => bitvector32_remainder(a, b).ok(),
            Op::ShiftLeft => bitvector32_shift_left(a, b).ok(),
            Op::ShiftRight => bitvector32_shift_right(a, b).ok(),
            _ => unreachable!("selected Surface word operator"),
        };
        if let Some(bits) = constant.and_then(|word| word.written_word32_bits()) {
            return KernelTerm::int32_literal(bits as u32);
        }
    }
    match (operator, a, b) {
        (Op::Multiply | Op::Divide, _, Some((_, 1))) | (Op::ShiftRight, _, Some((_, 0))) => {
            left.clone()
        }
        (Op::Multiply, Some((Int32, 1)), _) => right.clone(),
        (Op::Multiply, Some((Int32, 0)), _)
        | (Op::Multiply, _, Some((_, 0)))
        | (Op::Remainder, _, Some((_, 1))) => KernelTerm::int32_literal(0),
        _ => KernelTerm::machine_binary_shared(Int32, operator, [left.clone(), right.clone()]),
    }
}

enum BitwiseReduction {
    Left,
    Right,
    Bits(u32),
}

fn reduce_bitwise(
    operator: MachineBinaryOp,
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> Option<BitwiseReduction> {
    use BitwiseReduction::{Bits, Left, Right};
    use MachineBinaryOp::{BitwiseAnd, BitwiseOr, BitwiseXor};
    use MachineIntegerType::{Int32, UInt32};
    let literal = |word: MachineOperandView<'_>| match word.written_literal_bits()? {
        (ty @ (Int32 | UInt32), bits) => Some((ty, u32::try_from(bits).ok()?)),
        _ => None,
    };
    let a = literal(left);
    let b = literal(right);
    if let (Some((_, a)), Some((_, b))) = (a, b) {
        return Some(Bits(match operator {
            BitwiseAnd => a & b,
            BitwiseOr => a | b,
            BitwiseXor => a ^ b,
            _ => unreachable!("bitwise operator"),
        }));
    }
    // On the left, Surface identities require the signed literal spelling.
    let a = a.and_then(|(format, bits)| (format == Int32).then_some(bits));
    let b = b.map(|(_, bits)| bits);
    match (operator, a, b) {
        (BitwiseAnd, _, Some(u32::MAX)) | (BitwiseOr | BitwiseXor, _, Some(0)) => Some(Left),
        (BitwiseAnd, Some(u32::MAX), _) | (BitwiseOr | BitwiseXor, Some(0), _) => Some(Right),
        (BitwiseAnd, Some(0), _) | (BitwiseAnd, _, Some(0)) => Some(Bits(0)),
        (BitwiseOr, Some(u32::MAX), _) | (BitwiseOr, _, Some(u32::MAX)) => Some(Bits(u32::MAX)),
        _ if left.same_predicate_operand(right) => Some(if operator == BitwiseXor {
            Bits(0)
        } else {
            Left
        }),
        _ => None,
    }
}

pub(super) fn normalize_written_bitwise(
    operator: MachineBinaryOp,
    left: OldMachineTerm,
    right: OldMachineTerm,
) -> OldMachineTerm {
    match reduce_bitwise(
        operator,
        MachineOperandView::Old(&left),
        MachineOperandView::Old(&right),
    ) {
        Some(BitwiseReduction::Left) => left,
        Some(BitwiseReduction::Right) => right,
        Some(BitwiseReduction::Bits(bits)) => OldMachineTerm::constant(bits),
        None => OldMachineTerm::written_binary(MachineIntegerType::Int32, operator, left, right),
    }
}

fn cast(
    encoding: Cast,
    source: MachineIntegerType,
    destination: MachineIntegerType,
    normalized: &KernelTerm,
) -> KernelTerm {
    let fold = |word| {
        let folded = encoding.unary(source, destination).build(word);
        KernelTermImport::for_exact_field_inputs().machine(destination, &folded)
    };
    if let Some(literal) = MachineOperandView::Shared(normalized).literal() {
        return fold(literal);
    }
    if !normalized.is_shared_machine_operand() {
        let field = StoredMachineTerm::from_root(normalized.clone()).expect("machine operand");
        return fold(field.old_form().clone());
    }
    match encoding {
        Cast::Generic => {
            normalized.checking_machine_cast_preserving_sign_pairs(source, destination)
        }
        Cast::UInt32From64 => normalized.checking_low_word(),
        _ if matches!(normalized.node(), KernelTermNode::MachineCast { encoding: inner, .. } if *inner == encoding) => {
            normalized.clone()
        }
        _ => KernelTerm::machine_cast_shared(
            encoding,
            source,
            destination,
            normalized.with_machine_observation_type(source),
        ),
    }
}
