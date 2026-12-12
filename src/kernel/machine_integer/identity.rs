//! In-range identity: `to_integer(a op b) == to_integer(a) op to_integer(b)`
//! for a machine `+`, `-` or `*` of format `F` whose exact result lies in
//! `F`.
//!
//! The machine operation is the exact result reduced modulo `2^w` into
//! `F`: each operand's word is congruent to its value modulo `2^w`
//! (a narrow value's word is its canonical extension, congruent modulo
//! `2^32` and so modulo its own `2^w`), and `+`, `-` and `*` respect the
//! congruence. When the exact result lies in `F` it is the one element of
//! `F` in its residue class, so it is the machine result. The certificate
//! rule `integer_operation_identity` and the root-local `close()` rule check
//! this statement for the observation's format using its exact range pair.
//! The latter accepts only a written operation, without memory resolution.

use super::{Operation, definedness, range, representation};
use crate::kernel::{IntegerTerm, MachineIntegerType, Proposition, SharedMachineIntegerTerm};
#[cfg(test)]
use crate::kernel::{MachineOperandView, OldMachineTerm};
use num_bigint::BigInt;

/// The format of the machine `+`, `-` or `*` that `observed` reads, and
/// its exact value spelled over the operands' own observations in that
/// format. `to_integer(observed) == value` is the in-range identity once
/// `value` is bounded inside the format.
// TODO(M5): remove once callers use `mathematical_shared`.
pub(crate) fn mathematical(observed: &IntegerTerm) -> Option<(MachineIntegerType, IntegerTerm)> {
    mathematical_operation(observed).map(|(_, ty, exact)| (ty, exact))
}

/// The written operator only. Checking a known identity must not recover
/// an operation by resolving a read or walking memory history.
pub(crate) fn explicit_mathematical(
    observed: &IntegerTerm,
) -> Option<(MachineIntegerType, IntegerTerm)> {
    let IntegerTerm::Machine(machine) = observed.value_read() else {
        return None;
    };
    let ty = machine.ty();
    let (operation, [left, right]) =
        representation::view_operation(ty, machine.operand_view_preserving_casts())?;
    Some((ty, operation.exact(left.observe(ty)?, right.observe(ty)?)))
}

fn mathematical_operation(
    observed: &IntegerTerm,
) -> Option<(Operation, MachineIntegerType, IntegerTerm)> {
    // An observation of σ or a widening of the operation is read through
    // its value relation (rule W) to the operation's own observation.
    let IntegerTerm::Machine(machine) = observed.value_read() else {
        return None;
    };
    mathematical_operation_of(machine)
}

/// The machine observation a shared Integer term reads through its value
/// relation (rule W), as [`IntegerTerm::value_read`] reads a native term:
/// an observation's value reading when it has one, else the observation.
/// `None` for any other root, or a reading that is not an observation.
pub(crate) fn observed_machine_shared(
    observed: &crate::kernel::SharedIntegerTerm,
) -> Option<SharedMachineIntegerTerm> {
    let crate::kernel::IntegerNode::Machine(machine) = observed.node() else {
        return None;
    };
    match machine.value_reading() {
        None => Some(machine),
        Some(IntegerTerm::Machine(reading)) => Some(reading.clone()),
        Some(_) => None,
    }
}

/// [`mathematical`] for a shared observation, read from its root.
// Its first callers are the surface identity planners (U's next PR).
#[allow(dead_code)]
pub(crate) fn mathematical_shared(
    observed: &crate::kernel::SharedIntegerTerm,
) -> Option<(MachineIntegerType, IntegerTerm)> {
    mathematical_operation_of(&observed_machine_shared(observed)?).map(|(_, ty, exact)| (ty, exact))
}

fn mathematical_operation_of(
    machine: &SharedMachineIntegerTerm,
) -> Option<(Operation, MachineIntegerType, IntegerTerm)> {
    let ty = machine.ty();
    // An explicit operation's identity refers to its actual operands. Only
    // an observation of a stored read needs the read-over-write adapter;
    // recursively expanding an explicit operation changes the identity the
    // source expression asks for.
    let view = machine.operand_view_preserving_casts();
    if let Some((operation, [left, right])) = representation::view_operation(ty, view) {
        return Some((
            operation,
            ty,
            operation.exact(left.observe(ty)?, right.observe(ty)?),
        ));
    }
    // A written conversion is never the selected load. In particular,
    // asking for its read source would build the compatibility cast leaf.
    if let crate::kernel::MachineOperandView::Shared(term) = view
        && matches!(
            term.node(),
            crate::kernel::KernelTermNode::MachineCast { .. }
                | crate::kernel::KernelTermNode::IntegerToMachine { .. }
                | crate::kernel::KernelTermNode::BoolCast { .. }
        )
    {
        return None;
    }
    crate::kernel::eval::with_read_over_write_operand(view, |resolved| {
        let (operation, [left, right]) = representation::view_operation(ty, resolved)?;
        Some((
            operation,
            ty,
            operation.exact(left.observe(ty)?, right.observe(ty)?),
        ))
    })
}

/// Whether `stated` is the exact value `value` of an operation
/// ([`mathematical`]) up to the value relations of its operands' observations
/// (rule W): the same operation over operands with one value reading each,
/// `to_integer(tag) + to_integer(p0 as uint32)` for the observation of
/// `tag + p0` at `uint32`. O(1): one root match and two readings per side.
// TODO(M5): remove once its callers use `same_exact_value_shared`.
pub(crate) fn same_exact_value(value: &IntegerTerm, stated: &IntegerTerm) -> bool {
    if value == stated {
        return true;
    }
    match (Operation::of_exact(value), Operation::of_exact(stated)) {
        (Some((operation, left, right)), Some((stated_operation, stated_left, stated_right))) => {
            operation == stated_operation
                && left.value_read() == stated_left.value_read()
                && right.value_read() == stated_right.value_read()
        }
        _ => false,
    }
}

/// [`same_exact_value`] over shared terms: the same node, or the same
/// operation over operands with one value reading each. O(1): one root
/// match and two readings per side.
pub(crate) fn same_exact_value_shared(
    value: &crate::kernel::SharedIntegerTerm,
    stated: &crate::kernel::SharedIntegerTerm,
) -> bool {
    if value.same_node(stated) {
        return true;
    }
    match (Operation::of_shared(value), Operation::of_shared(stated)) {
        (Some((operation, left, right)), Some((stated_operation, stated_left, stated_right))) => {
            operation == stated_operation
                && left
                    .value_reading_or_self()
                    .same_node(&stated_left.value_reading_or_self())
                && right
                    .value_reading_or_self()
                    .same_node(&stated_right.value_reading_or_self())
        }
        _ => false,
    }
}

/// [`mathematical`] for `+` and `-` only: the operations whose identity
/// the comparison readings and the surface's identity planner spell.
pub(crate) fn additive_mathematical(
    observed: &IntegerTerm,
) -> Option<(MachineIntegerType, IntegerTerm)> {
    let (op, ty, exact) = mathematical_operation(observed)?;
    matches!(op, Operation::Add | Operation::Subtract).then_some((ty, exact))
}

/// One endpoint of a format's range that the exact value of a machine
/// `+` or `-` must respect for the operation to equal that value: `exact
/// >= bound` when `lower`, else `exact <= bound`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IntegerOperationRangeBound {
    pub(crate) exact: IntegerTerm,
    pub(crate) bound: BigInt,
    pub(crate) lower: bool,
}

impl IntegerOperationRangeBound {
    /// Ordinary spellings of this bound. Legacy overflow evidence is selected
    /// through `overflow_query`, retaining its exact source rather than
    /// manufacturing a boxed predicate as a lookup key.
    pub(crate) fn stating_facts(&self) -> Vec<Proposition> {
        let bound = IntegerTerm::constant(self.bound.clone());
        let forms = if self.lower {
            [
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .condition(self.exact.clone(), bound.clone()),
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .condition(bound, self.exact.clone()),
            ]
        } else {
            [
                crate::kernel::IntegerComparisonOperator::LessEqual
                    .condition(self.exact.clone(), bound.clone()),
                crate::kernel::IntegerComparisonOperator::GreaterEqual
                    .condition(bound, self.exact.clone()),
            ]
        };
        let mut facts = forms
            .into_iter()
            .map(|form| Proposition::condition_is(form, true))
            .collect::<Vec<_>>();
        // 0 <= (x - y) is exactly y <= x. Retain a comparison view
        // when both observations have the same format, so a direct machine
        // bound can certify subtraction without a difference-graph walk.
        if self.lower
            && self.bound == BigInt::from(0)
            && let IntegerTerm::Subtract(left, right) = &self.exact
            && let (IntegerTerm::Machine(left), IntegerTerm::Machine(right)) =
                (left.as_ref(), right.as_ref())
            && left.ty() == right.ty()
        {
            use super::comparison::{ComparisonOperand, NativeComparisonView};
            facts.push(
                NativeComparisonView {
                    format: left.ty(),
                    relation: super::Relation::LessEqual,
                    operands: [
                        ComparisonOperand::Observation(right.clone()),
                        ComparisonOperand::Observation(left.clone()),
                    ],
                }
                .integer_proposition(),
            );
        }
        facts
    }
    pub(crate) fn overflow_query(&self) -> Option<definedness::OverflowQueryView> {
        self.stating_facts().iter().find_map(|fact| {
            definedness::overflow_query_of_integer_bound(fact, definedness::defined_formats())
        })
    }
}

/// The exact observation of the machine `+` or `-` in `ty` whose
/// mathematical value ([`mathematical`]) is `exact`, an Integer sum or
/// difference of observations and constants, with the range bounds the
/// operation must respect to equal it. A bound the operands' own ranges
/// already imply is not listed: `4294967295 - to_integer(b)` for `uint32`
/// `b` lies in `uint32` and needs none. The candidate is recomputed through
/// the forward map, so only an exact reading is returned.
// TODO(M5): remove once the differential tests use
// `machine_operation_of_integer_value_shared`; no production caller remains.
#[cfg(test)]
pub(crate) fn machine_operation_of_integer_value(
    exact: &IntegerTerm,
    ty: MachineIntegerType,
) -> Option<(IntegerTerm, Vec<IntegerOperationRangeBound>)> {
    let (operation, left, right) = match Operation::of_exact(exact)? {
        found @ (Operation::Add | Operation::Subtract, _, _) => found,
        (Operation::Multiply, _, _) => return None,
    };
    // An operand's word is the one, as written or widened, whose
    // observation in `ty` gives the operand back; its range is its own
    // format's, or the constant itself.
    let operand = |side: &IntegerTerm| -> Option<(SharedMachineIntegerTerm, BigInt, BigInt)> {
        // An observation is read through its value relations (rule W): the
        // range of `to_integer(x as uint32)` is `x`'s own format's.
        match side.value_read() {
            IntegerTerm::Machine(machine) => {
                if machine.ty() == ty {
                    let (low, high) = range::range(ty);
                    return Some((machine.clone(), low, high));
                }
                let (low, high) = range::range(machine.ty());
                if machine.ty().format().bits() == ty.format().bits()
                    && machine
                        .operand_view_preserving_casts()
                        .observe(ty)
                        .is_some_and(|observed| observed.value_read() == side.value_read())
                {
                    return Some((
                        machine.operand_view_preserving_casts().retain(ty),
                        low,
                        high,
                    ));
                }
                let widened = machine.cast_operand(ty);
                widened
                    .operand_view_preserving_casts()
                    .observe(ty)
                    .filter(|observed| observed.value_read() == side.value_read())?;
                Some((widened, low, high))
            }
            IntegerTerm::Constant(value) => Some((
                SharedMachineIntegerTerm::intern(ty, range::constant_word(ty, value)?),
                value.clone(),
                value.clone(),
            )),
            _ => None,
        }
    };
    let (left_word, left_low, left_high) = operand(left)?;
    let (right_word, right_low, right_high) = operand(right)?;
    let observed = representation::operation_observation(ty, operation, &left_word, &right_word)?;
    let (read_ty, value) = mathematical(&observed)?;
    if read_ty != ty || !same_exact_value(&value, exact) {
        return None;
    }
    let (low, high) = if operation == Operation::Subtract {
        (left_low - right_high, left_high - right_low)
    } else {
        (left_low + right_low, left_high + right_high)
    };
    let (minimum, maximum) = range::range(ty);
    let mut bounds = Vec::new();
    if low < minimum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.clone(),
            bound: minimum,
            lower: true,
        });
    }
    if high > maximum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.clone(),
            bound: maximum,
            lower: false,
        });
    }
    Some((observed, bounds))
}

/// [`machine_operation_of_integer_value`] for a shared exact value, read
/// from its root: the operation and its operands are root nodes, and each
/// operand's observation is read through its value relation
/// ([`observed_machine_shared`]). The candidate is recomputed through the
/// forward map, so only an exact reading is returned.
pub(crate) fn machine_operation_of_integer_value_shared(
    exact: &crate::kernel::SharedIntegerTerm,
    ty: MachineIntegerType,
) -> Option<(
    crate::kernel::SharedIntegerTerm,
    Vec<IntegerOperationRangeBound>,
)> {
    use crate::kernel::{IntegerNode, SharedIntegerTerm};
    let (operation, left, right) = match Operation::of_shared(exact)? {
        found @ (Operation::Add | Operation::Subtract, _, _) => found,
        (Operation::Multiply, _, _) => return None,
    };
    let operand = |side: &SharedIntegerTerm| -> Option<(SharedMachineIntegerTerm, BigInt, BigInt)> {
        if let IntegerNode::Constant(value) = side.node() {
            return Some((
                SharedMachineIntegerTerm::intern(ty, range::constant_word(ty, value)?),
                value.clone(),
                value.clone(),
            ));
        }
        let machine = observed_machine_shared(side)?;
        if machine.ty() == ty {
            let (low, high) = range::range(ty);
            return Some((machine, low, high));
        }
        let (low, high) = range::range(machine.ty());
        let reading = IntegerTerm::Machine(machine.clone());
        if machine.ty().format().bits() == ty.format().bits()
            && machine
                .operand_view_preserving_casts()
                .observe(ty)
                .is_some_and(|observed| *observed.value_read() == reading)
        {
            return Some((
                machine.operand_view_preserving_casts().retain(ty),
                low,
                high,
            ));
        }
        let widened = machine.cast_operand(ty);
        widened
            .operand_view_preserving_casts()
            .observe(ty)
            .filter(|observed| *observed.value_read() == reading)?;
        Some((widened, low, high))
    };
    let (left_word, left_low, left_high) = operand(&left)?;
    let (right_word, right_low, right_high) = operand(&right)?;
    let observed = representation::operation_observation(ty, operation, &left_word, &right_word)?;
    let (read_ty, value) = mathematical(&observed)?;
    // TODO((B) SharedIntegerTerm Deref removal): compare through
    // `same_exact_value_shared` once it lands; the bounds keep the native
    // exact value until `IntegerOperationRangeBound` holds a shared one.
    if read_ty != ty || !same_exact_value(&value, exact.as_ref()) {
        return None;
    }
    let (low, high) = if operation == Operation::Subtract {
        (left_low - right_high, left_high - right_low)
    } else {
        (left_low + right_low, left_high + right_high)
    };
    let (minimum, maximum) = range::range(ty);
    let mut bounds = Vec::new();
    if low < minimum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.as_ref().clone(),
            bound: minimum,
            lower: true,
        });
    }
    if high > maximum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.as_ref().clone(),
            bound: maximum,
            lower: false,
        });
    }
    Some((observed.into(), bounds))
}

#[test]
fn explicit_operation_identity_keeps_its_read_operands() {
    use crate::kernel::{Address, LoadKind, SymbolicMemory, Variable};
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let x = OldMachineTerm::var(Variable(989_773));
    let y = OldMachineTerm::var(Variable(989_774));
    let address = Address::symbolic(Variable(989_775));
    let stored = OldMachineTerm::logical_machine_binary(
        format,
        crate::kernel::MachineBinaryOp::Add,
        x.clone(),
        OldMachineTerm::constant(1),
    );
    let memory = SymbolicMemory::new().store(address.clone(), crate::kernel::int32(stored));
    let read = crate::kernel::canonical_form_of_load(
        crate::kernel::intern_memory_ref(&memory),
        address,
        LoadKind::Int32,
    );
    let observe = |value| IntegerTerm::from_machine(format, value).unwrap();
    let sum = observe(OldMachineTerm::logical_machine_binary(
        format,
        crate::kernel::MachineBinaryOp::Add,
        read.clone(),
        y.clone(),
    ));
    assert_eq!(
        mathematical(&sum),
        Some((format, IntegerTerm::add(observe(read.clone()), observe(y))))
    );
    assert_eq!(
        mathematical(&observe(read)),
        Some((
            format,
            IntegerTerm::add(observe(x), IntegerTerm::constant(1.into()))
        ))
    );
}

#[cfg(test)]
fn boxed_machine_operation_of_integer_value(
    exact: &IntegerTerm,
    ty: MachineIntegerType,
) -> Option<(IntegerTerm, Vec<IntegerOperationRangeBound>)> {
    let (operation, left, right) = match Operation::of_exact(exact)? {
        found @ (Operation::Add | Operation::Subtract, _, _) => found,
        (Operation::Multiply, _, _) => return None,
    };
    // An operand's word is the one, as written or widened, whose
    // observation in `ty` gives the operand back; its range is its own
    // format's, or the constant itself.
    let operand = |side: &IntegerTerm| -> Option<(OldMachineTerm, BigInt, BigInt)> {
        // An observation is read through its value relations (rule W): the
        // range of `to_integer(x as uint32)` is `x`'s own format's.
        match side.value_read() {
            IntegerTerm::Machine(machine) => {
                let word = machine.value().clone();
                // A 32-to-64-bit extension is its typed node, its one
                // spelling; every other widening is a generic node.
                let widened = if super::conversion::extension_encoding(machine.ty(), ty).is_some() {
                    super::conversion::convert_term(machine.ty(), ty, word.clone())
                } else {
                    OldMachineTerm::Cast {
                        spelling: crate::kernel::MachineCastSpelling::Generic,
                        value: Box::new(word.clone()),
                        from: machine.ty(),
                        to: ty,
                    }
                };
                // A value of another width is never `ty`'s word as written:
                // its word in `ty` is its widening, a node of its own.
                let as_written =
                    (machine.ty().format().bits() == ty.format().bits()).then_some(word);
                let word = as_written.into_iter().chain([widened]).find(|word| {
                    IntegerTerm::from_machine(ty, word.clone())
                        .is_some_and(|observed| observed.value_read() == side.value_read())
                })?;
                let (low, high) = range::range(machine.ty());
                Some((word, low, high))
            }
            IntegerTerm::Constant(value) => Some((
                range::constant_word(ty, value)?,
                value.clone(),
                value.clone(),
            )),
            _ => None,
        }
    };
    let (left_word, left_low, left_high) = operand(left)?;
    let (right_word, right_low, right_high) = operand(right)?;
    let word =
        representation::operation_word(ty, operation, Box::new(left_word), Box::new(right_word))?;
    let observed = IntegerTerm::from_machine(ty, word)?;
    let (read_ty, value) = mathematical(&observed)?;
    if read_ty != ty || !same_exact_value(&value, exact) {
        return None;
    }
    let (low, high) = if operation == Operation::Subtract {
        (left_low - right_high, left_high - right_low)
    } else {
        (left_low + right_low, left_high + right_high)
    };
    let (minimum, maximum) = range::range(ty);
    let mut bounds = Vec::new();
    if low < minimum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.clone(),
            bound: minimum,
            lower: true,
        });
    }
    if high > maximum {
        bounds.push(IntegerOperationRangeBound {
            exact: exact.clone(),
            bound: maximum,
            lower: false,
        });
    }
    Some((observed, bounds))
}

#[test]
fn inverse_operation_mapping_matches_boxed_conversion_routes() {
    use crate::kernel::{KernelTermExport, Variable};
    let _session = crate::kernel::VerificationSession::enter();
    for source in super::FORMATS {
        let value =
            IntegerTerm::from_machine(source, OldMachineTerm::var(Variable(989781))).unwrap();
        for target in super::FORMATS {
            for rhs in [
                value.clone(),
                IntegerTerm::constant(1.into()),
                IntegerTerm::constant((-1).into()),
                IntegerTerm::from_machine(
                    source,
                    OldMachineTerm::IntegerToMachine {
                        value: IntegerTerm::Variable(Variable(989782)).into(),
                        destination: source,
                    },
                )
                .unwrap(),
            ] {
                for exact in [
                    IntegerTerm::Add(value.clone().into(), rhs.clone().into()),
                    IntegerTerm::Subtract(value.clone().into(), rhs.into()),
                ] {
                    let old = boxed_machine_operation_of_integer_value(&exact, target);
                    let new = machine_operation_of_integer_value(&exact, target);
                    assert_eq!(
                        new.is_some(),
                        old.is_some(),
                        "{source:?} -> {target:?}: {exact:?}"
                    );
                    let shared = machine_operation_of_integer_value_shared(
                        &crate::kernel::SharedIntegerTerm::intern(exact.clone()),
                        target,
                    )
                    .map(|(observed, bounds)| (observed.as_ref().clone(), bounds));
                    assert_eq!(shared, new, "{source:?} -> {target:?}: {exact:?}");
                    if let (Some((new, bounds)), Some((old, old_bounds))) = (new, old) {
                        assert_eq!(bounds, old_bounds);
                        let IntegerTerm::Machine(new) = new else {
                            panic!("machine operation")
                        };
                        let IntegerTerm::Machine(old) = old else {
                            panic!("machine operation")
                        };
                        let new_word = new
                            .shared_operand()
                            .map(KernelTermExport::machine)
                            .transpose()
                            .unwrap();
                        assert_eq!(
                            new_word.as_ref().unwrap_or_else(|| new.value()),
                            old.value()
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn inverse_operation_mapping_preserves_constant_operation_structure() {
    use crate::kernel::{KernelTerm, KernelTermImport, MachineBinaryOp};
    let _session = crate::kernel::VerificationSession::enter();
    for ty in super::FORMATS {
        for a in [-1, 0, 1, 127, 255] {
            for b in [-1, 0, 1] {
                let exact = IntegerTerm::Add(
                    IntegerTerm::constant(a.into()).into(),
                    IntegerTerm::constant(b.into()).into(),
                );
                assert_eq!(
                    machine_operation_of_integer_value(&exact, ty),
                    boxed_machine_operation_of_integer_value(&exact, ty)
                );
            }
        }
        if representation::word_bits(ty).is_some() {
            let literal = KernelTermImport::default()
                .machine_arithmetic(ty, &range::constant_word(ty, &1.into()).unwrap())
                .unwrap();
            let root = KernelTerm::machine_binary_shared(
                ty,
                MachineBinaryOp::Add,
                [literal.clone(), literal],
            );
            let observed =
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap());
            let exact = IntegerTerm::Add(observed.into(), IntegerTerm::constant(1.into()).into());
            assert_eq!(
                machine_operation_of_integer_value(&exact, ty),
                boxed_machine_operation_of_integer_value(&exact, ty)
            );
        }
    }
}

#[test]
fn shared_operation_bounds_keep_written_overflow_authority_without_export() {
    use crate::kernel::{
        KernelTermImport, MachineBinaryOp, OverflowOperation, PureFactContext, StoredConditionTerm,
        Variable,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let written = OldMachineTerm::written_binary(
        format,
        MachineBinaryOp::Add,
        OldMachineTerm::var(Variable(989798)),
        OldMachineTerm::var(Variable(989799)),
    );
    let operand = SharedMachineIntegerTerm::from_shared(
        format,
        KernelTermImport::default()
            .machine_arithmetic(format, &written)
            .unwrap(),
    )
    .unwrap();
    let bound = IntegerOperationRangeBound {
        exact: Operation::Add.exact(
            IntegerTerm::Machine(operand.clone()),
            IntegerTerm::constant(2.into()),
        ),
        bound: i32::MAX.into(),
        lower: false,
    };
    let source = Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [&written, &OldMachineTerm::constant(2)].map(MachineOperandView::Old),
        ),
        false,
    );
    let parent = PureFactContext::new();
    let child = parent.clone().assume_proposition(source.clone());
    assert!(child.knows_operation_range_bound(&bound));
    assert!(!parent.knows_operation_range_bound(&bound));
    assert!(!operand.has_boxed_operand());
}
