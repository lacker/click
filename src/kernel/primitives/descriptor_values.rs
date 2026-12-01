//! Evaluated machine operands in immutable resource descriptors.
//! Native input and selected native output retain their exact syntax; shared
//! producers own their common root and reuse its existing compatibility reader.
use super::*;
mod condition_facts;
use crate::kernel::execution_value::storage_keys::ConditionStorageKey;
use crate::kernel::{ExecutionValue, RetainedProgramValue};
pub(in crate::kernel) use condition_facts::{ConditionFacts, WrittenConditionKey};

#[derive(Clone)]
pub struct StoredMachineTerm(RetainedProgramValue);
impl From<OldMachineTerm> for StoredMachineTerm {
    fn from(value: OldMachineTerm) -> Self {
        Self::new(MachineIntegerType::Int32, value)
    }
}
impl From<u32> for StoredMachineTerm {
    fn from(value: u32) -> Self {
        OldMachineTerm::constant(value).into()
    }
}
impl StoredMachineTerm {
    pub(crate) fn new(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        let value = match ty {
            MachineIntegerType::Int8 => ProgramValue::Int8(value),
            MachineIntegerType::UInt8 => ProgramValue::UInt8(value),
            MachineIntegerType::Int16 => ProgramValue::Int16(value),
            MachineIntegerType::UInt16 => ProgramValue::UInt16(value),
            MachineIntegerType::Int32 => ProgramValue::Int32(value),
            MachineIntegerType::UInt32 => ProgramValue::UInt32(value),
            MachineIntegerType::Int64 => ProgramValue::Int64(value),
            MachineIntegerType::UInt64 => ProgramValue::UInt64(value),
            MachineIntegerType::Int128 => ProgramValue::Int128(value),
            MachineIntegerType::UInt128 => ProgramValue::UInt128(value),
        };
        Self(value.into())
    }
    pub(crate) fn from_value(value: ExecutionValue) -> Option<Self> {
        MachineIntegerType::from_program_type(value.program_type())?;
        if let ExecutionValue::Native(value) = &value
            && !matches!(
                value,
                ProgramValue::Int8(_)
                    | ProgramValue::UInt8(_)
                    | ProgramValue::Int16(_)
                    | ProgramValue::UInt16(_)
                    | ProgramValue::Int32(_)
                    | ProgramValue::UInt32(_)
                    | ProgramValue::Int64(_)
                    | ProgramValue::UInt64(_)
                    | ProgramValue::Int128(_)
                    | ProgramValue::UInt128(_)
            )
        {
            return None;
        }
        Some(Self(value.into()))
    }
    pub(crate) fn as_const(&self) -> Option<u32> {
        self.operand_view().word32_constant()
    }
    pub(crate) fn map_native(
        &self,
        rewrite: impl FnOnce(&OldMachineTerm) -> OldMachineTerm,
    ) -> Self {
        Self::new(
            MachineIntegerType::from_program_type(self.0.program_type())
                .expect("machine descriptor"),
            rewrite(self.old_form()),
        )
    }
    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        match self.root() {
            Some(root) => MachineOperandView::Shared(root),
            None => MachineOperandView::Old(self.old_form()),
        }
    }
    pub(crate) fn value(&self) -> &ExecutionValue {
        self.0.value()
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        self.0.root()
    }
    fn storage_key(&self) -> &crate::kernel::execution_value::storage_keys::ScalarStorageKey {
        use crate::kernel::execution_value::storage_keys::ProgramStorageKey;
        let ProgramStorageKey::Scalar(_, key) = self.0.storage_key() else {
            unreachable!("machine descriptor");
        };
        key
    }

    pub(crate) fn old_form(&self) -> &OldMachineTerm {
        match self.0.old_form() {
            ProgramValue::Bool(v)
            | ProgramValue::Int8(v)
            | ProgramValue::UInt8(v)
            | ProgramValue::Int16(v)
            | ProgramValue::UInt16(v)
            | ProgramValue::Int32(v)
            | ProgramValue::UInt32(v)
            | ProgramValue::Int64(v)
            | ProgramValue::UInt64(v)
            | ProgramValue::Int128(v)
            | ProgramValue::UInt128(v) => v,
            _ => unreachable!("machine descriptor operand"),
        }
    }
}
impl std::fmt::Debug for StoredMachineTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredMachineTerm {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredMachineTerm {}
impl PartialOrd for StoredMachineTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredMachineTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self.root(), other.root()) {
            (None, None) => self.old_form().cmp(other.old_form()),
            (Some(a), Some(b)) if a == b => std::cmp::Ordering::Equal,
            _ => self.storage_key().cmp(other.storage_key()),
        }
    }
}
impl std::hash::Hash for StoredMachineTerm {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.old_form().hash(h);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::hash::{Hash, Hasher};
    #[test]
    fn native_descriptor_machine_inputs_keep_exact_syntax_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        fn hash(v: &impl Hash) -> u64 {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        }
        let values = [
            OldMachineTerm::constant(7),
            OldMachineTerm::uint32_constant(7),
            OldMachineTerm::uint64_constant(7),
            OldMachineTerm::Variable(Variable(10993613)),
        ];
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            for value in &values {
                let stored = StoredMachineTerm::new(ty, value.clone());
                assert_eq!(stored.old_form(), value);
                assert_eq!(hash(&stored), hash(value));
                assert_eq!(format!("{stored:?}"), format!("{value:?}"));
                for other in &values {
                    let other_stored = StoredMachineTerm::new(ty, other.clone());
                    assert_eq!(stored == other_stored, value == other);
                    assert_eq!(stored.cmp(&other_stored), value.cmp(other));
                }
            }
        }
    }
}

/// Exact program payload storage for protocol values and native output DTOs.
#[derive(Clone)]
pub struct StoredProgramValue(RetainedProgramValue);
impl From<ProgramValue> for StoredProgramValue {
    fn from(value: ProgramValue) -> Self {
        Self(value.into())
    }
}
impl From<ExecutionValue> for StoredProgramValue {
    fn from(value: ExecutionValue) -> Self {
        Self(
            crate::kernel::StoredExecutionValue::from(value)
                .into_value()
                .into(),
        )
    }
}
impl From<StoredProgramValue> for ProgramValue {
    fn from(value: StoredProgramValue) -> Self {
        value.0.into_native_compat()
    }
}
impl StoredProgramValue {
    pub(crate) fn value(&self) -> &ExecutionValue {
        self.0.value()
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        self.0.root()
    }
    pub(crate) fn old_form(&self) -> &ProgramValue {
        self.0.old_form()
    }
}

/// An exact native Integer field, or an already-produced common Integer.
#[derive(Clone)]
pub struct StoredIntegerTerm(StoredInteger);
#[derive(Clone)]
enum StoredInteger {
    Input(Arc<IntegerTerm>),
    Shared(KernelTerm),
}
impl From<IntegerTerm> for StoredIntegerTerm {
    fn from(value: IntegerTerm) -> Self {
        if let Some(root) = value.mathematical_root() {
            Self(StoredInteger::Shared(root))
        } else {
            Self(StoredInteger::Input(Arc::new(value)))
        }
    }
}
impl StoredIntegerTerm {
    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Integer).then(|| Self(StoredInteger::Shared(root)))
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        match &self.0 {
            StoredInteger::Input(_) => None,
            StoredInteger::Shared(root) => Some(root),
        }
    }
    pub(crate) fn into_shared(self) -> SharedIntegerTerm {
        match self.0 {
            StoredInteger::Shared(root) => SharedIntegerTerm::from_root(root),
            StoredInteger::Input(value) => Arc::unwrap_or_clone(value).into(),
        }
    }

    fn exact_key(&self) -> super::integer::IntegerShallowKey {
        self.root()
            .and_then(KernelTerm::integer_exact_key)
            .unwrap_or_else(|| self.old_form().shallow_key())
    }

    pub(crate) fn old_form(&self) -> &IntegerTerm {
        match &self.0 {
            StoredInteger::Input(value) => value,
            StoredInteger::Shared(root) => {
                root.integer_native_compat().expect("Integer field output")
            }
        }
    }
    pub(crate) fn into_native_compat(self) -> IntegerTerm {
        match self.0 {
            StoredInteger::Input(value) => {
                Arc::try_unwrap(value).unwrap_or_else(|value| (*value).clone())
            }
            StoredInteger::Shared(root) => root
                .integer_native_compat()
                .expect("Integer field output")
                .clone(),
        }
    }
}

/// Exact algebraic field input and retained algebraic expression output.
#[derive(Clone)]
pub struct StoredAlgebraicTerm(StoredAlgebraic);
#[derive(Clone)]
enum StoredAlgebraic {
    Input(Arc<AlgebraicTerm>),
    Shared(KernelTerm),
}
impl From<AlgebraicTerm> for StoredAlgebraicTerm {
    fn from(value: AlgebraicTerm) -> Self {
        Self(StoredAlgebraic::Input(Arc::new(value)))
    }
}
impl StoredAlgebraicTerm {
    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        matches!(root.ty(), KernelType::Algebraic(_)).then(|| Self(StoredAlgebraic::Shared(root)))
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        match &self.0 {
            StoredAlgebraic::Input(_) => None,
            StoredAlgebraic::Shared(root) => Some(root),
        }
    }
    pub(crate) fn into_native_compat(self) -> AlgebraicTerm {
        match self.0 {
            StoredAlgebraic::Input(value) => Arc::unwrap_or_clone(value),
            StoredAlgebraic::Shared(root) => KernelTermExport::default()
                .algebraic(&root)
                .expect("algebraic field output"),
        }
    }
    pub(crate) fn old_form(&self) -> &AlgebraicTerm {
        match &self.0 {
            StoredAlgebraic::Input(value) => value,
            StoredAlgebraic::Shared(root) => root
                .algebraic_native_term()
                .expect("algebraic field output"),
        }
    }
}

/// A native condition input or one retained logical Bool root. Native output
/// reuses the root's existing Boolean argument slot rather than another cache.
#[derive(Clone)]
pub struct StoredConditionTerm(StoredCondition);
#[derive(Clone)]
enum StoredCondition {
    Input(Arc<OldConditionTerm>),
    Shared(KernelTerm),
}
fn is_literal_or_variable(term: &OldMachineTerm) -> bool {
    matches!(
        term,
        OldMachineTerm::Constant { .. } | OldMachineTerm::Variable(_)
    )
}

fn is_machine_atom(term: &OldMachineTerm) -> bool {
    is_literal_or_variable(term) || matches!(term, OldMachineTerm::ThreadHandle(_))
}

fn is_shallow_machine_arithmetic(
    term: &OldMachineTerm,
    accepts_atom: impl Fn(&OldMachineTerm) -> bool,
) -> bool {
    match term {
        OldMachineTerm::Unary { operand, .. } => accepts_atom(operand),
        OldMachineTerm::Binary { left, right, .. } => accepts_atom(left) && accepts_atom(right),
        _ => accepts_atom(term),
    }
}

/// Import the written arithmetic tree bottom-up. The result carrier is selected
/// by the parent, and may differ from the operator's own signedness.
fn written_arithmetic_operand(
    result: MachineIntegerType,
    term: &OldMachineTerm,
    import: &mut KernelTermImport,
    mut retain_numeric_import: bool,
) -> Option<KernelTerm> {
    enum Frame<'a> {
        Visit(MachineIntegerType, &'a OldMachineTerm),
        Binary(MachineIntegerType, MachineIntegerType, MachineBinaryOp),
        Unary(MachineIntegerType, MachineIntegerType, MachineUnaryOp),
        Cast(
            MachineIntegerType,
            MachineCastSpelling,
            MachineIntegerType,
            MachineIntegerType,
        ),
    }
    if is_shallow_machine_arithmetic(term, is_machine_atom) {
        return Some(import.machine(result, term));
    }
    let mut pending = vec![Frame::Visit(result, term)];
    let mut operands = Vec::new();
    while let Some(frame) = pending.pop() {
        match frame {
            Frame::Visit(result, term) => match term {
                OldMachineTerm::Binary {
                    format,
                    op,
                    left,
                    right,
                } => {
                    crate::instrumentation::record_deterministic_work(1);
                    pending.push(Frame::Binary(result, *format, *op));
                    pending.push(Frame::Visit(*format, right));
                    pending.push(Frame::Visit(*format, left));
                }
                OldMachineTerm::Unary {
                    format,
                    op,
                    operand,
                } => {
                    crate::instrumentation::record_deterministic_work(1);
                    pending.push(Frame::Unary(result, *format, *op));
                    pending.push(Frame::Visit(*format, operand));
                }
                OldMachineTerm::Cast {
                    spelling,
                    from,
                    to,
                    value,
                } => {
                    // Export restores the fixed formats of a legacy spelling.
                    // Keep a nonstandard written pair in its original carrier.
                    if spelling
                        .legacy_formats()
                        .is_some_and(|pair| pair != (*from, *to))
                    {
                        return None;
                    }
                    crate::instrumentation::record_deterministic_work(1);
                    pending.push(Frame::Cast(result, *spelling, *from, *to));
                    pending.push(Frame::Visit(*from, value));
                }
                // A written variable keeps its name, including a registered
                // load name. The parent supplies its result format.
                OldMachineTerm::Variable(variable) => {
                    retain_numeric_import &= !crate::kernel::is_load_variable(variable);
                    operands.push(KernelTerm::variable(
                        KernelType::Program(result.program_type()),
                        *variable,
                    ));
                }
                OldMachineTerm::Constant { .. } | OldMachineTerm::ThreadHandle(_) => {
                    operands.push(import.machine(result, term))
                }
                _ => return None,
            },
            Frame::Binary(result, format, op) => {
                let right = operands.pop().expect("right arithmetic operand");
                let left = operands.pop().expect("left arithmetic operand");
                operands.push(KernelTerm::machine_binary_shared_as(
                    result,
                    format,
                    op,
                    [left, right],
                ));
            }
            Frame::Unary(result, format, op) => {
                let operand = operands.pop().expect("unary arithmetic operand");
                operands.push(KernelTerm::intern(
                    KernelType::Program(result.program_type()),
                    KernelTermNode::MachineUnary {
                        format,
                        operator: op,
                        operand,
                    },
                ));
            }
            Frame::Cast(result, encoding, source, destination) => {
                let operand = operands.pop().expect("cast operand");
                operands.push(KernelTerm::intern(
                    KernelType::Program(result.program_type()),
                    KernelTermNode::MachineCast {
                        encoding,
                        source,
                        destination,
                        operand,
                    },
                ));
            }
        }
    }
    let root = operands.pop()?;
    if retain_numeric_import {
        // A wide equality files its numeric endpoints on admission. In this
        // fragment only a load name can give the numeric import a different
        // reading from the exact written root.
        SharedMachineIntegerTerm::remember_arithmetic_root(result, term, root.clone());
    }
    Some(root)
}

fn written_machine_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [&OldMachineTerm; 2],
    import: &mut KernelTermImport,
) -> Option<KernelTerm> {
    if !operands.iter().all(|term| {
        is_machine_atom(term)
            || matches!(
                term,
                OldMachineTerm::Unary { .. }
                    | OldMachineTerm::Binary { .. }
                    | OldMachineTerm::Cast { .. }
            )
    }) {
        return None;
    }
    let wide_equality = relation == CompareRelation::Equal && format.format().bits() == 64;
    let mut operand = |term| written_arithmetic_operand(format, term, import, wide_equality);
    let [left, right] = operands;
    let arguments = [operand(left)?, operand(right)?];
    crate::instrumentation::record_deterministic_work(1);
    Some(KernelTerm::boolean_comparison_raw(
        format, relation, arguments,
    ))
}

impl FloatCondition {
    fn has_only_literals_and_variables(&self) -> bool {
        match self {
            Self::Comparison { left, right, .. } => {
                is_literal_or_variable(left) && is_literal_or_variable(right)
            }
            Self::Classification { value, .. } => is_literal_or_variable(value),
        }
    }
}

fn is_written_scalar_atom(word: &OldMachineTerm) -> bool {
    match word {
        OldMachineTerm::Variable(_) => true,
        OldMachineTerm::Constant { format, bits } => *bits <= format.format().mask(),
        _ => false,
    }
}

fn has_exact_guard_operand_import(term: &OldMachineTerm) -> bool {
    let operand = match term {
        OldMachineTerm::Cast {
            spelling,
            from,
            to,
            value,
        } => {
            if spelling
                .legacy_formats()
                .is_some_and(|pair| pair != (*from, *to))
            {
                return false;
            }
            value.as_ref()
        }
        other => other,
    };
    is_shallow_machine_arithmetic(operand, |atom| {
        is_written_scalar_atom(atom) || matches!(atom, OldMachineTerm::ThreadHandle(_))
    })
}

/// These predicates round-trip through the ordinary exact-field importer.
fn has_exact_condition_import(value: &OldConditionTerm) -> bool {
    match value {
        OldConditionTerm::AddressEqual(..)
        | OldConditionTerm::AddressOffsetEqual(..)
        | OldConditionTerm::PointerEqual(..) => true,
        crate::kernel::binary_bitvector_condition!(left, right) => {
            has_exact_guard_operand_import(left) && has_exact_guard_operand_import(right)
        }
        OldConditionTerm::Float32(predicate) | OldConditionTerm::Float64(predicate) => {
            predicate.has_only_literals_and_variables()
        }
        _ => {
            let view = BooleanOperandView::Native(value);
            view.is_integer_comparison() || view.call_name().is_some()
        }
    }
}

fn written_predicate_root(
    value: &OldConditionTerm,
    import: &mut KernelTermImport,
) -> Option<KernelTerm> {
    match value {
        OldConditionTerm::Compare {
            format,
            relation,
            left,
            right,
        } => written_machine_comparison(*format, *relation, [left, right], import),
        _ if has_exact_condition_import(value) => Some(import.condition(value)),
        _ => None,
    }
}

impl From<OldConditionTerm> for StoredConditionTerm {
    fn from(value: OldConditionTerm) -> Self {
        let root = match &value {
            OldConditionTerm::AlgebraicEqual(..) => {
                KernelTermImport::for_exact_field_inputs().condition(&value)
            }
            OldConditionTerm::PointerEqual(left, right) => {
                KernelTerm::pointer_equal_raw([left.shared().clone(), right.shared().clone()])
            }
            OldConditionTerm::AddressEqual(left, right) => {
                KernelTerm::address_equal_raw([left.shared().clone(), right.shared().clone()])
            }
            OldConditionTerm::AddressOffsetEqual(left, right) => {
                KernelTerm::address_offset_equal_raw([
                    left.shared().clone(),
                    right.shared().clone(),
                ])
            }
            _ => {
                let Some(root) =
                    written_predicate_root(&value, &mut KernelTermImport::for_exact_field_inputs())
                else {
                    return Self::from_native_input(value);
                };
                root
            }
        };
        // Exact call slots already own the written application. A reader can
        // borrow its arguments even before anyone asks for an old condition.
        if root.written_boolean_application().is_some() {
            return Self(StoredCondition::Shared(root));
        }
        // Old readers can borrow the already-produced condition regardless
        // of whether another verification has requested it before.
        root.retain_old_condition_output(value);
        Self(StoredCondition::Shared(root))
    }
}
/// Exact operands of a stored pointer-domain equality, in written order.
pub(crate) enum PointerEquality<'a> {
    Address(&'a [SharedAddress; 2]),
    Offset(&'a [SharedAddressOffset; 2]),
    Pointer(&'a [SharedPointer; 2]),
}

// A borrowed lookup in the existing native fact map. Both the stored key
// and the query hash and compare through OldConditionTerm's written identity.
trait BorrowedConditionKey {
    fn written_identity(&self) -> ConditionIdentity<'_>;
}
impl BorrowedConditionKey for OldConditionTerm {
    fn written_identity(&self) -> ConditionIdentity<'_> {
        self.identity()
    }
}
impl BorrowedConditionKey for ConditionIdentity<'_> {
    fn written_identity(&self) -> ConditionIdentity<'_> {
        *self
    }
}
impl PartialEq for dyn BorrowedConditionKey + '_ {
    fn eq(&self, other: &Self) -> bool {
        self.written_identity() == other.written_identity()
    }
}
impl Eq for dyn BorrowedConditionKey + '_ {}
impl PartialOrd for dyn BorrowedConditionKey + '_ {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for dyn BorrowedConditionKey + '_ {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.written_identity().cmp(&other.written_identity())
    }
}
impl std::hash::Hash for dyn BorrowedConditionKey + '_ {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.written_identity().hash(state);
    }
}
impl<'a> std::borrow::Borrow<dyn BorrowedConditionKey + 'a> for OldConditionTerm {
    fn borrow(&self) -> &(dyn BorrowedConditionKey + 'a) {
        self
    }
}

impl StoredConditionTerm {
    pub(in crate::kernel) fn cited_machine_comparison_value(
        facts: &std::collections::HashMap<OldConditionTerm, bool>,
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> Option<bool> {
        let lookup = |left, right| {
            let key = ConditionIdentity::comparison(format, relation, left, right);
            facts.get(&key as &dyn BorrowedConditionKey).copied()
        };
        lookup(left, right).or_else(|| {
            if relation == CompareRelation::Equal
                && matches!(
                    format,
                    MachineIntegerType::Int32 | MachineIntegerType::Int64
                )
            {
                lookup(right, left)
            } else {
                None
            }
        })
    }
}

impl BooleanOperandView<'_> {
    /// Exact lookup of a selected float predicate in a legacy premise index.
    pub(in crate::kernel) fn cited_float_value(
        self,
        facts: &std::collections::HashMap<OldConditionTerm, bool>,
    ) -> Option<bool> {
        match self {
            Self::Native(written) => facts.get(written).copied(),
            Self::Shared(root) => root.with_float_condition_identity(|identity| {
                facts.get(&identity as &dyn BorrowedConditionKey).copied()
            }),
        }
    }
}

impl ConditionFacts {
    pub(in crate::kernel) fn literal_value(&self, literal: bool) -> Option<bool> {
        self.get_atomic(ConditionIdentity::Constant(literal))
    }

    pub(in crate::kernel) fn written_overflow_value(
        &self,
        format: MachineIntegerType,
        op: OverflowOperation,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Option<bool> {
        self.get_atomic(ConditionIdentity::Overflows {
            format,
            op,
            left,
            right,
        })
    }
}

/// Borrowed operands at interfaces shared with written condition producers.
#[derive(Clone, Copy)]
pub(crate) enum WrittenPointerEquality<'a> {
    Address([&'a Address; 2]),
    Offset([&'a AddressOffset; 2]),
    Pointer([&'a Pointer; 2]),
}

impl<'a> WrittenPointerEquality<'a> {
    pub(crate) fn from_condition(value: &'a OldConditionTerm) -> Option<Self> {
        match value {
            OldConditionTerm::AddressEqual(a, b) => Some(Self::Address([a, b])),
            OldConditionTerm::AddressOffsetEqual(a, b) => Some(Self::Offset([a, b])),
            OldConditionTerm::PointerEqual(a, b) => Some(Self::Pointer([a, b])),
            _ => None,
        }
    }
    pub(in crate::kernel) fn stored(self) -> StoredConditionTerm {
        let root = match self {
            Self::Address(pair) => KernelTerm::address_equal_raw(pair.map(|a| a.shared().clone())),
            Self::Offset(pair) => {
                KernelTerm::address_offset_equal_raw(pair.map(|a| a.shared().clone()))
            }
            Self::Pointer(pair) => KernelTerm::pointer_equal_raw(pair.map(|p| p.shared().clone())),
        };
        StoredConditionTerm(StoredCondition::Shared(root))
    }

    fn identity(self) -> ConditionIdentity<'a> {
        match self {
            Self::Address([a, b]) => ConditionIdentity::AddressEqual(a, b),
            Self::Offset([a, b]) => ConditionIdentity::AddressOffsetEqual(a, b),
            Self::Pointer([a, b]) => ConditionIdentity::PointerEqual(a, b),
        }
    }
    fn reversed(self) -> Self {
        match self {
            Self::Address([a, b]) => Self::Address([b, a]),
            Self::Offset([a, b]) => Self::Offset([b, a]),
            Self::Pointer([a, b]) => Self::Pointer([b, a]),
        }
    }

    pub(in crate::kernel) fn written_constant(self) -> Option<bool> {
        match self {
            Self::Address([a, b]) => a
                .shared()
                .equality_value(b.shared(), SharedAddressOffset::written_constant),
            Self::Offset([a, b]) => a
                .shared()
                .equality_value(b.shared(), SharedAddressOffset::written_constant),
            Self::Pointer(_) => None,
        }
    }

    pub(in crate::kernel) fn exact_value(self, facts: &ConditionFacts) -> Option<bool> {
        facts.get_atomic(self.identity())
    }

    /// Exact fact lookup uses the same constant folding as the reversed
    /// address and offset constructors. Full pointer equality stays as written.
    pub(in crate::kernel) fn reversed_exact_value(self, facts: &ConditionFacts) -> Option<bool> {
        let reversed = self.reversed();
        let constant = reversed.written_constant();
        let key = constant.map_or_else(|| reversed.identity(), ConditionIdentity::Constant);
        facts.get_atomic(key)
    }

    pub(crate) fn cited_value(
        self,
        facts: &std::collections::HashMap<OldConditionTerm, bool>,
    ) -> Option<bool> {
        let lookup = |pair: Self| {
            facts
                .get(&pair.identity() as &dyn BorrowedConditionKey)
                .copied()
        };
        lookup(self).or_else(|| lookup(self.reversed()))
    }
}

impl PointerEquality<'_> {
    pub(crate) fn with_written<R>(&self, read: impl FnOnce(WrittenPointerEquality<'_>) -> R) -> R {
        match self {
            Self::Address(pair) => read(WrittenPointerEquality::Address(
                pair.each_ref()
                    .map(|a| a.written().expect("written address")),
            )),
            Self::Offset(pair) => {
                read(WrittenPointerEquality::Offset(pair.each_ref().map(|a| {
                    AddressOffset::try_from_ref(a).expect("written offset")
                })))
            }
            Self::Pointer(pair) => {
                let written = pair
                    .each_ref()
                    .map(|p| p.export().expect("written pointer"));
                read(WrittenPointerEquality::Pointer(written.each_ref()))
            }
        }
    }
    pub(crate) fn matches_condition(&self, from: &OldConditionTerm) -> bool {
        WrittenPointerEquality::from_condition(from)
            .is_some_and(|from| self.with_written(|pair| pair.identity() == from.identity()))
    }
    pub(crate) fn is_reflexive(&self) -> bool {
        match self {
            Self::Address([a, b]) => a.syntax_equal(b),
            Self::Offset([a, b]) => a.syntax_equal(b),
            Self::Pointer([a, b]) => a.condition_syntax_equal(b),
        }
    }

    pub(crate) fn mirrored(&self) -> StoredConditionTerm {
        let root = match self {
            Self::Address([a, b]) => KernelTerm::address_equal_raw([b.clone(), a.clone()]),
            Self::Offset([a, b]) => KernelTerm::address_offset_equal_raw([b.clone(), a.clone()]),
            Self::Pointer([a, b]) => KernelTerm::pointer_equal_raw([b.clone(), a.clone()]),
        };
        StoredConditionTerm(StoredCondition::Shared(root))
    }
}
impl<'a> MachineOperandView<'a> {
    /// The exact operand spelling for a consumer of a written machine predicate.
    pub(crate) fn written_predicate_operand(self) -> std::borrow::Cow<'a, OldMachineTerm> {
        match self {
            Self::Old(value) => std::borrow::Cow::Borrowed(value),
            Self::Shared(root) => written_predicate_operand(root),
        }
    }
}

fn written_predicate_operand(root: &KernelTerm) -> std::borrow::Cow<'_, OldMachineTerm> {
    if let Some(input) = root.retained_machine_input() {
        return std::borrow::Cow::Borrowed(input);
    }
    std::borrow::Cow::Owned(
        root.written_shallow_machine_arithmetic()
            .unwrap_or_else(|| {
                KernelTermExport::condition_machine_operand(root)
                    .expect("written machine predicate operand")
            }),
    )
}

impl KernelTerm {
    /// Read the exact spelling of a 32-bit order whose operands take constant space.
    pub(in crate::kernel) fn shallow_written_order(&self) -> Option<OldConditionTerm> {
        let KernelTermNode::BoolCompare {
            format: format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
            relation,
            arguments: [left, right],
        } = self.node()
        else {
            return None;
        };
        if *relation == CompareRelation::Equal {
            return None;
        }
        let shallow = |operand: &KernelTerm| {
            if let Some(input) = operand.retained_machine_input() {
                return is_shallow_machine_arithmetic(input, is_machine_atom)
                    .then(|| input.clone());
            }
            operand.written_shallow_machine_arithmetic()
        };
        Some(OldConditionTerm::Compare {
            format: *format,
            relation: *relation,
            left: Box::new(shallow(left)?),
            right: Box::new(shallow(right)?),
        })
    }
}

impl StoredConditionTerm {
    /// Fold two literal words and retain the written operands of a symbolic comparison.
    pub(crate) fn signed_word32_comparison(
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        use crate::kernel::{bits32_constant, constant_u32};
        if let (bits32_constant!(a), bits32_constant!(b)) = (&left, &right) {
            return Self::constant(
                relation.holds(constant_u32(*a) as i32, constant_u32(*b) as i32),
            );
        }
        let format = MachineIntegerType::Int32;
        let mut import = KernelTermImport::for_exact_field_inputs();
        let operands = [&left, &right].map(|operand| {
            written_arithmetic_operand(format, operand, &mut import, false).unwrap_or_else(|| {
                Self::machine_predicate_operand(format, MachineOperandView::Old(operand))
            })
        });
        crate::instrumentation::record_deterministic_work(1);
        Self(StoredCondition::Shared(KernelTerm::boolean_comparison_raw(
            format, relation, operands,
        )))
    }

    pub(crate) fn from_native_input(value: OldConditionTerm) -> Self {
        Self(StoredCondition::Input(Arc::new(value)))
    }

    pub(in crate::kernel) fn address_offset_equal(
        left: &AddressOffset,
        right: &AddressOffset,
    ) -> Self {
        let pair = WrittenPointerEquality::Offset([left, right]);
        pair.written_constant()
            .map_or_else(|| pair.stored(), Self::constant)
    }

    pub(crate) fn pointer_offset_sides(&self) -> Option<(&AddressOffset, &AddressOffset)> {
        if let StoredCondition::Input(input) = &self.0 {
            return input.pointer_offset_sides();
        }
        let sides = self.true_pointer_offset_sides()?;
        if let Some(PointerEquality::Pointer([a, b])) = self.pointer_equality()
            && !(a.condition_domains_equal(b) && a.condition_counts_equal(b))
        {
            return None;
        }
        Some(sides)
    }

    /// A true full-pointer equation implies equality of its same-block offsets.
    pub(in crate::kernel) fn true_pointer_offset_sides(
        &self,
    ) -> Option<(&AddressOffset, &AddressOffset)> {
        if let StoredCondition::Input(input) = &self.0 {
            return input.true_pointer_offset_sides();
        }
        let (left, right) = match self.pointer_equality()? {
            PointerEquality::Address([a, b]) => (a, b),
            PointerEquality::Pointer([a, b]) => (&a.node().address, &b.node().address),
            PointerEquality::Offset([a, b]) => {
                return Some((
                    AddressOffset::try_from_ref(a).expect("written offset"),
                    AddressOffset::try_from_ref(b).expect("written offset"),
                ));
            }
        };
        (left.atom() == right.atom()).then(|| {
            (
                &left.written().expect("written address").offset,
                &right.written().expect("written address").offset,
            )
        })
    }

    pub(crate) fn pointer_equality(&self) -> Option<PointerEquality<'_>> {
        match self.root()?.node() {
            KernelTermNode::AddressEqual { arguments, .. } => {
                Some(PointerEquality::Address(arguments))
            }
            KernelTermNode::AddressOffsetEqual { arguments } => {
                Some(PointerEquality::Offset(arguments))
            }
            KernelTermNode::PointerEqual(pair) => Some(PointerEquality::Pointer(pair.arguments())),
            _ => None,
        }
    }

    pub(crate) fn is_reflexive_pointer_equality(&self) -> bool {
        let view = self.producer_view();
        view.pointer_addresses()
            .is_some_and(|[a, b]| a.syntax_equal(&b))
            || view
                .pointer_values()
                .is_some_and(|[a, b]| a.condition_syntax_equal(&b))
    }

    pub(crate) fn compared_pointer_addresses(&self) -> Option<[SharedAddress; 2]> {
        let view = self.producer_view();
        view.pointer_addresses().or_else(|| {
            view.pointer_values()
                .map(|pair| pair.map(|p| p.node().address.clone()))
        })
    }

    /// Logical lowering keeps a reflexive thin, non-null pointer comparison
    /// as written evidence. Both address operands carry the left declaration.
    pub(crate) fn logical_pointer_equal(left: &Pointer, right: &Pointer) -> Self {
        if left == right && !left.is_null() && !left.is_wide() {
            return Self::written_address_equal(left.address(), left.address());
        }
        Self::pointer_equal(left, right)
    }

    pub(crate) fn algebraic_equal(left: &AlgebraicTerm, right: &AlgebraicTerm) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        Self(StoredCondition::Shared(KernelTerm::algebraic_equal_raw([
            import.algebraic(left),
            import.algebraic(right),
        ])))
    }

    pub(crate) fn pointer_equal(left: &Pointer, right: &Pointer) -> Self {
        let root = match left.equality_kind(right) {
            PointerEqualityKind::Complete => {
                KernelTerm::pointer_equal_raw([left.shared().clone(), right.shared().clone()])
            }
            PointerEqualityKind::Address => {
                return Self::address_equal(left.address(), right.address());
            }
            PointerEqualityKind::IntegerAddress => KernelTermImport::for_exact_field_inputs()
                .integer_address_equality(
                    MachineIntegerType::Int64,
                    [left.address().shared(), right.address().shared()],
                ),
        };
        Self(StoredCondition::Shared(root))
    }

    /// Keep both address operands as evidence, including reflexive equalities.
    pub(crate) fn written_address_equal(left: &Address, right: &Address) -> Self {
        WrittenPointerEquality::Address([left, right]).stored()
    }

    /// Construct an address comparison from written operands, preserving the
    /// producer's block payloads when the comparison stays symbolic.
    pub(crate) fn address_equal(left: &Address, right: &Address) -> Self {
        Self(StoredCondition::Shared(KernelTerm::address_equal_with(
            [left.shared().clone(), right.shared().clone()],
            SharedAddressOffset::written_constant,
        )))
    }

    /// Preserve operand order and spelling for exact overflow premises.
    pub(crate) fn written_overflow(
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        Self(StoredCondition::Shared(Self::written_overflow_root(
            format, op, operands,
        )))
    }

    fn written_overflow_root(
        format: MachineIntegerType,
        op: OverflowOperation,
        operands: [MachineOperandView<'_>; 2],
    ) -> KernelTerm {
        KernelTerm::boolean_overflow_raw(
            format,
            op,
            Self::machine_predicate_operands(format, operands),
        )
    }

    pub(super) fn written_word_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        // Rebuild indexed read equalities as lowering does. Declaration-bearing
        // blocks keep their producer's payload even when their read keys match.
        let operands = [left, right].map(|word| match word {
            OldMachineTerm::MemoryLoad(_, cell, _)
                if relation == CompareRelation::Equal && cell.base.block_payload().is_none() =>
            {
                KernelTerm::compared_read_operand(format, word)
            }
            _ => Self::machine_predicate_operand(format, MachineOperandView::Old(word)),
        });
        Self(StoredCondition::Shared(KernelTerm::boolean_comparison_raw(
            format, relation, operands,
        )))
    }

    /// Keep the predicate and both written operands without evaluating them
    /// or renaming an operand that reads memory.
    pub(crate) fn written_machine_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        let operands = operands.map(|operand| match operand {
            // Read keys identify storage. A declaration-bearing address must also
            // reproduce the name and type selected by this operand's producer.
            MachineOperandView::Old(OldMachineTerm::MemoryLoad(point, address, kind))
                if address.base.block_payload().is_none() =>
            {
                KernelTerm::scalar_read_descriptor(format, point, address, *kind)
                    .unwrap_or_else(|| Self::machine_predicate_operand(format, operand))
            }
            _ => Self::machine_predicate_operand(format, operand),
        });
        Self(StoredCondition::Shared(KernelTerm::boolean_comparison_raw(
            format, relation, operands,
        )))
    }

    /// Store an exact comparison without folding, retaining structure when the
    /// arithmetic importer can round-trip both operands.
    pub(in crate::kernel) fn from_written_machine_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [&OldMachineTerm; 2],
    ) -> Self {
        written_machine_comparison(
            format,
            relation,
            operands,
            &mut KernelTermImport::for_exact_field_inputs(),
        )
        .map_or_else(
            || {
                Self::written_machine_comparison_with_raw_reads(
                    format,
                    relation,
                    operands.map(MachineOperandView::Old),
                )
            },
            |root| Self(StoredCondition::Shared(root)),
        )
    }

    /// Keep raw load descriptors with their producer's written address and state.
    pub(in crate::kernel) fn written_machine_comparison_with_raw_reads(
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [MachineOperandView<'_>; 2],
    ) -> Self {
        Self(StoredCondition::Shared(KernelTerm::boolean_comparison_raw(
            format,
            relation,
            Self::machine_predicate_operands(format, operands),
        )))
    }

    fn machine_predicate_operands(
        format: MachineIntegerType,
        operands: [MachineOperandView<'_>; 2],
    ) -> [KernelTerm; 2] {
        operands.map(|operand| Self::machine_predicate_operand(format, operand))
    }

    fn machine_predicate_operand(
        format: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> KernelTerm {
        match operand {
            MachineOperandView::Shared(root) => root.clone(),
            MachineOperandView::Old(OldMachineTerm::Variable(variable)) => {
                KernelTerm::variable(KernelType::Program(format.program_type()), *variable)
            }
            MachineOperandView::Old(OldMachineTerm::Constant {
                format: written,
                bits,
            }) if *bits <= written.format().mask() => KernelTerm::intern(
                KernelType::Program(format.program_type()),
                KernelTermNode::MachineLiteral(KernelMachineLiteral::from_term_bits(
                    *written, *bits,
                )),
            ),
            MachineOperandView::Old(written) => {
                KernelTerm::written_machine_operand(format, written)
            }
        }
    }

    /// Compare the exact written operands with the folding rules of their machine format.
    pub(super) fn shared_machine_comparison(
        format: MachineIntegerType,
        relation: CompareRelation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        if let [
            OldMachineTerm::Constant { format: a, bits: x },
            OldMachineTerm::Constant { format: b, bits: y },
        ] = [&left, &right]
            && let Some(value) = KernelMachineLiteral::from_term_bits(*a, *x).compare_at(
                format,
                relation,
                &KernelMachineLiteral::from_term_bits(*b, *y),
            )
        {
            return Self::constant(value);
        }
        let operands = if format == MachineIntegerType::Int32 {
            Self::machine_predicate_operands(format, [&left, &right].map(MachineOperandView::Old))
        } else {
            let mut import = KernelTermImport::for_exact_field_inputs();
            [&left, &right].map(|word| {
                written_arithmetic_operand(format, word, &mut import, false)
                    .unwrap_or_else(|| KernelTerm::written_machine_operand(format, word))
            })
        };
        Self(StoredCondition::Shared(KernelTerm::boolean_comparison(
            format, relation, operands,
        )))
    }

    pub(crate) fn machine_overflows(
        format: MachineIntegerType,
        op: OverflowOperation,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        // A closed guard needs only its Boolean result in the store.
        if let [
            OldMachineTerm::Constant { format: a, bits: x },
            OldMachineTerm::Constant { format: b, bits: y },
        ] = [&left, &right]
            && let Some(value) = KernelMachineLiteral::from_term_bits(*a, *x).overflows(
                format,
                op,
                &KernelMachineLiteral::from_term_bits(*b, *y),
            )
        {
            return Self::constant(value);
        }
        let operands =
            Self::machine_predicate_operands(format, [&left, &right].map(MachineOperandView::Old));
        Self(StoredCondition::Shared(KernelTerm::boolean_overflow(
            format, op, operands,
        )))
    }

    pub(crate) fn signed_add_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            left,
            right,
        )
    }

    pub(crate) fn signed_subtract_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Subtract,
            left,
            right,
        )
    }

    pub(crate) fn signed_multiply_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Multiply,
            left,
            right,
        )
    }

    pub(crate) fn signed_divide_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::Divide,
            left,
            right,
        )
    }

    pub(crate) fn signed_shift_left_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int32,
            OverflowOperation::ShiftLeft,
            left,
            right,
        )
    }

    pub(crate) fn int64_signed_add_overflows(left: OldMachineTerm, right: OldMachineTerm) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Add,
            left,
            right,
        )
    }

    pub(crate) fn int64_signed_subtract_overflows(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Subtract,
            left,
            right,
        )
    }

    pub(crate) fn int64_signed_multiply_overflows(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Multiply,
            left,
            right,
        )
    }

    pub(crate) fn int64_signed_divide_overflows(
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> Self {
        Self::machine_overflows(
            MachineIntegerType::Int64,
            OverflowOperation::Divide,
            left,
            right,
        )
    }

    /// A signed count bound folds two literal words and keeps the written
    /// direction for exact fact lookup otherwise.
    pub(in crate::kernel) fn signed_int32_at_least(
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> Self {
        let format = MachineIntegerType::Int32;
        let mut import = KernelTermImport::for_exact_field_inputs();
        let operands = [left, right].map(|operand| import.machine(format, operand));
        Self::from_root(KernelTerm::boolean_comparison(
            format,
            CompareRelation::GreaterEqual,
            operands,
        ))
        .expect("signed int32 comparison")
    }

    #[cfg(test)]
    pub(crate) fn boolean_if_raw(
        guard: impl Into<Self>,
        yes: impl Into<Self>,
        no: impl Into<Self>,
    ) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let arguments =
            [guard.into(), yes.into(), no.into()].map(|field| import.stored_condition(&field));
        Self(StoredCondition::Shared(KernelTerm::boolean_if_raw(
            arguments,
        )))
    }

    pub(crate) fn boolean_equal_raw(left: impl Into<Self>, right: impl Into<Self>) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        Self(StoredCondition::Shared(KernelTerm::boolean_equal_raw([
            import.stored_condition(&left.into()),
            import.stored_condition(&right.into()),
        ])))
    }

    /// A binder of the kernel Boolean sort.
    pub fn variable(variable: Variable) -> Self {
        Self(StoredCondition::Shared(KernelTerm::variable(
            KernelType::Bool,
            variable,
        )))
    }

    /// A literal of the kernel Boolean sort.
    pub fn constant(value: bool) -> Self {
        Self(StoredCondition::Shared(KernelTerm::boolean_literal(value)))
    }

    pub(crate) fn kernel_operand(&self) -> KernelTerm {
        KernelTermImport::default().stored_condition(self)
    }

    pub(crate) fn operand_view(&self) -> BooleanOperandView<'_> {
        match &self.0 {
            StoredCondition::Shared(root) => BooleanOperandView::Shared(root),
            StoredCondition::Input(input) => BooleanOperandView::Native(input),
        }
    }
    pub(crate) fn from_root(root: KernelTerm) -> Option<Self> {
        (root.ty() == &KernelType::Bool).then(|| Self(StoredCondition::Shared(root)))
    }
    pub(in crate::kernel) fn from_written_call(application: &SharedPureApplication) -> Self {
        let root = KernelTermImport::for_exact_field_inputs().boolean_call(application);
        Self(StoredCondition::Shared(root))
    }

    /// Already-evaluated scalar conditions produced by the loop guard checker.
    pub(crate) fn from_minted(value: OldConditionTerm) -> Self {
        let root = KernelTermImport::for_exact_field_inputs().condition(&value);
        root.retain_old_condition_output(value);
        Self::from_root(root).expect("logical condition")
    }
    pub(crate) fn root(&self) -> Option<&KernelTerm> {
        match &self.0 {
            StoredCondition::Input(_) => None,
            StoredCondition::Shared(root) => Some(root),
        }
    }
    /// An exact input or an output already supplied by this producer.
    pub(in crate::kernel) fn available_written(&self) -> Option<&OldConditionTerm> {
        match &self.0 {
            StoredCondition::Input(input) => Some(input),
            StoredCondition::Shared(root) => root.cached_condition_output(),
        }
    }

    /// Inspect a stored condition at its producer boundary. Prefer its exact
    /// supplied spelling and leave an unwritten shared root intact.
    pub(crate) fn producer_view(&self) -> BooleanOperandView<'_> {
        self.available_written()
            .map(BooleanOperandView::Native)
            .unwrap_or_else(|| self.operand_view())
    }

    /// Logical calls and connectives match only their written syntax. Other
    /// pairs may have additional matches through arithmetic or memory facts.
    pub(in crate::kernel) fn logical_syntax_match(
        &self,
        target: BooleanOperandView<'_>,
    ) -> Option<bool> {
        let view = self.producer_view();
        if view.constant().is_some() || target.constant().is_some() {
            return Some(view.constant() == target.constant());
        }
        match (view.is_bool_value_form(), target.is_bool_value_form()) {
            (true, true) => Some(view.syntax_equal(target)),
            (false, false) => None,
            _ => Some(false),
        }
    }

    pub(in crate::kernel) fn written_algebraic_sides(
        &self,
    ) -> Option<(&AlgebraicTerm, &AlgebraicTerm)> {
        if let Some([a, b]) = self.producer_view().written_algebraic_equality() {
            return Some((a, b));
        }
        if !matches!(self.root()?.node(), KernelTermNode::AlgebraicEqual { .. }) {
            return None;
        }
        let OldConditionTerm::AlgebraicEqual(a, b) = self.old_form() else {
            return None;
        };
        Some((a, b))
    }

    /// Read a comparison for a consumer that still matches written syntax.
    /// Shallow operands can be read directly without caching an exported Boolean.
    pub(in crate::kernel) fn written_for_condition_match(
        &self,
    ) -> std::borrow::Cow<'_, OldConditionTerm> {
        use std::borrow::Cow;
        if let Some(written) = self.available_written() {
            return Cow::Borrowed(written);
        }
        if let Some(written) = self.root().and_then(KernelTerm::shallow_written_order) {
            return Cow::Owned(written);
        }
        Cow::Borrowed(self.old_form())
    }

    /// Recover a Rust narrow comparison from the exact operands of its signed
    /// int32 promotion. K8 narrows only when both operands admit the same format.
    pub(in crate::kernel) fn native_narrow_comparison(&self) -> Option<Self> {
        let (MachineIntegerType::Int32, relation, _) = self.producer_view().comparison()? else {
            return None;
        };
        let (_, [left, right]) = self.written_machine_predicate_operands()?;
        let (format, left, right) =
            comparison_identity(MachineIntegerType::Int32, relation, left, right);
        (format.format().bits() < 32).then(|| {
            Self::machine_compare(
                format,
                relation,
                left.term(format).into_owned(),
                right.term(format).into_owned(),
            )
        })
    }

    /// Stable across clones while the premise-selection walk holds the fact.
    pub(super) fn producer_address(&self) -> usize {
        match &self.0 {
            StoredCondition::Input(input) => Arc::as_ptr(input) as usize,
            StoredCondition::Shared(root) => std::ptr::from_ref(root.node()) as usize,
        }
    }
    pub(crate) fn try_old_form(&self) -> Option<&OldConditionTerm> {
        match &self.0 {
            StoredCondition::Input(input) => Some(input),
            StoredCondition::Shared(root) => {
                if matches!(root.node(), KernelTermNode::IntegerCompare { .. }) {
                    return root.cached_condition_output();
                }
                if matches!(
                    root.node(),
                    KernelTermNode::BoolLiteral(_) | KernelTermNode::BoolOverflow { .. }
                ) {
                    return None;
                }
                let ProgramValue::Bool(OldMachineTerm::BoolCast { value, .. }) =
                    root.old_boolean_value()?
                else {
                    unreachable!("condition output");
                };
                value.try_old_form()
            }
        }
    }

    pub(crate) fn old_form(&self) -> &OldConditionTerm {
        self.try_old_form()
            .expect("condition has a legacy representation")
    }
}

/// Retained contract displacement. Opaque indices retain their exact
/// carrier in the corresponding typed machine input.
#[derive(Clone)]
pub struct StoredPointerOffset(Arc<PointerOffsetStorage>);

struct PointerOffsetStorage {
    key: crate::kernel::execution_value::storage_keys::OffsetKey,
    value: PointerOffsetValue,
}

struct PointerOffsetValue {
    root: SharedAddressOffset,
    native: OnceLock<AddressOffset>,
}

impl From<AddressOffset> for StoredPointerOffset {
    fn from(written: AddressOffset) -> Self {
        Self::from_rewritten_root(written.into_shared())
    }
}

impl StoredPointerOffset {
    pub(in crate::kernel) fn from_rewritten_root(root: SharedAddressOffset) -> Self {
        let key = crate::kernel::execution_value::storage_keys::offset_for_root(&root);
        Self(Arc::new(PointerOffsetStorage {
            key,
            value: PointerOffsetValue {
                root,
                native: OnceLock::new(),
            },
        }))
    }

    #[cfg(test)]
    pub(crate) fn has_cached_native_offset(&self) -> bool {
        self.0.value.native.get().is_some()
    }

    pub(in crate::kernel) fn from_written(written: &AddressOffset) -> Self {
        Self::from_rewritten_root(written.shared().clone())
    }

    pub(crate) fn old_form(&self) -> &AddressOffset {
        let PointerOffsetValue { root, native } = &self.0.value;
        native.get_or_init(|| AddressOffset::try_from_shared(root.clone()).expect("stored offset"))
    }

    pub(crate) fn root(&self) -> &SharedAddressOffset {
        &self.0.value.root
    }
}

impl std::fmt::Debug for StoredProgramValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredProgramValue {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredProgramValue {}
impl PartialOrd for StoredProgramValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredProgramValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}
impl std::hash::Hash for StoredProgramValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.old_form().hash(state);
    }
}
impl std::fmt::Debug for StoredIntegerTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        if let (Some(left), Some(right)) = (self.root(), other.root()) {
            if left == right {
                return true;
            }
            if let (Some(left), Some(right)) = (
                left.retained_integer_exact_id(),
                right.retained_integer_exact_id(),
            ) {
                return left == right;
            }
        }
        self.exact_key() == other.exact_key()
    }
}
impl Eq for StoredIntegerTerm {}
impl PartialOrd for StoredIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if matches!((self.root(), other.root()), (Some(left), Some(right)) if left == right) {
            std::cmp::Ordering::Equal
        } else {
            self.exact_key().cmp(&other.exact_key())
        }
    }
}
impl std::hash::Hash for StoredIntegerTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.exact_key().hash(state);
    }
}
impl std::fmt::Debug for StoredAlgebraicTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredAlgebraicTerm {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredAlgebraicTerm {}
impl PartialOrd for StoredAlgebraicTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredAlgebraicTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        if let (Some(left), Some(right)) = (self.root(), other.root()) {
            if left == right {
                return std::cmp::Ordering::Equal;
            }
            if matches!(left.node(), KernelTermNode::Constructor(_))
                && matches!(right.node(), KernelTermNode::Constructor(_))
            {
                use crate::kernel::execution_value::storage_keys::algebraic_for_root;
                return algebraic_for_root(left).cmp(&algebraic_for_root(right));
            }
        }
        self.old_form().cmp(other.old_form())
    }
}
impl std::hash::Hash for StoredAlgebraicTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.old_form().hash(state);
    }
}
impl std::fmt::Debug for StoredConditionTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.producer_view().fmt(f)
    }
}
impl StoredConditionTerm {
    /// Compare this borrowed machine query with a stored fact key in index order.
    pub(in crate::kernel) fn machine_comparison_lookup(
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [&OldMachineTerm; 2],
    ) -> impl Fn(&Self) -> std::cmp::Ordering + '_ {
        let query = ConditionIdentity::comparison(format, relation, left, right);
        move |stored| {
            if stored.connective_key().is_some() {
                return std::cmp::Ordering::Less;
            }
            stored.with_atomic_identity(|key| query.cmp(&key))
        }
    }

    /// The same ordering and hash as the written condition. Address comparisons
    /// already hold the operands that the identity borrows.
    fn with_atomic_identity<R>(&self, read: impl FnOnce(ConditionIdentity<'_>) -> R) -> R {
        let root = match &self.0 {
            StoredCondition::Input(input) => return read(input.identity()),
            StoredCondition::Shared(root) => root,
        };
        if let Some(written) = root.cached_condition_output() {
            return read(written.identity());
        }
        match root.node() {
            KernelTermNode::BoolLiteral(value) => read(ConditionIdentity::Constant(*value)),
            KernelTermNode::Variable(variable) => read(ConditionIdentity::Variable(variable)),
            KernelTermNode::Call { .. } => read(ConditionIdentity::BoolApplication(
                root.condition_storage_key().call_identity().id,
            )),
            KernelTermNode::FloatCompare { .. } | KernelTermNode::FloatClassify { .. } => {
                root.with_float_condition_identity(read)
            }
            KernelTermNode::AlgebraicEqual { arguments } => {
                let [left, right] = arguments.each_ref().map(|child| {
                    child
                        .algebraic_native_term()
                        .expect("written algebraic operand")
                });
                read(ConditionIdentity::AlgebraicEqual(left, right))
            }
            KernelTermNode::IntegerCompare { .. } => {
                let (operator, [left, right]) =
                    crate::kernel::machine_integer::comparison::integer_comparison_field(root)
                        .expect("Integer comparison");
                read(ConditionIdentity::integer_comparison(
                    operator, &left, &right,
                ))
            }
            KernelTermNode::BoolCompare {
                format,
                relation,
                arguments,
            } => {
                if let Some((_, [left, right])) = root.cached_predicate_operands() {
                    return read(ConditionIdentity::comparison(
                        *format, *relation, left, right,
                    ));
                }
                let [left, right] = arguments.each_ref().map(written_predicate_operand);
                read(ConditionIdentity::comparison(
                    *format, *relation, &left, &right,
                ))
            }
            KernelTermNode::BoolOverflow {
                format,
                operation,
                arguments,
            } => {
                let [left, right] = arguments.each_ref().map(written_predicate_operand);
                read(ConditionIdentity::Overflows {
                    format: *format,
                    op: *operation,
                    left: &left,
                    right: &right,
                })
            }
            _ => self
                .pointer_equality()
                .expect("atomic Boolean predicate")
                .with_written(|written| read(written.identity())),
        }
    }

    fn connective_key(&self) -> Option<ConditionStorageKey> {
        match &self.0 {
            StoredCondition::Shared(root)
                if matches!(
                    root.node(),
                    KernelTermNode::BoolIf { .. } | KernelTermNode::BoolEqual { .. }
                ) =>
            {
                Some(root.condition_storage_key())
            }
            _ => None,
        }
    }
}
impl PartialEq for StoredConditionTerm {
    fn eq(&self, other: &Self) -> bool {
        if let (StoredCondition::Input(left), StoredCondition::Input(right)) = (&self.0, &other.0) {
            return Arc::ptr_eq(left, right) || left == right;
        }
        // Normalized Boolean words share their two literal branches. Comparing
        // the supplied guard spellings avoids building an entire storage key
        // for each candidate when looking up a local with the same cast.
        fn byte_local_guard(root: &KernelTerm) -> Option<Variable> {
            let KernelTermNode::BoolCompare {
                format: MachineIntegerType::UInt8,
                relation: CompareRelation::Equal,
                arguments: [word, zero],
            } = root.node()
            else {
                return None;
            };
            let KernelTermNode::Variable(variable) = word.node() else {
                return None;
            };
            let KernelTermNode::MachineLiteral(literal) = zero.node() else {
                return None;
            };
            (!crate::kernel::is_load_variable(variable)
                && literal.constant_at(MachineIntegerType::UInt8)?.bits() == 0)
                .then_some(*variable)
        }
        if let (Some(left), Some(right)) = (self.root(), other.root()) {
            if left == right {
                return true;
            }
            if let (
                KernelTermNode::BoolIf {
                    arguments: [a, a_yes, a_no],
                },
                KernelTermNode::BoolIf {
                    arguments: [b, b_yes, b_no],
                },
            ) = (left.node(), right.node())
                && a_yes == b_yes
                && a_no == b_no
            {
                if let (Some(a), Some(b)) = (byte_local_guard(a), byte_local_guard(b)) {
                    return a == b;
                }
                if let (Some(a), Some(b)) =
                    (a.cached_condition_output(), b.cached_condition_output())
                {
                    return a == b;
                }
            }
        }
        self.cmp(other).is_eq()
    }
}
impl Eq for StoredConditionTerm {}
impl PartialOrd for StoredConditionTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredConditionTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        if matches!((self.root(), other.root()), (Some(left), Some(right)) if left == right) {
            return Ordering::Equal;
        }
        match (self.connective_key(), other.connective_key()) {
            (Some(left), Some(right)) => left.cmp(&right),
            // Connectives sort after atomic conditions in the fact index.
            (Some(_), None) => Ordering::Greater,
            (None, Some(_)) => Ordering::Less,
            (None, None) => self
                .with_atomic_identity(|left| other.with_atomic_identity(|right| left.cmp(&right))),
        }
    }
}
impl std::hash::Hash for StoredConditionTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        if let Some(key) = self.connective_key() {
            key.hash(state);
        } else {
            self.with_atomic_identity(|value| value.hash(state));
        }
    }
}
impl std::fmt::Debug for StoredPointerOffset {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.old_form().fmt(f)
    }
}
impl PartialEq for StoredPointerOffset {
    fn eq(&self, other: &Self) -> bool {
        self.0.key == other.0.key
    }
}
impl Eq for StoredPointerOffset {}
impl PartialOrd for StoredPointerOffset {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredPointerOffset {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.key.cmp(&other.0.key)
    }
}
impl std::hash::Hash for StoredPointerOffset {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.key.hash(state);
    }
}

#[cfg(test)]
mod protocol_value_tests {
    use super::*;
    use std::hash::{Hash, Hasher};
    fn hash(value: &impl Hash) -> u64 {
        let mut h = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut h);
        h.finish()
    }
    #[test]
    fn mathematical_integer_descriptor_identity_uses_retained_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(87654011);
        let native = IntegerTerm::Add(
            IntegerTerm::Variable(variable).into(),
            IntegerTerm::constant_i64(87654012).into(),
        );
        let root = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![
                KernelTerm::variable(KernelType::Integer, variable),
                KernelTerm::integer_literal(87654012.into()),
            ],
        )
        .unwrap();
        let input = StoredIntegerTerm::from(native.clone());
        let retained = StoredIntegerTerm::from_root(root.clone()).unwrap();
        assert_eq!(input, retained);
        assert_eq!(input.cmp(&retained), std::cmp::Ordering::Equal);
        assert_eq!(hash(&input), hash(&native));
        assert_eq!(hash(&retained), hash(&native));
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_contract_offset_preserves_written_identity_after_input_drops() {
        let _session = crate::kernel::VerificationSession::enter();
        let first = AddressOffset::scaled_int32_node(OldMachineTerm::Variable(Variable(998981)), 4);
        let second =
            AddressOffset::scaled_int64_node(OldMachineTerm::Variable(Variable(998982)), 8, true);
        let input = AddressOffset::raw_add(first, second);
        let expected_debug = format!("{input:?}");
        let stored = StoredPointerOffset::from(input);
        let _ = hash(&stored);
        assert!(!stored.has_cached_native_offset());
        assert_eq!(format!("{stored:?}"), expected_debug);

        let same = StoredPointerOffset::from(stored.old_form().clone());
        let distinct = StoredPointerOffset::from(AddressOffset::raw_add(
            AddressOffset::constant(0),
            stored.old_form().clone(),
        ));
        assert_eq!(stored, same);
        assert_ne!(stored, distinct);
        assert_eq!(
            stored.cmp(&distinct),
            stored.old_form().cmp(distinct.old_form()),
        );
        assert_eq!(hash(&stored), hash(&same));
    }

    #[test]
    fn retained_contract_offset_keeps_opaque_index_carrier() {
        let _session = crate::kernel::VerificationSession::enter();
        let index = SharedMachineIntegerTerm::index(
            MachineIntegerType::Int32,
            OldMachineTerm::PureFunctionApplication {
                name: "opaque_displacement".into(),
                arguments: vec![OldMachineTerm::Variable(Variable(998985))],
            },
        );
        let source = AddressOffset::int32_scaled(index.clone(), 4);
        let stored = StoredPointerOffset::from_written(&source.clone());
        let root = stored.root();
        let first = KernelAddressOffset::index_key(root.node().index().unwrap()).unwrap();
        assert!(std::ptr::eq(
            first.structural_value(),
            index.structural_value()
        ));
        assert_eq!(first, index);
        let equal = StoredPointerOffset::from(AddressOffset::int32_scaled(
            SharedMachineIntegerTerm::index(index.ty(), index.structural_value().clone()),
            4,
        ));
        assert_ne!(stored.root(), equal.root());
        assert_eq!(stored, equal);
        assert_eq!(stored.cmp(&equal), std::cmp::Ordering::Equal);
        // A leaf key hashes as the written offset it stores.
        let written = source.clone();
        assert_eq!(hash(&stored), hash(&written));
        assert_eq!(hash(&equal), hash(&written));
        assert!(!stored.has_cached_native_offset());
        assert!(!equal.has_cached_native_offset());
        assert_eq!(stored.old_form(), &source);
    }

    #[test]
    fn protocol_native_values_keep_exact_identity_and_scalar_conditions_round_trip() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = [
            ProgramValue::Int32(OldMachineTerm::constant(7)),
            ProgramValue::UInt32(OldMachineTerm::uint32_constant(7)),
            ProgramValue::Bool(OldMachineTerm::constant(2)),
            ProgramValue::Float32(OldMachineTerm::uint32_constant(0x7fc00123)),
            ProgramValue::Float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        ];
        for value in &values {
            let stored = StoredProgramValue::from(value.clone());
            assert_eq!(hash(&stored), hash(value));
            assert_eq!(format!("{stored:?}"), format!("{value:?}"));
            for other in &values {
                let other_stored = StoredProgramValue::from(other.clone());
                assert_eq!(stored == other_stored, value == other);
                assert_eq!(stored.cmp(&other_stored), value.cmp(other));
            }
        }
        let comparison = OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::Equal,
            left: Box::new(OldMachineTerm::Variable(Variable(10993643))),
            right: Box::new(OldMachineTerm::constant(1)),
        };
        let binder = StoredConditionTerm::variable(Variable(10993642));
        assert_eq!(binder.operand_view().variable(), Some(&Variable(10993642)));
        assert!(binder.try_old_form().is_none());
        let literals = [false, true].map(StoredConditionTerm::constant);
        assert!(literals[0] < literals[1] && literals[1] < binder);
        for (value, field) in [false, true].into_iter().zip(&literals) {
            assert_eq!(field.root(), Some(&KernelTerm::boolean_literal(value)));
            assert!(field.try_old_form().is_none());
            assert_eq!(hash(field), hash(&ConditionIdentity::Constant(value)));
        }
        for stored in [
            StoredConditionTerm::from(comparison.clone()),
            StoredConditionTerm::from_minted(comparison.clone()),
        ] {
            assert!(binder < stored);
            assert_eq!(stored.old_form(), &comparison);
            assert_eq!(hash(&stored), hash(&comparison));
            assert_eq!(format!("{stored:?}"), format!("{comparison:?}"));
        }
        let equality = crate::kernel::StoredConditionTerm::boolean_equal_raw(
            OldConditionTerm::Compare {
                format: MachineIntegerType::UInt32,
                relation: CompareRelation::LessThan,
                left: Box::new(OldMachineTerm::Variable(Variable(10993644))),
                right: Box::new(OldMachineTerm::uint32_constant(1)),
            },
            crate::kernel::StoredConditionTerm::constant(false),
        );
        let retained = StoredConditionTerm::from_root(equality.kernel_operand()).unwrap();
        assert_eq!(hash(&equality), hash(&retained));
        for field in literals
            .into_iter()
            .chain([StoredConditionTerm::from(comparison)])
        {
            assert_ne!(retained, field);
        }
    }
    #[test]
    fn retained_program_values_compare_pointers_and_float_trees_without_export() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(998991)),
            ProgramType::Int32Pointer,
        );
        let pointers = [CScalarClass::Int, CScalarClass::Char].map(|class| {
            pointer
                .clone()
                .with_declared_object_class(Some(CAccessClass::Scalar(class)))
        });
        let [left, right] = pointers.each_ref().map(|pointer| {
            let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
            StoredProgramValue::from(ExecutionValue::Shared(root))
        });
        assert_ne!(left.root(), right.root());
        assert_eq!(left == right, pointers[0] == pointers[1]);
        assert_eq!(left.cmp(&right), pointers[0].cmp(&pointers[1]));
        assert!(!left.root().unwrap().has_cached_native_argument());
        assert!(!right.root().unwrap().has_cached_native_argument());

        let floats = [0x3f800000, 0x40000000].map(|bits| {
            OldMachineTerm::Float32Negate(Box::new(OldMachineTerm::uint32_constant(bits)))
        });
        let [left, right] = floats.each_ref().map(|term| {
            let root = KernelTermImport::default().float(KernelFloatType::Float32, term);
            StoredProgramValue::from(ExecutionValue::Shared(root))
        });
        assert!(left != right);
        assert_eq!(left.cmp(&right), floats[0].cmp(&floats[1]));
        assert!(!left.root().unwrap().has_cached_native_argument());
        assert!(!right.root().unwrap().has_cached_native_argument());
    }

    #[test]
    fn retained_algebraic_ordering_keeps_constructor_fields_unboxed() {
        let _session = crate::kernel::VerificationSession::enter();
        let constructors = [1, 2].map(|value| {
            let mut constructor =
                crate::kernel::KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
            constructor.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Integer(IntegerTerm::constant_i64(value))],
            };
            constructor
        });
        let [left, right] = constructors.each_ref().map(|value| {
            StoredAlgebraicTerm::from_root(KernelTermImport::default().algebraic(value)).unwrap()
        });
        assert!(left != right);
        assert_eq!(left.cmp(&right), constructors[0].cmp(&constructors[1]));
        assert!(!left.root().unwrap().has_cached_native_argument());
        assert!(!right.root().unwrap().has_cached_native_argument());
    }

    #[test]
    fn reversed_pointer_fact_lookup_preserves_folded_and_written_keys() {
        let a = Address::symbolic(Variable(982861));
        let b = Address::symbolic(Variable(982862));
        let p = Pointer::new(a.clone(), ProgramType::Int32Pointer);
        let q = Pointer::new(b.clone(), ProgramType::Int32Pointer);
        let facts = [(
            OldConditionTerm::PointerEqual(Box::new(p.clone()), Box::new(q.clone())),
            false,
        )]
        .into_iter()
        .collect::<ConditionFacts>();
        for (pair, expected) in [([&p, &q], Some(false)), ([&q, &p], None)] {
            let query = WrittenPointerEquality::Pointer(pair).stored();
            assert_eq!(facts.stored_value(&query), expected);
            assert!(query.root().unwrap().cached_condition_output().is_none());
        }
        let x = AddressOffset::variable(Variable(982863));
        let y = AddressOffset::constant(3);
        let z = AddressOffset::constant(4);
        for (pair, expected) in [
            (
                WrittenPointerEquality::Address([&a, &b]),
                OldConditionTerm::address_equal(b.clone(), a.clone()),
            ),
            (
                WrittenPointerEquality::Address([&a, &a]),
                crate::kernel::StoredConditionTerm::constant(true),
            ),
            (
                WrittenPointerEquality::Offset([&x, &y]),
                OldConditionTerm::address_offset_equal(y.clone(), x.clone()),
            ),
            (
                WrittenPointerEquality::Offset([&y, &z]),
                crate::kernel::StoredConditionTerm::constant(false),
            ),
            (
                WrittenPointerEquality::Pointer([&p, &q]),
                OldConditionTerm::PointerEqual(Box::new(q.clone()), Box::new(p.clone())).into(),
            ),
            (
                WrittenPointerEquality::Pointer([&p, &p]),
                OldConditionTerm::PointerEqual(Box::new(p.clone()), Box::new(p.clone())).into(),
            ),
        ] {
            assert_eq!(pair.reversed_exact_value(&Default::default()), None);
            for truth in [false, true] {
                let facts = ConditionFacts::default().with_inserted(expected.clone(), truth);
                assert_eq!(pair.reversed_exact_value(&facts), Some(truth));
            }
        }
    }

    #[test]
    fn exact_membership_reads_shared_comparison_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = OldMachineTerm::Variable(Variable(982869));
        let comparison = |format, left, right| OldConditionTerm::Compare {
            format,
            relation: CompareRelation::Equal,
            left: Box::new(left),
            right: Box::new(right),
        };
        let stated = comparison(
            MachineIntegerType::Int32,
            variable.clone(),
            OldMachineTerm::constant(u32::MAX),
        );
        let facts = [(stated.clone(), false)]
            .into_iter()
            .collect::<ConditionFacts>();
        let bits = OldMachineTerm::uint32_constant(u32::MAX);
        for (left, right, expected) in [
            (variable.clone(), bits.clone(), Some(false)),
            (bits, variable, None),
        ] {
            let query = comparison(MachineIntegerType::UInt32, left, right);
            let root = KernelTermImport::for_exact_field_inputs().condition(&query);
            let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
            let indexed = ConditionFacts::default()
                .with_inserted(StoredConditionTerm::constant(true), true)
                .with_inserted(stored.clone(), false);
            assert_eq!(indexed.get(&stated).copied(), expected);
            assert_eq!(indexed.get(&query), Some(&false));
            assert_eq!(facts.stored_value(&stored), expected);
            assert!(root.cached_condition_output().is_none());
        }
    }

    #[test]
    fn exact_overflow_membership_preserves_written_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let op = OverflowOperation::Subtract;
        let word = OldMachineTerm::Variable(Variable(982870));
        let mask = OldMachineTerm::Unary {
            format: MachineIntegerType::UInt32,
            op: MachineUnaryOp::BitwiseNot,
            operand: Box::new(word.clone()),
        };
        let written = StoredConditionTerm::written_overflow(
            format,
            op,
            [&mask, &word].map(MachineOperandView::Old),
        );
        let facts = ConditionFacts::default().with_inserted(written, false);
        let root = KernelTerm::boolean_overflow_raw(
            format,
            op,
            [
                KernelTerm::written_machine_operand(format, &mask),
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982870)),
            ],
        );
        let stored = StoredConditionTerm::from_root(root).unwrap();
        for (condition, expected) in [
            (stored, Some(false)),
            (
                StoredConditionTerm::written_overflow(
                    format,
                    op,
                    [&mask, &word].map(MachineOperandView::Old),
                ),
                Some(false),
            ),
            (
                StoredConditionTerm::written_overflow(
                    format,
                    op,
                    [&word, &mask].map(MachineOperandView::Old),
                ),
                None,
            ),
        ] {
            assert_eq!(facts.stored_value(&condition), expected);
            assert!(
                condition
                    .root()
                    .unwrap()
                    .cached_condition_output()
                    .is_none()
            );
        }
    }

    #[test]
    fn shared_address_comparisons_keep_written_order_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        let a = Address::symbolic(Variable(982866));
        let b = Address::symbolic(Variable(982867));
        let x = AddressOffset::variable(Variable(982868));
        let y = AddressOffset::constant(7);
        let written = [
            OldConditionTerm::AddressEqual(Box::new(a.clone()), Box::new(b.clone())),
            OldConditionTerm::AddressEqual(Box::new(b), Box::new(a)),
            OldConditionTerm::AddressOffsetEqual(Box::new(x.clone()), Box::new(y.clone())),
            OldConditionTerm::AddressOffsetEqual(Box::new(y), Box::new(x)),
        ];
        let stored = written.each_ref().map(|value| {
            StoredConditionTerm::from_root(KernelTermImport::default().condition(value)).unwrap()
        });
        for (i, left) in stored.iter().enumerate() {
            assert!(StoredConditionTerm::constant(false) < *left);
            assert_eq!(hash(left), hash(&written[i]));
            for (j, right) in stored.iter().enumerate() {
                assert_eq!(left.cmp(right), written[i].cmp(&written[j]));
            }
        }
        assert!(
            stored
                .iter()
                .all(|condition| !condition.root().unwrap().has_cached_native_argument())
        );
    }

    #[test]
    fn stored_boolean_connectives_preserve_written_literals_without_eager_legacy_output() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = crate::kernel::StoredConditionTerm::variable(Variable(10993744));
        let written = [
            crate::kernel::StoredConditionTerm::boolean_equal_raw(
                variable.clone(),
                variable.clone(),
            ),
            crate::kernel::StoredConditionTerm::boolean_equal_raw(
                crate::kernel::StoredConditionTerm::constant(false),
                crate::kernel::StoredConditionTerm::constant(true),
            ),
            crate::kernel::StoredConditionTerm::boolean_if_raw(
                crate::kernel::StoredConditionTerm::constant(true),
                variable.clone(),
                variable,
            ),
        ];
        for reverse in [false, true] {
            let mut indexed = ConditionFacts::default();
            for i in 0..written.len() {
                let i = if reverse { written.len() - 1 - i } else { i };
                indexed = indexed.with_inserted(written[i].clone(), i == 1);
            }
            let mut ordered = written.each_ref();
            ordered.sort();
            assert!(indexed.iter_stored().map(|(key, _)| key).eq(ordered));
            for (i, query) in written.iter().enumerate() {
                assert_eq!(indexed.stored_value(query), Some(i == 1));
                assert!(query.root().unwrap().cached_condition_output().is_none());
            }
            assert_eq!(indexed.literal_value(false), None);
            indexed = indexed.with_inserted(StoredConditionTerm::constant(false), true);
            assert_eq!(indexed.literal_value(false), Some(true));
            assert_eq!(indexed.len(), 4);
        }
        assert!(written[0].operand_view().equality().is_some());
        let [left, right] = written[1].operand_view().equality().unwrap();
        assert_eq!(
            [left.constant(), right.constant()],
            [Some(false), Some(true)]
        );
        assert!(written[2].operand_view().conditional().is_some());
    }

    #[test]
    fn retained_condition_ordering_keeps_connectives_unboxed() {
        let _session = crate::kernel::VerificationSession::enter();
        let input = |variable| {
            KernelTerm::boolean_if_raw([
                KernelTerm::boolean_equal_raw([
                    KernelTerm::variable(KernelType::Bool, variable),
                    KernelTerm::boolean_literal(true),
                ]),
                KernelTerm::boolean_literal(true),
                KernelTerm::boolean_literal(false),
            ])
        };
        let roots = [Variable(10993742), Variable(10993743)].map(input);
        let [left, right] = roots
            .each_ref()
            .map(|root| StoredConditionTerm::from_root(root.clone()).unwrap());
        assert!(left < right);
        let repeated = StoredConditionTerm::from_root(input(Variable(10993742))).unwrap();
        assert_eq!(left, repeated);
        assert_eq!(hash(&left), hash(&repeated));
        assert!(roots.iter().all(|root| !root.has_cached_native_argument()));
    }

    #[test]
    fn nested_overflow_keys_follow_the_written_format_operation_and_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b] = [Variable(10994010), Variable(10994011)].map(OldMachineTerm::Variable);
        let fields = [
            (MachineIntegerType::Int32, OverflowOperation::Add, &a, &b),
            (MachineIntegerType::Int32, OverflowOperation::Add, &b, &a),
            (
                MachineIntegerType::Int32,
                OverflowOperation::Subtract,
                &a,
                &b,
            ),
            (MachineIntegerType::Int64, OverflowOperation::Add, &a, &b),
        ];
        let guards = fields.map(|(format, op, left, right)| {
            StoredConditionTerm::written_overflow(
                format,
                op,
                [left, right].map(MachineOperandView::Old),
            )
            .root()
            .unwrap()
            .clone()
        });
        let nested = guards.each_ref().map(|guard| {
            KernelTerm::boolean_if_raw([
                guard.clone(),
                KernelTerm::boolean_literal(true),
                KernelTerm::boolean_literal(false),
            ])
        });
        for (i, field) in fields.iter().enumerate() {
            let key = guards[i].condition_storage_key();
            for (j, other) in fields.iter().enumerate() {
                assert_eq!(
                    key.cmp(&guards[j].condition_storage_key()),
                    field.cmp(other)
                );
                assert_eq!(
                    BooleanOperandView::Shared(&nested[i])
                        .cmp_written(BooleanOperandView::Shared(&nested[j])),
                    field.cmp(other),
                );
                assert_eq!(
                    nested[i]
                        .condition_storage_key()
                        .cmp(&nested[j].condition_storage_key()),
                    field.cmp(other),
                );
            }
            assert!(guards[i].cached_condition_output().is_none());
        }
    }

    #[test]
    fn nested_boolean_comparison_keeps_the_overflow_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::Variable(Variable(10994006));
        let cast = OldMachineTerm::cast_node(
            MachineCastSpelling::Generic,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int32,
            value.clone(),
        );
        let compare = |left| OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::LessThan,
            left: Box::new(left),
            right: Box::new(OldMachineTerm::constant(8)),
        };
        let nested = |condition: &OldConditionTerm| {
            let guard = KernelTermImport::for_exact_field_inputs().condition(condition);
            StoredConditionTerm::from_root(KernelTerm::boolean_if_raw([
                guard.clone(),
                KernelTerm::boolean_equal_raw([guard, KernelTerm::boolean_literal(false)]),
                KernelTerm::boolean_literal(true),
            ]))
            .unwrap()
        };
        let written = compare(cast);
        let stored = nested(&written);
        let root = stored.root().unwrap();
        assert_eq!(root.children()[0], root.children()[1].children()[0]);
        assert_eq!(
            KernelTermExport::condition(&root.children()[0]).unwrap(),
            written
        );
        let facts = ConditionFacts::default().with_inserted(stored.clone(), false);
        assert_eq!(facts.stored_value(&stored), Some(false));
        assert_eq!(facts.stored_value(&nested(&compare(value.clone()))), None);
        assert!(!root.has_cached_native_argument());
        let unusual = compare(OldMachineTerm::Cast {
            spelling: MachineCastSpelling::UInt32From64,
            from: MachineIntegerType::UInt8,
            to: MachineIntegerType::UInt32,
            value: Box::new(value),
        });
        let nested = nested(&unusual);
        let guard = &nested.root().unwrap().children()[0];
        assert_eq!(
            format!("{:?}", KernelTermExport::condition(guard).unwrap()),
            format!("{unusual:?}")
        );
    }

    #[test]
    fn nested_machine_comparison_reuses_the_exact_arithmetic_root() {
        let _session = crate::kernel::VerificationSession::enter();
        for (signed, unsigned, initial, atom) in [
            (
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                OldMachineTerm::uint32_constant(0xf1234567),
                OldMachineTerm::uint32_constant(42),
            ),
            (
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(0xf123456789abcdef),
                OldMachineTerm::uint64_constant(42),
            ),
            (
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                OldMachineTerm::ThreadHandle(ThreadHandleId(10994003)),
                OldMachineTerm::ThreadHandle(ThreadHandleId(10994004)),
            ),
        ] {
            let mut operand = initial;
            for index in 0..24 {
                operand = OldMachineTerm::Unary {
                    format: signed,
                    op: MachineUnaryOp::BitwiseNot,
                    operand: Box::new(OldMachineTerm::Binary {
                        format: unsigned,
                        op: MachineBinaryOp::ShiftRight,
                        left: Box::new(operand),
                        right: Box::new(OldMachineTerm::Variable(Variable(10993900 + index))),
                    }),
                };
            }

            let variable = OldMachineTerm::Variable(Variable(10993999));
            for (relation, left, right) in [
                (CompareRelation::GreaterThan, &atom, &operand),
                (CompareRelation::Equal, &variable, &operand),
                (CompareRelation::Equal, &operand, &variable),
                (CompareRelation::Equal, &operand, &operand),
                (CompareRelation::Equal, &atom, &operand),
                (CompareRelation::Equal, &operand, &atom),
            ] {
                let written = OldConditionTerm::Compare {
                    format: unsigned,
                    relation,
                    left: Box::new(left.clone()),
                    right: Box::new(right.clone()),
                };
                let expected = KernelTermImport::for_exact_field_inputs().condition(&written);
                let stored = StoredConditionTerm::from(written.clone());
                let root = stored.root().expect("shared nested comparison");
                assert_eq!(root, &expected);
                assert_eq!(KernelTermExport::condition(root).unwrap(), written);
                assert_eq!(stored.old_form(), &written);
                assert_eq!(hash(&stored), hash(&written));
            }
        }
    }

    #[test]
    fn stored_machine_comparison_preserves_cast_spelling_and_carriers() {
        use MachineCastSpelling as S;
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        for spelling in [
            S::Generic,
            S::Int64From32,
            S::UInt64From32,
            S::UInt32From64,
            S::Int64FromUInt32,
            S::UInt64FromInt32,
            S::UInt64FromInt64,
        ] {
            let (from, to) = spelling.legacy_formats().unwrap_or((T::Int8, T::UInt32));
            let operand = OldMachineTerm::cast_node(
                spelling,
                from,
                to,
                OldMachineTerm::Variable(Variable(10994005)),
            );
            let condition = |value| OldConditionTerm::Compare {
                format: T::Int64,
                relation: CompareRelation::Equal,
                left: Box::new(value),
                right: Box::new(OldMachineTerm::int64_constant(3)),
            };
            for value in [
                operand.clone(),
                OldMachineTerm::cast_node(S::Generic, to, T::UInt64, operand),
            ] {
                let written = condition(value);
                let stored = StoredConditionTerm::from(written.clone());
                let root = stored.root().expect("shared cast comparison");
                assert_eq!(
                    root,
                    &KernelTermImport::for_exact_field_inputs().condition(&written)
                );
                assert_eq!(KernelTermExport::condition(root).unwrap(), written);
            }
            if spelling.legacy_formats().is_some() {
                let written = condition(OldMachineTerm::Cast {
                    spelling,
                    from: T::UInt8,
                    to,
                    value: Box::new(OldMachineTerm::constant(3)),
                });
                let stored = StoredConditionTerm::from(written.clone());
                assert_eq!(stored.old_form(), &written);
                assert!(stored.root().is_none());
            }
        }
    }

    #[test]
    fn nested_machine_equality_preserves_registered_load_names() {
        let _session = crate::kernel::VerificationSession::enter();
        for (format, kind, one) in [
            (
                MachineIntegerType::Int32,
                LoadKind::Int32,
                OldMachineTerm::constant(1),
            ),
            (
                MachineIntegerType::Int64,
                LoadKind::Bits64,
                OldMachineTerm::int64_constant(1),
            ),
        ] {
            let read = OldMachineTerm::read_named(
                ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
                Address::symbolic(Variable(10994000)),
                kind,
            );
            let (name, _) = crate::kernel::eval::load_variable_for_term(&read).unwrap();
            let operand = OldMachineTerm::Binary {
                format,
                op: MachineBinaryOp::Add,
                left: Box::new(OldMachineTerm::Unary {
                    format,
                    op: MachineUnaryOp::BitwiseNot,
                    operand: Box::new(OldMachineTerm::Variable(name)),
                }),
                right: Box::new(one),
            };
            let written = OldConditionTerm::Compare {
                format,
                relation: CompareRelation::Equal,
                left: Box::new(operand.clone()),
                right: Box::new(OldMachineTerm::Variable(Variable(10994001))),
            };
            let stored = StoredConditionTerm::from(written.clone());
            let root = stored.root().expect("shared equality");
            assert_eq!(KernelTermExport::condition(root).unwrap(), written);
            let numeric = SharedMachineIntegerTerm::import_arithmetic(format, &operand).unwrap();
            assert!(numeric.shared_operand().unwrap().has_machine_reads());
        }
    }

    #[test]
    fn stored_shallow_machine_comparisons_preserve_written_format_relation_and_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        let signed = OldMachineTerm::constant(1);
        let unsigned = OldMachineTerm::uint32_constant(u32::MAX);
        let wide = OldMachineTerm::uint64_constant(u64::MAX);
        for (format, relation, left, right) in [
            (
                MachineIntegerType::Int32,
                CompareRelation::GreaterEqual,
                OldMachineTerm::Unary {
                    format: MachineIntegerType::Int32,
                    op: MachineUnaryOp::BitwiseNot,
                    operand: Box::new(unsigned.clone()),
                },
                OldMachineTerm::Binary {
                    format: MachineIntegerType::UInt32,
                    op: MachineBinaryOp::Divide,
                    left: Box::new(OldMachineTerm::Variable(Variable(10993895))),
                    right: Box::new(signed.clone()),
                },
            ),
            (
                MachineIntegerType::UInt32,
                CompareRelation::Equal,
                unsigned.clone(),
                OldMachineTerm::Variable(Variable(10993893)),
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::GreaterThan,
                OldMachineTerm::Variable(Variable(10993894)),
                wide.clone(),
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::LessEqual,
                OldMachineTerm::Variable(Variable(10993892)),
                OldMachineTerm::Variable(Variable(10993891)),
            ),
            (
                MachineIntegerType::UInt64,
                CompareRelation::Equal,
                wide.clone(),
                wide,
            ),
            (
                MachineIntegerType::Int32,
                CompareRelation::GreaterThan,
                unsigned.clone(),
                signed.clone(),
            ),
            (
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                signed,
                unsigned,
            ),
        ] {
            let written = OldConditionTerm::Compare {
                format,
                relation,
                left: Box::new(left.clone()),
                right: Box::new(right.clone()),
            };
            let fresh = KernelTermImport::for_exact_field_inputs().condition(&written);
            let fresh_condition = StoredConditionTerm::from_root(fresh.clone()).unwrap();
            assert_eq!(hash(&fresh_condition), hash(&written));
            assert_eq!(
                fresh_condition.written_comparison_operands(),
                Some((format, relation, [&left, &right]))
            );
            assert_eq!(hash(&fresh_condition), hash(&written));
            assert!(fresh.cached_condition_output().is_none());
            assert!(!fresh.has_cached_native_argument());
            let stored = StoredConditionTerm::from(written.clone());
            let root = stored.root().expect("shared machine comparison");
            let exported = KernelTermExport::condition(root).unwrap();
            for condition in [&exported, stored.old_form()] {
                let OldConditionTerm::Compare {
                    format: actual_format,
                    relation: actual_relation,
                    left: a,
                    right: b,
                } = condition
                else {
                    panic!("expected written machine comparison");
                };
                assert_eq!((*actual_format, *actual_relation), (format, relation));
                assert_eq!((a.as_ref(), b.as_ref()), (&left, &right));
            }
        }
    }

    #[test]
    fn minted_condition_native_views_reuse_the_produced_output_without_exports() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = OldMachineTerm::if_then_else_stored(
            crate::kernel::StoredConditionTerm::variable(Variable(10993740)),
            OldMachineTerm::Variable(Variable(10993741)),
            OldMachineTerm::constant(3),
        );
        let native = OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::LessEqual,
            left: Box::new(value),
            right: Box::new(OldMachineTerm::constant(9)),
        };
        let exports = KernelTermExport::machine_export_count();
        let stored = StoredConditionTerm::from_minted(native.clone());
        assert!(stored.root().is_some());
        assert_eq!(stored.old_form(), &native);
        assert_eq!(format!("{stored:?}"), format!("{native:?}"));
        let view = BooleanOperandView::Shared(stored.root().unwrap()).native();
        assert!(matches!(&view, std::borrow::Cow::Borrowed(_)));
        assert_eq!(view.as_ref(), &native);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn condition_proposition_storage_keeps_roots_and_native_fact_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        for condition in [
            crate::kernel::StoredConditionTerm::constant(false),
            crate::kernel::StoredConditionTerm::constant(true),
            OldConditionTerm::Compare {
                format: MachineIntegerType::Int32,
                relation: CompareRelation::LessThan,
                left: Box::new(OldMachineTerm::Variable(Variable(10993712))),
                right: Box::new(OldMachineTerm::constant(9)),
            }
            .into(),
            StoredConditionTerm::variable(Variable(10993711)),
        ] {
            let root = condition.kernel_operand();
            for truth in [false, true] {
                let native = Proposition::condition_is(condition.clone(), truth);
                let shared = Proposition::condition_is(
                    StoredConditionTerm::from_root(root.clone()).unwrap(),
                    truth,
                );
                let Proposition::ConditionIs(stored, actual_truth) = shared.clone() else {
                    unreachable!();
                };
                assert_eq!(stored.root(), Some(&root));
                assert_eq!(actual_truth, truth);
                assert_eq!(shared, native);
                assert_eq!(shared.cmp(&native), std::cmp::Ordering::Equal);
                assert_eq!(hash(&shared), hash(&native));
                assert_eq!(format!("{shared:?}"), format!("{native:?}"));
                assert_eq!(shared.old_condition(), native.old_condition());
            }
        }
    }

    #[test]
    fn condition_proposition_visitors_keep_shared_substitution_and_native_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(10993713);
        let condition = OldConditionTerm::Compare {
            format: MachineIntegerType::Int32,
            relation: CompareRelation::Equal,
            left: Box::new(OldMachineTerm::Variable(variable)),
            right: Box::new(OldMachineTerm::constant(3)),
        };
        let root = KernelTermImport::for_exact_field_inputs().condition(&condition);
        let native = Proposition::condition_is(condition, false);
        let shared =
            Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), false);
        for capture in [false, true] {
            let mut expected = Default::default();
            let mut actual = Default::default();
            if capture {
                crate::kernel::reasoning::collect_proposition_capture_variables(
                    &native,
                    &mut expected,
                );
                crate::kernel::reasoning::collect_proposition_capture_variables(
                    &shared,
                    &mut actual,
                );
            } else {
                crate::kernel::reasoning::collect_proposition_bitvector_variables(
                    &native,
                    &mut expected,
                );
                crate::kernel::reasoning::collect_proposition_bitvector_variables(
                    &shared,
                    &mut actual,
                );
            }
            assert_eq!(actual, expected);
            assert!(actual.contains(&variable));
        }
        let replacement = OldMachineTerm::Variable(Variable(10993714));
        let expected = crate::kernel::reasoning::substitute_bitvector_variable_in_proposition(
            &native,
            variable,
            &replacement,
        );
        let actual = crate::kernel::reasoning::substitute_bitvector_variable_in_proposition(
            &shared,
            variable,
            &replacement,
        );
        let Proposition::ConditionIs(stored, _) = &actual else {
            unreachable!();
        };
        assert!(stored.root().is_some());
        assert_eq!(actual, expected);
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/primitives/descriptor_values.rs");
    }
}

// Selected native DTO view for existing output assertions. Production stores
// and value visitors retain their common operands.
#[cfg(test)]
impl ExpressionOutcome<StoredProgramValue> {
    pub(crate) fn old_form(&self) -> ExpressionOutcome {
        self.clone().map_value(Into::into)
    }
}

#[cfg(test)]
mod proposition_outcome_tests {
    use super::*;
    #[test]
    fn expression_theorem_output_keeps_the_evaluators_common_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(10993661));
        let state = ExecutionState::new().with_retained_local("result", root.clone().into());
        let exports = KernelTermExport::machine_export_count();
        let theorem = crate::kernel::prove_program_expression_evaluation(
            state,
            ProgramExpression::Variable("result".into()),
        )
        .unwrap();
        let Proposition::ProgramExpressionEvaluates {
            outcome: ExpressionOutcome::Value(value),
            ..
        } = theorem.proposition()
        else {
            panic!("value");
        };
        assert_eq!(value.root(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod loadable_count_tests {
    use super::*;
    use std::hash::{Hash, Hasher};
    #[test]
    fn loadable_count_inputs_keep_exact_native_format_and_hash() {
        let _session = crate::kernel::VerificationSession::enter();
        let debug = |value: &dyn std::fmt::Debug| format!("{value:?}");
        for wide in [false, true] {
            for bytes in [
                OldMachineTerm::constant(7),
                OldMachineTerm::uint32_constant(7),
                OldMachineTerm::uint64_constant(7),
                OldMachineTerm::Variable(Variable(10993681)),
            ] {
                let stored = StoredMachineTerm::new(
                    if wide {
                        MachineIntegerType::UInt64
                    } else {
                        MachineIntegerType::Int32
                    },
                    bytes.clone(),
                );
                let fact = Proposition::MemoryLoadable {
                    point: Default::default(),
                    memory: SymbolicMemory::new(),
                    base: Address::symbolic(Variable(10993682)),
                    bytes: stored,
                    wide,
                };
                let Proposition::MemoryLoadable {
                    bytes: stored,
                    wide: actual,
                    ..
                } = &fact
                else {
                    unreachable!()
                };
                assert_eq!(*actual, wide);
                assert_eq!(stored.old_form(), &bytes);
                assert_eq!(debug(stored), debug(&bytes));
                let mut a = std::collections::hash_map::DefaultHasher::new();
                let mut b = std::collections::hash_map::DefaultHasher::new();
                stored.hash(&mut a);
                bytes.hash(&mut b);
                assert_eq!(a.finish(), b.finish());
            }
        }
    }
}

#[cfg(test)]
mod term_payload_contract_tests {
    use super::*;
    use crate::kernel::VerificationSession;
    use std::hash::{Hash, Hasher};

    fn hash(value: &impl Hash) -> u64 {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut state);
        state.finish()
    }

    fn algebraic(pointer: Pointer) -> AlgebraicTerm {
        let mut value = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
            ProgramType::Int32Pointer,
        )]);
        value.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(pointer))],
        };
        value
    }

    #[test]
    fn integer_and_algebraic_carriers_preserve_exact_native_identity() {
        let _session = VerificationSession::enter();
        let integers = [
            IntegerTerm::constant_i64(7),
            IntegerTerm::Variable(Variable(991700)),
            IntegerTerm::Add(
                IntegerTerm::Variable(Variable(991700)).into(),
                IntegerTerm::constant_i64(0).into(),
            ),
        ];
        for value in &integers {
            let stored = StoredIntegerTerm::from(value.clone());
            assert!(
                stored
                    .root()
                    .is_some_and(KernelTerm::is_mathematical_integer)
            );
            assert_eq!(stored.old_form(), value);
            assert_eq!(hash(&stored), hash(value));
            assert_eq!(format!("{stored:?}"), format!("{value:?}"));
            for other in &integers {
                let other_stored = StoredIntegerTerm::from(other.clone());
                assert_eq!(stored == other_stored, value == other);
                assert_eq!(stored.cmp(&other_stored), value.cmp(other));
            }
            let retained = StoredIntegerTerm::from_root(
                KernelTermImport::for_exact_field_inputs().integer(&value.clone().into()),
            )
            .unwrap();
            assert_eq!(retained.old_form(), value);
            assert_eq!(retained, stored);
            assert_eq!(hash(&retained), hash(value));
            assert_eq!(stored.into_native_compat(), *value);
        }
        let pointer = Pointer::new(
            Address::symbolic(Variable(991701)),
            ProgramType::Int32Pointer,
        );
        let values = [
            algebraic(pointer.clone()),
            algebraic(pointer.with_declared_object_class(Some(
                crate::kernel::effective_type::CAccessClass::Scalar(
                    crate::kernel::effective_type::CScalarClass::Int,
                ),
            ))),
        ];
        for value in &values {
            let input = StoredAlgebraicTerm::from(value.clone());
            let root = KernelTermImport::for_exact_field_inputs().algebraic(value);
            let retained = StoredAlgebraicTerm::from_root(root).unwrap();
            assert!(input.root().is_none());
            for stored in [&input, &retained] {
                assert_eq!(stored.old_form(), value);
                assert_eq!(format!("{stored:?}"), format!("{value:?}"));
                assert_eq!(hash(stored), hash(value));
                for other in &values {
                    let other = StoredAlgebraicTerm::from(other.clone());
                    assert_eq!(stored == &other, value == other.old_form());
                    assert_eq!(stored.cmp(&other), value.cmp(other.old_form()));
                }
            }
            let pointer = |value: &AlgebraicTerm| {
                let AlgebraicTermNode::Constructor { fields, .. } = &value.node else {
                    unreachable!()
                };
                let AlgebraicValue::Program(ProgramValue::Pointer(pointer)) = &fields[0] else {
                    unreachable!()
                };
                pointer.object_class()
            };
            assert_eq!(pointer(retained.old_form()), pointer(value));
        }
    }

    #[test]
    fn machine_descriptor_admission_preserves_word32_format_and_rejects_nonmachine_sorts() {
        let _session = VerificationSession::enter();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let variables = [Variable(991710), Variable(991711)];
            let root = KernelTerm::arithmetic_binary(
                format,
                MachineBinaryOp::Add,
                variables.map(|variable| {
                    KernelTerm::variable(KernelType::Program(format.program_type()), variable)
                }),
            )
            .unwrap();
            let stored =
                StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(stored.clone().root().map(KernelTerm::id), Some(root.id()));
            assert!(!root.has_cached_native_argument());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let native = OldMachineTerm::Binary {
                format,
                op: MachineBinaryOp::Add,
                left: Box::new(OldMachineTerm::Variable(variables[0])),
                right: Box::new(OldMachineTerm::Variable(variables[1])),
            };
            let input = StoredMachineTerm::from(native.clone());
            assert_eq!(stored.old_form(), &native);
            assert_eq!(stored, input);
            assert_eq!(hash(&stored), hash(&native));
        }
        for ty in [KernelType::Bool, KernelType::Program(ProgramType::Float32)] {
            let root = KernelTerm::variable(ty, Variable(991712));
            assert!(StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).is_none());
            assert!(!root.has_cached_native_argument());
        }
    }

    #[test]
    fn retained_and_native_payload_clones_keep_growing_prefixes_unmaterialized() {
        let _session = VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(Vec::new()).algebraic_type;
        for size in [16, 64, 256] {
            let mut integer = KernelTerm::variable(KernelType::Integer, Variable(991720));
            let mut algebraic =
                KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(991721));
            for _ in 0..size {
                integer = KernelTerm::integer_operation(
                    KernelIntegerOperator::Add,
                    vec![integer.clone(), integer],
                )
                .unwrap();
                algebraic = KernelTerm::algebraic_call(
                    ty.clone(),
                    "stored_shared_dag".into(),
                    vec![(algebraic.clone(), None), (algebraic, None)],
                );
            }
            let exports = (
                KernelTermExport::machine_export_count(),
                KernelTermExport::algebraic_export_count(),
            );
            let integers = StoredIntegerTerm::from_root(integer.clone()).unwrap();
            let algebraics = StoredAlgebraicTerm::from_root(algebraic.clone()).unwrap();
            for _ in 0..32 {
                assert_eq!(
                    integers.clone().root().map(KernelTerm::id),
                    Some(integer.id())
                );
                assert_eq!(
                    algebraics.clone().root().map(KernelTerm::id),
                    Some(algebraic.id())
                );
                assert!(!integer.has_cached_native_argument());
                assert!(!algebraic.has_cached_native_argument());
            }
            assert_eq!(
                (
                    KernelTermExport::machine_export_count(),
                    KernelTermExport::algebraic_export_count()
                ),
                exports
            );
            let native = StoredIntegerTerm::from(IntegerTerm::Variable(Variable(991722)));
            assert!(std::ptr::eq(native.old_form(), native.clone().old_form()));
        }
    }

    #[test]
    fn consuming_program_storage_moves_an_owned_native_address_prefix() {
        for size in [16, 64, 256] {
            let mut offset = AddressOffset::constant(0);
            for index in 0..size {
                offset = AddressOffset::raw_add(
                    offset,
                    AddressOffset::variable(Variable(991730 + index)),
                );
            }
            let value = ProgramValue::pointer(Address::new(
                AddressBase::Symbolic(Variable(991729)),
                offset,
            ));
            let ProgramValue::Pointer(pointer) = &value else {
                unreachable!()
            };
            let OffsetView::Add(left, right) = pointer.address().offset.view() else {
                unreachable!()
            };
            let allocations = [std::ptr::from_ref(left), std::ptr::from_ref(right)];
            let value = ProgramValue::from(StoredProgramValue::from(value));
            let ProgramValue::Pointer(pointer) = value else {
                unreachable!()
            };
            let address = pointer.into_pointer();
            let OffsetView::Add(left, right) = address.offset.view() else {
                unreachable!()
            };
            assert_eq!(
                [std::ptr::from_ref(left), std::ptr::from_ref(right)],
                allocations
            );
        }
    }
}
