//! Keys project shared syntax without caching an enclosing native value tree.
//! Selected opaque leaves retain the existing native descriptor contract.
use super::*;
use std::{
    cmp::Ordering,
    hash::{Hash, Hasher},
    sync::Arc,
};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) struct BooleanStorageKey(BooleanKeyKind);

// A written cast retains the condition's existing key across storage handoffs.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum BooleanKeyKind {
    Word(ScalarStorageKey),
    Cast(MachineIntegerType, ConditionStorageKey),
}

impl BooleanStorageKey {
    pub(super) fn native(word: &OldMachineTerm) -> Self {
        Self(match word {
            OldMachineTerm::BoolCast { to, value } => {
                BooleanKeyKind::Cast(*to, ConditionStorageKey::stored(value))
            }
            _ => BooleanKeyKind::Word(ScalarStorageKey::native(word)),
        })
    }

    pub(super) fn shared(root: &KernelTerm) -> Self {
        if root.ty() == &KernelType::Program(ProgramType::Bool) {
            return match root.node() {
                KernelTermNode::Variable(_)
                | KernelTermNode::ImportedScalar(_)
                | KernelTermNode::Match(_) => root.scalar_storage_key().into_boolean(),
                KernelTermNode::ObservedArgument(_) | KernelTermNode::CallArgument(_) => {
                    let Some(PureFunctionArgument::Value(ProgramValue::Bool(word))) =
                        root.written_argument()
                    else {
                        unreachable!("raw Boolean argument");
                    };
                    Self::native(word)
                }
                _ => unreachable!("raw Boolean carrier"),
            };
        }
        let format = MachineIntegerType::UInt8;
        Self(match BooleanOperandView::Shared(root).constant() {
            Some(value) => BooleanKeyKind::Word(ScalarStorageKey::from_atom(ScalarAtom::Constant(
                format,
                u128::from(value),
            ))),
            None => BooleanKeyKind::Cast(format, root.condition_storage_key()),
        })
    }
}
impl PartialOrd for BooleanStorageKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for BooleanStorageKey {
    fn cmp(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (BooleanKeyKind::Word(a), BooleanKeyKind::Word(b)) => a.cmp(b),
            (BooleanKeyKind::Cast(at, a), BooleanKeyKind::Cast(bt, b)) => {
                at.cmp(bt).then_with(|| a.cmp(b))
            }
            (BooleanKeyKind::Word(a), BooleanKeyKind::Cast(..)) => {
                a.written_rank().cmp(&BOOL_CAST_RANK)
            }
            (BooleanKeyKind::Cast(..), BooleanKeyKind::Word(b)) => {
                BOOL_CAST_RANK.cmp(&b.written_rank())
            }
        }
    }
}

// Written variant order shared by the scalar and floating-point keys.
const PURE_APPLICATION_RANK: u8 = 6;
const CLICK_APPLICATION_RANK: u8 = 7;
const FLOAT32_NEGATE_RANK: u8 = 13;
const FLOAT32_BINARY_RANK: u8 = 14;
const FLOAT64_NEGATE_RANK: u8 = 15;
const FLOAT64_BINARY_RANK: u8 = 16;
const BOOL_CAST_RANK: u8 = 17;

#[derive(Clone, Debug)]
pub(in crate::kernel) struct ConditionStorageKey(Arc<ConditionKeyData>);
#[derive(Debug, Hash)]
struct ConditionKeyData {
    shape: ConditionShape,
    fingerprint: u64,
}
#[derive(Debug, Hash)]
enum ConditionShape {
    Atom(AtomicConditionKey),
    If([ConditionStorageKey; 3]),
    Equal([ConditionStorageKey; 2]),
}
impl ConditionStorageKey {
    fn new(shape: ConditionShape) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        shape.hash(&mut hash);
        Self(Arc::new(ConditionKeyData {
            shape,
            fingerprint: hash.finish(),
        }))
    }
    pub(in crate::kernel) fn shared(root: &KernelTerm) -> Self {
        match root.node() {
            KernelTermNode::BoolIf { arguments } => Self::new(ConditionShape::If(
                arguments.each_ref().map(KernelTerm::condition_storage_key),
            )),
            KernelTermNode::BoolEqual { arguments } => Self::new(ConditionShape::Equal(
                arguments.each_ref().map(KernelTerm::condition_storage_key),
            )),
            KernelTermNode::Call { name, arguments } => {
                let identity = if let Some(identity) = root.cached_boolean_call_identity() {
                    identity
                } else if let Some(application) = root.written_boolean_application() {
                    application.identity()
                } else {
                    let identity =
                        SharedPureApplication::identity_for_boolean_call(name, arguments, |arg| {
                            uses_nested_call_key(arg)
                                .then(|| arg.condition_storage_key().call_identity())
                        });
                    root.retain_boolean_call_identity(identity)
                };
                Self::new(ConditionShape::Atom(AtomicConditionKey::Call(identity)))
            }
            KernelTermNode::BoolLiteral(value) => {
                Self::new(ConditionShape::Atom(AtomicConditionKey::Constant(*value)))
            }
            KernelTermNode::Variable(variable) => Self::new(ConditionShape::Atom(
                AtomicConditionKey::Variable(*variable),
            )),
            KernelTermNode::IntegerCompare { .. }
                if let Some((operator, operands)) =
                    crate::kernel::machine_integer::comparison::written_integer_comparison(
                        BooleanOperandView::Shared(root),
                    ) =>
            {
                Self::new(ConditionShape::Atom(AtomicConditionKey::IntegerComparison(
                    operator, operands,
                )))
            }
            KernelTermNode::BoolCompare { .. } | KernelTermNode::BoolOverflow { .. } => {
                Self::new(ConditionShape::Atom(
                    AtomicConditionKey::machine_predicate(BooleanOperandView::Shared(root))
                        .expect("machine predicate key"),
                ))
            }
            _ if let Some(key) = root.value_predicate_key() => Self::new(ConditionShape::Atom(key)),
            _ => Self::new(ConditionShape::Atom(
                BooleanOperandView::Shared(root)
                    .pointer_equality()
                    .expect("pointer equality")
                    .atomic_key(),
            )),
        }
    }
    pub(in crate::kernel) fn call_identity(&self) -> Arc<PureApplicationIdentity> {
        let ConditionShape::Atom(AtomicConditionKey::Call(identity)) = &self.0.shape else {
            unreachable!("Boolean call key")
        };
        identity.clone()
    }
    fn stored(term: &StoredConditionTerm) -> Self {
        term.operand_view().root().condition_storage_key()
    }
}
impl ConditionShape {
    fn rank(&self) -> u8 {
        match self {
            Self::Atom(_) => 0,
            Self::If(_) => 1,
            Self::Equal(_) => 2,
        }
    }
}
impl Hash for ConditionStorageKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state);
    }
}
impl PartialEq for ConditionStorageKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}
impl Eq for ConditionStorageKey {}
impl PartialOrd for ConditionStorageKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ConditionStorageKey {
    fn cmp(&self, other: &Self) -> Ordering {
        let mut pending = vec![(self, other)];
        let mut seen = std::collections::HashSet::new();
        while let Some((a, b)) = pending.pop() {
            if Arc::ptr_eq(&a.0, &b.0) || !seen.insert((Arc::as_ptr(&a.0), Arc::as_ptr(&b.0))) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            let order = a.0.shape.rank().cmp(&b.0.shape.rank());
            if !order.is_eq() {
                return order;
            }
            match (&a.0.shape, &b.0.shape) {
                (ConditionShape::Atom(a), ConditionShape::Atom(b)) => {
                    let order = a.cmp(b);
                    if !order.is_eq() {
                        return order;
                    }
                }
                (ConditionShape::If(a), ConditionShape::If(b)) => {
                    pending.extend(a.iter().zip(b).rev())
                }
                (ConditionShape::Equal(a), ConditionShape::Equal(b)) => {
                    pending.extend(a.iter().zip(b).rev())
                }
                _ => unreachable!("same condition key rank"),
            }
        }
        Ordering::Equal
    }
}

/// Native ProgramValue variant order. Numeric local keys live in the separate
/// machine-observation family; numeric memory cells keep native structural keys.
/// Exact program value identity for descriptor storage and typed call arguments.
/// Local numeric observations use a different key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum ProgramStorageKey {
    Scalar(ProgramType, ScalarStorageKey),
    Boolean(BooleanStorageKey),
    Pointer(PointerStorageKey),
    Algebraic(AlgebraicStorageKey),
    Void,
    PointerInteger(Arc<PointerIntegerStorageKey>),
}

/// The complete word keeps the C numeric carrier, pointer identity, and tag.
/// The pointer's written declaration belongs to its producer.
#[derive(Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) struct PointerIntegerStorageKey {
    numeric: ProgramStorageKey,
    pointer: PointerStorageKey,
    kind: PointerIntegerKind,
}

impl ProgramStorageKey {
    pub(in crate::kernel) fn for_value(value: &ExecutionValue) -> Self {
        match value {
            ExecutionValue::Native(value) => Self::native(value),
            ExecutionValue::Shared(root) => {
                // The execution handoff borrows the call's written carrier.
                // Nested call arguments instead follow structural export.
                if matches!(root.node(), KernelTermNode::Call { .. })
                    && MachineIntegerType::from_program_type(value.program_type()).is_some()
                {
                    if let Some(application) = root.captured_machine_application() {
                        return Self::Scalar(
                            value.program_type(),
                            ScalarStorageKey::captured_call(application),
                        );
                    }
                    let word = root.machine_conversion_leaf().expect("machine result call");
                    return Self::Scalar(value.program_type(), ScalarStorageKey::native(word));
                }
                Self::shared(root)
            }
        }
    }

    pub(in crate::kernel) fn native(value: &ProgramValue) -> Self {
        if let Some((format, operand)) = value.written_integer_operand() {
            let key = match operand {
                MachineOperandView::Old(word) => ScalarStorageKey::native(word),
                MachineOperandView::Shared(root) => root.scalar_storage_key(),
            };
            return Self::Scalar(format.program_type(), key);
        }
        match value {
            crate::kernel::integer_c_value!(_) => unreachable!("handled machine integer"),
            ProgramValue::Float32(word) | ProgramValue::Float64(word) => {
                Self::Scalar(value.program_type(), ScalarStorageKey::native(word))
            }
            ProgramValue::Bool(word) => Self::Boolean(BooleanStorageKey::native(word)),
            ProgramValue::Pointer(pointer) => Self::Pointer(PointerStorageKey::native(pointer)),
            ProgramValue::Parameter(value) => Self::Algebraic(AlgebraicStorageKey::native(value)),
            ProgramValue::Void => Self::Void,
            ProgramValue::PointerInteger(word) => {
                Self::complete_pointer_word(Self::native(&word.numeric), &word.pointer, &word.kind)
            }
        }
    }

    pub(super) fn complete_pointer_word(
        numeric: Self,
        pointer: &Pointer,
        kind: &PointerIntegerKind,
    ) -> Self {
        Self::PointerInteger(Arc::new(PointerIntegerStorageKey {
            numeric,
            pointer: PointerStorageKey::native(pointer),
            kind: kind.clone(),
        }))
    }

    pub(super) fn shared(root: &KernelTerm) -> Self {
        if let Some(producer) = root.written_machine_slot() {
            return producer.storage_key().clone();
        }
        if let Some(PureFunctionArgument::Value(value)) = root.written_argument() {
            return Self::native(value);
        }
        if root.pointer_payload().is_some() {
            return Self::Pointer(pointer_for_root(root));
        }
        match (root.ty(), root.node()) {
            (KernelType::Algebraic(_), _) => Self::Algebraic(algebraic_for_root(root)),
            (_, KernelTermNode::ProgramParameter { operand }) => {
                Self::Algebraic(algebraic_for_root(operand))
            }
            (KernelType::Bool | KernelType::Program(ProgramType::Bool), _) => {
                Self::Boolean(BooleanStorageKey::shared(root))
            }
            (KernelType::Program(ty), KernelTermNode::ImportedScalar(input)) => {
                debug_assert_ne!(*ty, ProgramType::Bool);
                Self::Scalar(input.carrier(), root.scalar_storage_key())
            }
            (KernelType::Program(ty), _)
                if MachineIntegerType::from_program_type(*ty).is_some()
                    || KernelFloatType::from_program_type(*ty).is_some() =>
            {
                Self::Scalar(*ty, root.scalar_storage_key())
            }
            _ => Self::native(
                root.program_value_native_compat()
                    .expect("program storage key"),
            ),
        }
    }

    pub(super) fn hash_memory<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Void => isize::from(self.rank()).hash(state),
            Self::Scalar(ty, key)
                if MachineIntegerType::from_program_type(*ty).is_some()
                    && let Some(atom) = key.atom() =>
            {
                // Match the native ProgramValue discriminant and word fields
                // consumed by the cold memory-cell hash path.
                isize::from(self.rank()).hash(state);
                atom.hash(state);
            }
            key => key.hash(state),
        }
    }

    fn rank(&self) -> u8 {
        match self {
            Self::Boolean(_) => 2,
            Self::Pointer(_) => 15,
            Self::Algebraic(_) => 16,
            Self::Scalar(ty, _) => scalar_carrier_rank(*ty),
            Self::PointerInteger(_) => 0,
            Self::Void => 1,
        }
    }
}

pub(super) fn scalar_carrier_rank(ty: ProgramType) -> u8 {
    match ty {
        ProgramType::Int8 => 3,
        ProgramType::Int16 => 4,
        ProgramType::Int32 => 5,
        ProgramType::UInt8 => 6,
        ProgramType::UInt16 => 7,
        ProgramType::UInt32 => 8,
        ProgramType::Int64 => 9,
        ProgramType::UInt64 => 10,
        ProgramType::Int128 => 11,
        ProgramType::UInt128 => 12,
        ProgramType::Float32 => 13,
        ProgramType::Float64 => 14,
        _ => unreachable!("scalar program carrier"),
    }
}

impl Hash for ProgramStorageKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.rank().hash(state);
        match self {
            Self::Scalar(_, key) => key.hash(state),
            Self::Boolean(key) => key.hash(state),
            Self::Pointer(key) => key.hash(state),
            Self::Algebraic(key) => key.hash(state),
            Self::PointerInteger(word) => word.hash(state),
            Self::Void => (),
        }
    }
}

impl PartialOrd for ProgramStorageKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ProgramStorageKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.rank()
            .cmp(&other.rank())
            .then_with(|| match (self, other) {
                (Self::Scalar(_, a), Self::Scalar(_, b)) => a.cmp(b),
                (Self::Boolean(a), Self::Boolean(b)) => a.cmp(b),
                (Self::Pointer(a), Self::Pointer(b)) => a.cmp(b),
                (Self::Algebraic(a), Self::Algebraic(b)) => a.cmp(b),
                (Self::PointerInteger(a), Self::PointerInteger(b)) => a.cmp(b),
                (Self::Void, Self::Void) => Ordering::Equal,
                _ => unreachable!("same program value rank"),
            })
    }
}

impl Drop for ConditionStorageKey {
    fn drop(&mut self) {
        fn take(key: &mut ConditionStorageKey, pending: &mut Vec<ConditionStorageKey>) {
            if let Some(data) = Arc::get_mut(&mut key.0) {
                match std::mem::replace(
                    &mut data.shape,
                    ConditionShape::Atom(AtomicConditionKey::Constant(false)),
                ) {
                    ConditionShape::If(children) => pending.extend(children),
                    ConditionShape::Equal(children) => pending.extend(children),
                    ConditionShape::Atom(_) => {}
                }
            }
        }
        let mut pending = Vec::new();
        take(self, &mut pending);
        while let Some(mut child) = pending.pop() {
            take(&mut child, &mut pending);
        }
    }
}

mod pointer;
pub(in crate::kernel) use pointer::for_root as pointer_for_root;
pub(in crate::kernel) use pointer::{AddressKey, OffsetKey, PointerStorageKey, offset_for_root};

mod algebraic;
pub(in crate::kernel) use algebraic::AlgebraicStorageKey;
pub(in crate::kernel) use algebraic::for_root as algebraic_for_root;

mod scalar;
pub(crate) use scalar::ScalarStorageKey;
pub(in crate::kernel) use scalar::{
    ArgumentKey, ArrayArgumentKey, ArrayReadStateKey, ScalarAtom, ScalarLookupKey,
};

thread_local! {
    // Syntax is immutable across state restores, but a fresh verification must
    // pay for its own selected key construction regardless of earlier runs.
    static CONDITION_KEYS: std::cell::RefCell<crate::id_hash::U64Map<ConditionStorageKey>> = Default::default();
}
pub(in crate::kernel) fn clear_session_key_memos() {
    CONDITION_KEYS.with(|keys| keys.borrow_mut().clear());
    scalar::clear_session_key_memos();
    algebraic::clear_session_key_memos();
    pointer::clear_session_key_memos();
}
// A previously supplied Boolean word can carry the producer's exact spelling.
// Only a call that would produce its own word takes the direct identity path.
fn uses_nested_call_key(root: &KernelTerm) -> bool {
    root.ty() == &KernelType::Bool && matches!(root.node(), KernelTermNode::Call { .. })
}

pub(in crate::kernel) fn condition_for_root(source: &KernelTerm) -> ConditionStorageKey {
    CONDITION_KEYS.with(|keys| {
        let mut pending = vec![(source, false)];
        while let Some((root, finish)) = pending.pop() {
            if keys.borrow().contains_key(&root.id()) {
                continue;
            }
            if !finish {
                match root.node() {
                    KernelTermNode::BoolIf { arguments } => {
                        pending.push((root, true));
                        pending.extend(arguments.iter().rev().map(|child| (child, false)));
                        continue;
                    }
                    KernelTermNode::BoolEqual { arguments } => {
                        pending.push((root, true));
                        pending.extend(arguments.iter().rev().map(|child| (child, false)));
                        continue;
                    }
                    KernelTermNode::Call { arguments, .. }
                        if root.cached_boolean_call_identity().is_none()
                            && root.written_boolean_application().is_none() =>
                    {
                        pending.push((root, true));
                        pending.extend(
                            arguments
                                .iter()
                                .rev()
                                .filter(|arg| uses_nested_call_key(arg))
                                .map(|child| (child, false)),
                        );
                        continue;
                    }
                    _ => {}
                }
            }
            let key = ConditionStorageKey::shared(root);
            keys.borrow_mut().insert(root.id(), key);
        }
        keys.borrow()
            .get(&source.id())
            .expect("condition storage key")
            .clone()
    })
}

pub(in crate::kernel) fn scalar_for_root(root: &KernelTerm) -> ScalarStorageKey {
    scalar::for_root(root)
}
