//! Exact mathematical integer terms.
//!
//! `IntegerTerm` is deliberately separate from `OldMachineTerm`: the latter
//! is also the arena for C machine values and therefore carries machine-width
//! and overflow semantics.  Mathematical integers have no C representation.

use super::*;
#[cfg(test)]
use crate::kernel::constant_u32;
use crate::kernel::execution_value::storage_keys::{
    AddressKey, ArgumentKey, ScalarAtom, ScalarStorageKey,
};
use crate::kernel::{MachineCastSpelling, cast_term};
mod arithmetic_imports;
mod machine_view;
mod operand_correspondence;
#[cfg(test)]
use crate::kernel::CompareRelation;
pub(crate) use machine_view::{
    MachineCallWords, MachineOperandView, WrittenMachineLeaf, clear_shared_machine_variable_cache,
    shared_machine_conversion_leaves, shared_machine_read_leaves, shared_machine_read_uses,
    shared_machine_syntax_variables,
};
use num_bigint::BigInt;
#[cfg(test)]
use num_traits::ToPrimitive;
use num_traits::{One, Zero};
pub(crate) use operand_correspondence::{
    machine_operand_syntax_cmp, shared_condition_operand_leaf_pairs, shared_machine_syntax_equal,
    shared_operand_leaf_pairs, shared_state_read_pairs,
};
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::str::FromStr;
use std::sync::{Arc, Mutex, OnceLock, Weak};

fn charge_integer_bits(value: &BigInt) {
    // BigInt arithmetic and hashing scale with the magnitude, so account for
    // the encoded bit length rather than charging every numeral as a unit.
    crate::instrumentation::record_deterministic_work(value.bits() as usize + 1);
}

fn charge_binary_bits(left: &BigInt, right: &BigInt) {
    charge_integer_bits(left);
    charge_integer_bits(right);
}

fn charge_multiply_bits(left: &BigInt, right: &BigInt) {
    crate::instrumentation::record_deterministic_work(
        (left.bits() as usize + 1).saturating_mul(right.bits() as usize + 1),
    );
}

/// A symbolic, signed, unbounded mathematical integer.
///
/// The constructors below perform only root-local canonicalization.  Terms
/// are built bottom-up throughout the kernel, so looking through a complete
/// child tree here would make a long expression quadratic.  Public enum
/// variants remain useful for deserialization and test construction; callers
/// requiring canonical forms should use the constructors.
pub enum IntegerTerm {
    Constant(BigInt),
    Variable(Variable),
    Machine(SharedMachineIntegerTerm),
    Negate(SharedIntegerTerm),
    Add(SharedIntegerTerm, SharedIntegerTerm),
    Subtract(SharedIntegerTerm, SharedIntegerTerm),
    Multiply(SharedIntegerTerm, SharedIntegerTerm),
    /// Explicit truncation toward zero for guarded native machine division.
    /// A zero divisor stays opaque; this is not the surface Integer / policy.
    TruncatingQuotient(SharedIntegerTerm, SharedIntegerTerm),
    TruncatingRemainder(SharedIntegerTerm, SharedIntegerTerm),
    /// An opaque pure specification function application.  The body is
    /// exposed only by the checked `unfold` rule.
    PureFunctionApplication(SharedPureApplication),
    /// Exhaustive elimination of an algebraic value. Unknown scrutinees stay
    /// symbolic until a checked constructor value permits iota reduction.
    AlgebraicMatch {
        scrutinee: Box<AlgebraicTerm>,
        arms: Vec<AlgebraicIntegerMatchArm>,
    },
    /// A conditional Integer value, the counterpart of the machine
    /// `OldMachineTerm::If`. Built by [`IntegerTerm::if_then_else`], so a
    /// constant condition or equal branches never stand.
    If {
        condition: crate::kernel::StoredConditionTerm,
        then_term: SharedIntegerTerm,
        else_term: SharedIntegerTerm,
    },
    RangeFold {
        index: IntegerRangeFoldIndex,
        initial: SharedIntegerTerm,
        accumulator: Variable,
        item: Variable,
        body: SharedIntegerTerm,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct AlgebraicIntegerMatchArm {
    pub variant: String,
    pub bindings: Vec<AlgebraicValue>,
    pub body: SharedIntegerTerm,
    /// The written names of `bindings`, for printing only.
    pub binding_names: crate::kernel::BindingNames,
}

/// Canonical shallow node for an opaque pure function application.
/// Integer and pointer results share argument interning, but retain separate
/// value sorts; no pointer is interpreted as a numeric address.
#[derive(Clone)]
pub struct SharedPureApplication(Arc<SharedPureApplicationNode>);

/// The original name remains available for users of the Integer term API.
pub type SharedIntegerApplication = SharedPureApplication;

/// The semantic identity of a pure application. Equality and order are by
/// `id`, an allocation counter that depends on what the process interned
/// before; hashing writes `fingerprint`, the interner's hash of the name and
/// argument keys, so a hash over the identity depends only on its content.
#[derive(Debug)]
pub(crate) struct PureApplicationIdentity {
    pub(super) id: u64,
    fingerprint: u64,
}

impl PartialEq for PureApplicationIdentity {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for PureApplicationIdentity {}
impl PartialOrd for PureApplicationIdentity {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PureApplicationIdentity {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id.cmp(&other.id)
    }
}
impl Hash for PureApplicationIdentity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.fingerprint.hash(state);
    }
}

struct SharedPureApplicationNode {
    identity: Arc<PureApplicationIdentity>,
    name: String,
    arguments: ApplicationArguments,
    native_output: OnceLock<OldMachineTerm>,
    common_arguments: Mutex<Option<PreparedApplicationArguments>>,
}

enum ApplicationArguments {
    Descriptors(Vec<PureFunctionArgument>),
    Slots {
        slots: Vec<ApplicationSlot>,
        written: OnceLock<Vec<PureFunctionArgument>>,
        rebuilt: bool,
    },
}

/// One checked action for an argument at its original index.
pub(in crate::kernel) enum ApplicationSlotRewrite {
    Keep,
    BoxedMachine(KernelTerm),
    Descriptor(PureFunctionArgument),
}

/// One argument from the selected application, in its original slot.
/// Reading a slot never assembles the native argument or the complete call.
pub(crate) enum ApplicationArgumentView<'a> {
    Scalar(&'a crate::kernel::RetainedProgramValue),
    Descriptor(&'a PureFunctionArgument),
}

#[derive(Debug)]
pub(in crate::kernel) enum ApplicationSlot {
    Scalar {
        producer: crate::kernel::RetainedProgramValue,
        output: OnceLock<PureFunctionArgument>,
    },
    Input(PureFunctionArgument),
}

impl ApplicationSlot {
    pub(in crate::kernel) fn new(argument: PureFunctionArgument) -> Self {
        match argument {
            PureFunctionArgument::Value(value) if Self::retains_scalar(&value) => Self::Scalar {
                producer: crate::kernel::RetainedProgramValue::boxed_scalar(value),
                output: OnceLock::new(),
            },
            other => Self::Input(other),
        }
    }

    fn retains_scalar(value: &ProgramValue) -> bool {
        matches!(
            value,
            integer_c_value!(_)
                | ProgramValue::Float32(_)
                | ProgramValue::Float64(_)
                | ProgramValue::PointerInteger(_)
        )
    }

    pub(in crate::kernel) fn written(&self) -> &PureFunctionArgument {
        match self {
            Self::Scalar { producer, output } => {
                output.get_or_init(|| PureFunctionArgument::Value(producer.old_form().clone()))
            }
            Self::Input(argument) => argument,
        }
    }

    fn scalar_producer(&self) -> Option<&crate::kernel::RetainedProgramValue> {
        match self {
            Self::Scalar { producer, .. } => Some(producer),
            Self::Input(_) => None,
        }
    }

    fn machine_producer(&self) -> Option<&crate::kernel::RetainedProgramValue> {
        let producer = self.scalar_producer()?;
        if producer.is_pointer_integer() {
            return None;
        }
        MachineIntegerType::from_program_type(producer.program_type())?;
        Some(producer)
    }

    fn retained_match_argument(&self) -> Option<&KernelTerm> {
        let root = self.machine_producer()?.root()?;
        matches!(root.node(), KernelTermNode::Match(_)).then_some(root)
    }

    /// A boxed argument already owns the written match arms or call slots.
    pub(in crate::kernel) fn retained_compound_machine_argument(&self) -> Option<&KernelTerm> {
        let root = self.machine_producer()?.root()?;
        (matches!(
            root.node(),
            KernelTermNode::Match(_) | KernelTermNode::MachineWordCall { .. }
        ) || root.node().written_word_slots().is_some())
        .then_some(root)
    }
}

struct PreparedApplicationArguments {
    thread: std::thread::ThreadId,
    generation: u64,
    values: HashMap<usize, Option<KernelTerm>>,
}

#[derive(Clone, Eq, PartialEq, Hash)]
enum PureApplicationArgumentKey {
    Machine(SharedMachineIntegerTerm),
    Float(
        ProgramType,
        crate::kernel::execution_value::storage_keys::ScalarStorageKey,
    ),
    AlgebraicVariable(AlgebraicType, Variable),
    Descriptor(ArgumentKey),
    BooleanCall(Arc<PureApplicationIdentity>),
    Array(crate::kernel::execution_value::storage_keys::ArrayArgumentKey),
}

impl PureApplicationArgumentKey {
    fn from_written_slot(slot: &ApplicationSlot) -> Self {
        slot.scalar_producer()
            .and_then(Self::from_scalar_producer)
            .unwrap_or_else(|| Self::from_descriptor(slot.written()))
    }

    fn from_scalar_producer(producer: &crate::kernel::RetainedProgramValue) -> Option<Self> {
        use crate::kernel::execution_value::storage_keys::ProgramStorageKey;

        let ty = producer.program_type();
        if producer.is_pointer_integer() {
            return Some(Self::Descriptor(ArgumentKey::Program(
                producer.storage_key().clone(),
            )));
        }
        if KernelFloatType::from_program_type(ty).is_some()
            && let ProgramStorageKey::Scalar(_, key) = producer.storage_key()
        {
            return Some(Self::Float(ty, key.clone()));
        }
        let format = MachineIntegerType::from_program_type(ty)?;
        SharedMachineIntegerTerm::observe_shared(format, producer.producer_root()?)
            .map(Self::Machine)
    }

    fn from_descriptor(argument: &PureFunctionArgument) -> Self {
        if let PureFunctionArgument::Value(ProgramValue::Bool(OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value,
        })) = argument
            && let Some(identity) = value.operand_view().call_identity()
        {
            return Self::BooleanCall(identity);
        }
        if let PureFunctionArgument::ArrayRef {
            point,
            pointer,
            element_type,
        } = argument
        {
            return Self::Array(
                crate::kernel::execution_value::storage_keys::ArrayArgumentKey::native(
                    point.as_ref(),
                    pointer,
                    *element_type,
                ),
            );
        }
        if let PureFunctionArgument::Value(
            value @ (ProgramValue::Float32(word) | ProgramValue::Float64(word)),
        ) = argument
        {
            return Self::Float(
                value.program_type(),
                crate::kernel::execution_value::storage_keys::ScalarStorageKey::native(word),
            );
        }
        if let PureFunctionArgument::Algebraic(value) = argument
            && let AlgebraicTermNode::Variable(variable) = &value.node
        {
            return Self::AlgebraicVariable(value.algebraic_type.clone(), *variable);
        }
        match argument.machine_identity() {
            Some(value) => Self::Machine(value),
            None => Self::Descriptor(ArgumentKey::native(argument)),
        }
    }
}

fn application_argument_keys(
    arguments: &[PureFunctionArgument],
) -> Vec<PureApplicationArgumentKey> {
    arguments
        .iter()
        .map(PureApplicationArgumentKey::from_descriptor)
        .collect()
}

fn application_fingerprint(name: &str, keys: &[PureApplicationArgumentKey]) -> u64 {
    crate::instrumentation::record_deterministic_work(keys.len().saturating_add(1));
    let mut hasher = crate::id_hash::FingerprintHasher::default();
    name.hash(&mut hasher);
    keys.hash(&mut hasher);
    hasher.finish()
}

struct PureApplicationInterner {
    buckets: HashMap<
        u64,
        Vec<(
            String,
            Vec<PureApplicationArgumentKey>,
            Weak<PureApplicationIdentity>,
        )>,
    >,
    cleanup: VecDeque<(u64, usize)>,
    next_id: u64,
}

impl PureApplicationInterner {
    #[cfg(test)]
    fn intern(
        &mut self,
        name: String,
        arguments: Vec<PureFunctionArgument>,
    ) -> SharedPureApplication {
        let keys = application_argument_keys(&arguments);
        let fingerprint = application_fingerprint(&name, &keys);
        let identity = self.intern_identity(&name, keys, fingerprint);
        SharedPureApplication::with_identity(identity, name, arguments)
    }

    fn intern_identity(
        &mut self,
        name: &str,
        argument_keys: Vec<PureApplicationArgumentKey>,
        key: u64,
    ) -> Arc<PureApplicationIdentity> {
        let cleanup_limit = self.cleanup.len().min(8);
        for _ in 0..cleanup_limit {
            let Some((fingerprint, pointer)) = self.cleanup.pop_front() else {
                break;
            };
            let mut requeue = false;
            if let Some(bucket) = self.buckets.get_mut(&fingerprint) {
                let live = bucket.iter().any(|(_, _, node)| {
                    node.as_ptr() as usize == pointer && node.strong_count() != 0
                });
                if live {
                    requeue = true;
                }
                bucket.retain(|(_, _, node)| {
                    node.as_ptr() as usize != pointer || node.strong_count() != 0
                });
                if bucket.is_empty() {
                    self.buckets.remove(&fingerprint);
                }
            }
            if requeue {
                self.cleanup.push_back((fingerprint, pointer));
            }
        }
        self.buckets
            .get(&key)
            .and_then(|bucket| {
                bucket
                    .iter()
                    .find_map(|(old_name, old_arguments, identity)| {
                        (old_name == name && old_arguments == &argument_keys)
                            .then(|| identity.upgrade())
                            .flatten()
                    })
            })
            .unwrap_or_else(|| {
                let id = self.next_id;
                self.next_id = self
                    .next_id
                    .checked_add(1)
                    .expect("Pure application interner ID exhausted");
                let identity = Arc::new(PureApplicationIdentity {
                    id,
                    fingerprint: key,
                });
                self.buckets.entry(key).or_default().push((
                    name.to_owned(),
                    argument_keys,
                    Arc::downgrade(&identity),
                ));
                self.cleanup
                    .push_back((key, Arc::as_ptr(&identity) as usize));
                identity
            })
    }
}

impl SharedPureApplication {
    fn with_identity(
        identity: Arc<PureApplicationIdentity>,
        name: String,
        arguments: Vec<PureFunctionArgument>,
    ) -> Self {
        // Semantic identity is interned separately from the exact payload.
        // A caller never receives a previous producer's native/shared reading,
        // and repeated readings do not accumulate a bucket of payload versions.
        // Descriptor-only calls can lend the original vector and its slots.
        // Calls with retained scalar producers assemble a slice on request.
        let arguments = if arguments
            .iter()
            .any(|argument| matches!(argument, PureFunctionArgument::Value(value) if ApplicationSlot::retains_scalar(value)))
        {
            ApplicationArguments::Slots {
                slots: arguments.into_iter().map(ApplicationSlot::new).collect(),
                written: OnceLock::new(),
                rebuilt: false,
            }
        } else {
            ApplicationArguments::Descriptors(arguments)
        };
        Self::with_arguments(identity, name, arguments)
    }

    fn with_arguments(
        identity: Arc<PureApplicationIdentity>,
        name: String,
        arguments: ApplicationArguments,
    ) -> Self {
        SharedPureApplication(Arc::new(SharedPureApplicationNode {
            identity,
            name,
            arguments,
            native_output: OnceLock::new(),
            common_arguments: Mutex::new(None),
        }))
    }

    /// Rebuild the ordered payload with the existing written-slot keys. A
    /// retained boxed replacement remains a boxed argument on explicit output.
    pub(in crate::kernel) fn rebuild_slots(
        &self,
        rewrites: Vec<ApplicationSlotRewrite>,
    ) -> Option<Self> {
        use ApplicationSlotRewrite as Rewrite;

        if rewrites.len() != self.arity() {
            return None;
        }
        if rewrites
            .iter()
            .all(|action| matches!(action, Rewrite::Keep))
        {
            return Some(self.clone());
        }
        let mut slots = Vec::with_capacity(self.arity());
        let mut keys = Vec::with_capacity(self.arity());
        for (index, action) in rewrites.into_iter().enumerate() {
            let slot = match action {
                Rewrite::Keep => {
                    if let Some(producer) = self.written_scalar_argument(index) {
                        ApplicationSlot::Scalar {
                            producer: producer.clone(),
                            output: OnceLock::new(),
                        }
                    } else {
                        ApplicationSlot::Input(self.descriptor_argument(index)?.clone())
                    }
                }
                Rewrite::BoxedMachine(root) => {
                    let original = self.written_machine_argument(index)?;
                    if root.ty() != &KernelType::Program(original.program_type())
                        || !root.is_shared_machine_operand()
                    {
                        return None;
                    }
                    ApplicationSlot::Scalar {
                        producer: crate::kernel::ExecutionValue::from(root).into(),
                        output: OnceLock::new(),
                    }
                }
                Rewrite::Descriptor(replacement) => {
                    match (self.descriptor_argument(index)?, &replacement) {
                        (PureFunctionArgument::Integer(_), PureFunctionArgument::Integer(_)) => {}
                        (
                            PureFunctionArgument::SharedMachine(before),
                            PureFunctionArgument::SharedMachine(after),
                        ) if before.ty() == after.ty() => {}
                        _ => return None,
                    }
                    ApplicationSlot::Input(replacement)
                }
            };
            // A rebuild must not materialize a kept or new boxed argument just
            // to compute its key. Unsupported scalar shapes use the old path.
            let key = match &slot {
                ApplicationSlot::Scalar { producer, .. } => {
                    PureApplicationArgumentKey::from_scalar_producer(producer)?
                }
                ApplicationSlot::Input(argument) => {
                    PureApplicationArgumentKey::from_descriptor(argument)
                }
            };
            keys.push(key);
            slots.push(slot);
        }
        Some(Self::with_arguments(
            Self::intern_identity(self.name(), keys),
            self.name().to_owned(),
            ApplicationArguments::Slots {
                slots,
                written: OnceLock::new(),
                rebuilt: true,
            },
        ))
    }

    /// Borrow an argument whose own envelope is already a descriptor.
    pub(in crate::kernel) fn descriptor_argument(
        &self,
        index: usize,
    ) -> Option<&PureFunctionArgument> {
        match &self.0.arguments {
            ApplicationArguments::Descriptors(arguments) => arguments.get(index),
            ApplicationArguments::Slots { slots, .. } => match slots.get(index)? {
                ApplicationSlot::Input(argument) => Some(argument),
                ApplicationSlot::Scalar { .. } => None,
            },
        }
    }

    /// Prepared children belong to this exact producer payload. Opaque fallback
    /// identities are created by callers and must not be cached here: they name
    /// this application and would create a reference cycle.
    pub(crate) fn common_argument(&self, index: usize) -> Option<KernelTerm> {
        if let ApplicationArguments::Slots { rebuilt: true, .. } = &self.0.arguments
            && let Some(root) = self
                .written_machine_argument(index)
                .and_then(|producer| producer.producer_root())
            && root.is_shared_machine_operand()
        {
            return Some(root);
        }
        let generation = crate::kernel::verification_session_generation();
        let thread = std::thread::current().id();
        let mut cached = self
            .0
            .common_arguments
            .lock()
            .expect("prepared call arguments");
        if cached
            .as_ref()
            .is_none_or(|old| old.thread != thread || old.generation != generation)
        {
            *cached = Some(PreparedApplicationArguments {
                thread,
                generation,
                values: HashMap::new(),
            });
        }
        cached
            .as_mut()
            .unwrap()
            .values
            .entry(index)
            .or_insert_with(|| {
                if let Some(producer) = self.written_machine_argument(index)
                    && producer.program_type() == ProgramType::UInt64
                {
                    return producer.retained_uint64_operand();
                }
                KernelTermImport::default()
                    .structural_argument(self.argument(index))
                    .filter(|root| !root.requires_native_argument_input())
            })
            .clone()
    }
    pub(crate) fn intern(name: String, arguments: Vec<PureFunctionArgument>) -> Self {
        let identity = Self::identity_for(&name, &arguments);
        Self::with_identity(identity, name, arguments)
    }

    pub(crate) fn identity_for(
        name: &str,
        arguments: &[PureFunctionArgument],
    ) -> Arc<PureApplicationIdentity> {
        Self::intern_identity(name, application_argument_keys(arguments))
    }

    pub(in crate::kernel) fn identity_for_written_slots(
        name: &str,
        slots: &[ApplicationSlot],
    ) -> Arc<PureApplicationIdentity> {
        Self::intern_identity(
            name,
            slots
                .iter()
                .map(PureApplicationArgumentKey::from_written_slot)
                .collect(),
        )
    }

    pub(crate) fn identity_for_boolean_call(
        name: &str,
        arguments: &[KernelTerm],
        mut nested_call: impl FnMut(&KernelTerm) -> Option<Arc<PureApplicationIdentity>>,
    ) -> Arc<PureApplicationIdentity> {
        let keys = arguments
            .iter()
            .map(|arg| {
                if let Some(identity) = nested_call(arg) {
                    return PureApplicationArgumentKey::BooleanCall(identity);
                }
                let descriptor = arg
                    .boolean_call_argument_descriptor()
                    .expect("Boolean call argument");
                PureApplicationArgumentKey::from_descriptor(&descriptor)
            })
            .collect();
        Self::intern_identity(name, keys)
    }

    pub(super) fn identity_for_machine_roots(
        name: &str,
        arguments: &[KernelTerm],
    ) -> Option<Arc<PureApplicationIdentity>> {
        let keys = arguments
            .iter()
            .map(|argument| {
                if let Some(key) = argument
                    .written_scalar_slot()
                    .and_then(PureApplicationArgumentKey::from_scalar_producer)
                {
                    return Some(key);
                }
                if let Some(descriptor) = argument.written_argument() {
                    return Some(PureApplicationArgumentKey::from_descriptor(descriptor));
                }
                if argument.ty() == &KernelType::Bool
                    && let Some(identity) = BooleanOperandView::Shared(argument).call_identity()
                {
                    return Some(PureApplicationArgumentKey::BooleanCall(identity));
                }
                if let Some(float) = FloatOperandView::from_shared(argument) {
                    return Some(PureApplicationArgumentKey::Float(
                        float.format().program_type(),
                        argument.scalar_storage_key(),
                    ));
                }
                if argument.ty() == &KernelType::Integer {
                    let key = ArgumentKey::Integer(SharedIntegerTerm::from_root(argument.clone()));
                    return Some(PureApplicationArgumentKey::Descriptor(key));
                }
                if let KernelType::Algebraic(ty) = argument.ty() {
                    return Some(match argument.node() {
                        KernelTermNode::Variable(variable) => {
                            PureApplicationArgumentKey::AlgebraicVariable(ty.clone(), *variable)
                        }
                        _ => PureApplicationArgumentKey::Descriptor(ArgumentKey::shared(argument)),
                    });
                }
                if matches!(argument.node(), KernelTermNode::ArrayReference { .. }) {
                    let ArgumentKey::Array(key) = ArgumentKey::shared(argument) else {
                        unreachable!("retained array argument key");
                    };
                    return Some(PureApplicationArgumentKey::Array(key));
                }
                if argument.pointer_payload().is_some()
                    || matches!(argument.node(), KernelTermNode::ProgramParameter { .. })
                {
                    return Some(PureApplicationArgumentKey::Descriptor(ArgumentKey::shared(
                        argument,
                    )));
                }
                if !argument.is_shared_machine_operand() {
                    return None;
                }
                let KernelType::Program(ty) = argument.ty() else {
                    return None;
                };
                let format = MachineIntegerType::from_program_type(*ty)?;
                let identity = SharedMachineIntegerTerm::observe_shared(format, argument.clone())?;
                Some(PureApplicationArgumentKey::Machine(identity))
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self::intern_identity(name, keys))
    }

    fn intern_identity(
        name: &str,
        argument_keys: Vec<PureApplicationArgumentKey>,
    ) -> Arc<PureApplicationIdentity> {
        static INTERNER: OnceLock<Mutex<PureApplicationInterner>> = OnceLock::new();
        // Hashing a native argument can prepare a retained Integer identity.
        let fingerprint = application_fingerprint(name, &argument_keys);
        INTERNER
            .get_or_init(|| {
                Mutex::new(PureApplicationInterner {
                    buckets: HashMap::new(),
                    cleanup: VecDeque::new(),
                    next_id: 0,
                })
            })
            .lock()
            .expect("Pure application interner lock poisoned")
            .intern_identity(name, argument_keys, fingerprint)
    }

    pub(crate) fn identity(&self) -> Arc<PureApplicationIdentity> {
        self.0.identity.clone()
    }

    pub(crate) fn id(&self) -> u64 {
        self.0.identity.id
    }

    /// The identity's stored content fingerprint.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0.identity.fingerprint
    }
    /// Exact producer payload identity, distinct from semantic application identity.
    /// A retained application keeps this allocation alive while its key is used.
    pub(crate) fn payload_id(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }
    pub(crate) fn name(&self) -> &str {
        &self.0.name
    }
    pub(crate) fn arity(&self) -> usize {
        match &self.0.arguments {
            ApplicationArguments::Slots { slots, .. } => slots.len(),
            ApplicationArguments::Descriptors(arguments) => arguments.len(),
        }
    }
    pub(crate) fn argument_slot(&self, index: usize) -> Option<ApplicationArgumentView<'_>> {
        Some(match &self.0.arguments {
            ApplicationArguments::Descriptors(arguments) => {
                ApplicationArgumentView::Descriptor(arguments.get(index)?)
            }
            ApplicationArguments::Slots { slots, .. } => match slots.get(index)? {
                ApplicationSlot::Scalar { producer, .. } => {
                    ApplicationArgumentView::Scalar(producer)
                }
                ApplicationSlot::Input(argument) => ApplicationArgumentView::Descriptor(argument),
            },
        })
    }
    pub(in crate::kernel) fn written_scalar_argument(
        &self,
        index: usize,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].scalar_producer()
    }

    pub(in crate::kernel) fn written_machine_argument(
        &self,
        index: usize,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].machine_producer()
    }

    pub(crate) fn retained_compound_machine_argument(&self, index: usize) -> Option<&KernelTerm> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].retained_compound_machine_argument()
    }

    pub(crate) fn retained_match_argument(&self, index: usize) -> Option<&KernelTerm> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].retained_match_argument()
    }

    pub(super) fn has_written_machine_arguments(&self) -> bool {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return false;
        };
        crate::instrumentation::record_deterministic_work(slots.len());
        (0..slots.len()).any(|index| self.written_machine_argument(index).is_some())
    }

    pub(crate) fn argument(&self, index: usize) -> &PureFunctionArgument {
        match &self.0.arguments {
            ApplicationArguments::Slots { slots, .. } => slots[index].written(),
            ApplicationArguments::Descriptors(arguments) => &arguments[index],
        }
    }
    pub(crate) fn arguments(&self) -> &[PureFunctionArgument] {
        match &self.0.arguments {
            ApplicationArguments::Descriptors(arguments) => arguments,
            ApplicationArguments::Slots { slots, written, .. } => written.get_or_init(|| {
                crate::instrumentation::record_deterministic_work(slots.len());
                slots.iter().map(|slot| slot.written().clone()).collect()
            }),
        }
    }
    #[cfg(test)]
    pub(crate) fn has_native_call_output(&self) -> bool {
        self.0.native_output.get().is_some()
    }

    #[cfg(test)]
    pub(in crate::kernel) fn has_written_scalar_argument_output(&self, index: usize) -> bool {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return false;
        };
        matches!(&slots[index], ApplicationSlot::Scalar { output, .. } if output.get().is_some())
    }

    /// Compatibility output for callers that still borrow a complete machine
    /// word. Reading the name, slots, or identity does not construct this output.
    pub(crate) fn native_call(&self) -> &OldMachineTerm {
        self.0.native_output.get_or_init(|| {
            crate::instrumentation::record_deterministic_work(self.arity() + 1);
            OldMachineTerm::ClickFunctionApplication {
                name: self.0.name.clone(),
                arguments: self.arguments().to_vec(),
            }
        })
    }
}

impl fmt::Debug for SharedPureApplication {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PureApplication")
            .field("name", &self.name())
            .field("arguments", &self.arguments())
            .finish()
    }
}
impl PartialEq for SharedPureApplication {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}
impl Eq for SharedPureApplication {}
impl PartialOrd for SharedPureApplication {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SharedPureApplication {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}
impl Hash for SharedPureApplication {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.identity.hash(state);
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum IntegerRangeFoldIndex {
    Int32 {
        start: SharedIntegerRangeEndpoint,
        end: SharedIntegerRangeEndpoint,
    },
    /// A range of unsigned 64-bit values, the type of a `size_t` or `usize`
    /// index. Its order is unsigned 64-bit order and its item is a `uint64`.
    UInt64 {
        start: SharedIntegerRangeEndpoint,
        end: SharedIntegerRangeEndpoint,
    },
    Integer {
        start: SharedIntegerTerm,
        end: SharedIntegerTerm,
    },
}

impl IntegerRangeFoldIndex {
    /// The machine type of the item a body binds, or `None` for a range of
    /// mathematical integers, whose item is an Integer variable.
    pub(crate) fn machine_item_type(&self) -> Option<MachineIntegerType> {
        match self {
            Self::Int32 { .. } => Some(MachineIntegerType::Int32),
            Self::UInt64 { .. } => Some(MachineIntegerType::UInt64),
            Self::Integer { .. } => None,
        }
    }
}

#[derive(Clone)]
pub struct SharedIntegerRangeEndpoint {
    node: SharedMachineIntegerTerm,
}

impl fmt::Debug for SharedIntegerRangeEndpoint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("SharedIntegerRangeEndpoint")
            .field(&self.id())
            .field(self.value())
            .finish()
    }
}

impl PartialEq for SharedIntegerRangeEndpoint {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for SharedIntegerRangeEndpoint {}

impl PartialOrd for SharedIntegerRangeEndpoint {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SharedIntegerRangeEndpoint {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl Hash for SharedIntegerRangeEndpoint {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.node.hash(state);
    }
}

impl SharedIntegerRangeEndpoint {
    pub(crate) fn from_shared(root: KernelTerm) -> Option<Self> {
        if let Some(node) = root.retained_range_endpoint() {
            return Some(Self { node });
        }
        SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::Int32,
            root.with_machine_observation_type(MachineIntegerType::Int32),
        )
        .map(|node| Self { node })
    }

    pub(crate) fn machine_operand(&self) -> &SharedMachineIntegerTerm {
        &self.node
    }

    pub(crate) fn with_shared_operand(&self, root: KernelTerm) -> Option<Self> {
        SharedMachineIntegerTerm::from_shared(self.node.ty(), root).map(|node| Self { node })
    }

    pub fn intern(value: OldMachineTerm) -> Self {
        Self {
            node: SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, value),
        }
    }
    pub fn id(&self) -> u64 {
        self.node.id()
    }
    pub(crate) fn fingerprint(&self) -> u64 {
        self.node.fingerprint()
    }
    pub fn value(&self) -> &OldMachineTerm {
        self.node.value()
    }
}

impl Clone for IntegerTerm {
    fn clone(&self) -> Self {
        match self {
            Self::Constant(value) => Self::Constant(value.clone()),
            Self::Variable(variable) => Self::Variable(*variable),
            Self::Machine(value) => Self::Machine(value.clone()),
            Self::Negate(value) => Self::Negate(value.clone()),
            Self::Add(left, right) => Self::Add(left.clone(), right.clone()),
            Self::Subtract(left, right) => Self::Subtract(left.clone(), right.clone()),
            Self::Multiply(left, right) => Self::Multiply(left.clone(), right.clone()),
            Self::TruncatingQuotient(left, right) => {
                Self::TruncatingQuotient(left.clone(), right.clone())
            }
            Self::TruncatingRemainder(left, right) => {
                Self::TruncatingRemainder(left.clone(), right.clone())
            }
            Self::PureFunctionApplication(application) => {
                Self::PureFunctionApplication(application.clone())
            }
            Self::AlgebraicMatch { scrutinee, arms } => Self::AlgebraicMatch {
                scrutinee: scrutinee.clone(),
                arms: arms.clone(),
            },
            Self::If {
                condition,
                then_term,
                else_term,
            } => Self::If {
                condition: condition.clone(),
                then_term: then_term.clone(),
                else_term: else_term.clone(),
            },
            Self::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => Self::RangeFold {
                index: index.clone(),
                initial: initial.clone(),
                accumulator: *accumulator,
                item: *item,
                body: body.clone(),
            },
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum MachineIntegerType {
    Int8,
    Int16,
    Int32,
    UInt8,
    UInt16,
    UInt32,
    Int64,
    UInt64,
    Int128,
    UInt128,
}

impl MachineIntegerType {
    /// Make a symbolic value for a fresh declaration or proof binder.
    pub fn symbolic_value(self, variable: Variable) -> ProgramValue {
        let word = || OldMachineTerm::var(variable);
        match self {
            Self::Int8 => ProgramValue::Int8(word()),
            Self::Int16 => ProgramValue::Int16(word()),
            Self::Int32 => ProgramValue::Int32(word()),
            Self::UInt8 => ProgramValue::UInt8(word()),
            Self::UInt16 => ProgramValue::UInt16(word()),
            Self::UInt32 => ProgramValue::UInt32(word()),
            Self::Int64 => ProgramValue::Int64(word()),
            Self::UInt64 => ProgramValue::UInt64(
                RetainedUInt64::from_declared_variable(variable)
                    .expect("a symbolic declaration has no load identity"),
            ),
            Self::Int128 => ProgramValue::Int128(word()),
            Self::UInt128 => ProgramValue::UInt128(word()),
        }
    }

    pub fn from_program_type(program_type: ProgramType) -> Option<Self> {
        Some(match program_type {
            ProgramType::Int8 => Self::Int8,
            ProgramType::Int16 => Self::Int16,
            ProgramType::Int32 => Self::Int32,
            ProgramType::UInt8 => Self::UInt8,
            ProgramType::UInt16 => Self::UInt16,
            ProgramType::UInt32 => Self::UInt32,
            ProgramType::Int64 => Self::Int64,
            ProgramType::UInt64 => Self::UInt64,
            ProgramType::Int128 => Self::Int128,
            ProgramType::UInt128 => Self::UInt128,
            _ => return None,
        })
    }

    pub fn program_type(self) -> ProgramType {
        match self {
            Self::Int8 => ProgramType::Int8,
            Self::Int16 => ProgramType::Int16,
            Self::Int32 => ProgramType::Int32,
            Self::UInt8 => ProgramType::UInt8,
            Self::UInt16 => ProgramType::UInt16,
            Self::UInt32 => ProgramType::UInt32,
            Self::Int64 => ProgramType::Int64,
            Self::UInt64 => ProgramType::UInt64,
            Self::Int128 => ProgramType::Int128,
            Self::UInt128 => ProgramType::UInt128,
        }
    }
}

/// A signed machine width for definedness of addition and subtraction
/// from the operands' constant bounds.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum SignedDefinedWidth {
    Int32,
    Int64,
}

impl SignedDefinedWidth {
    /// The type name, as the certificate node and diagnostics spell it.
    pub fn name(self) -> &'static str {
        match self {
            Self::Int32 => "int32",
            Self::Int64 => "int64",
        }
    }

    /// The inclusive value range of the width.
    pub fn range(self) -> (i64, i64) {
        match self {
            Self::Int32 => (i64::from(i32::MIN), i64::from(i32::MAX)),
            Self::Int64 => (i64::MIN, i64::MAX),
        }
    }
}

/// Retained machine operand. Deliberately has no native Deref/AsRef: checked
/// consumers inspect `operand_view`; native output conversion is explicit.
pub struct SharedMachineIntegerTerm(Arc<SharedMachineIntegerNode>);

struct SharedMachineIntegerNode {
    id: u64,
    /// The interner's content hash of the observation key
    /// ([`MachineIntegerKey::fingerprint`]): fixed-key, over children's
    /// stored fingerprints, never an allocation id or arena token. `Hash`
    /// writes it, so hashes over observations are history-free.
    fingerprint: u64,
    ty: MachineIntegerType,
    operand: MachineIntegerOperand,
    /// The observation's value reading ([`SharedMachineIntegerTerm::value_reading`]),
    /// computed once on first use.
    reading: OnceLock<Option<IntegerTerm>>,
}

enum MachineIntegerOperand {
    Shared {
        term: KernelTerm,
        native_source: OnceLock<MachineIntegerNativeSource>,
        structural: OnceLock<MachineWordSpelling>,
    },
    // The observation key can coincide while the typed producers spell different arguments.
    ExactShared {
        producer: SharedMachineIntegerTerm,
        _identity: SharedMachineIntegerTerm,
    },
    Application {
        producer: SharedPureApplication,
        _identity: Option<SharedMachineIntegerTerm>,
    },
    Selected {
        identity: Option<SharedMachineIntegerTerm>,
        producer: WrittenObservation,
        root: OnceLock<KernelTerm>,
        word: OnceLock<OldMachineTerm>,
    },
    Written(Box<WrittenWordSlot>),
    // Keep this producer's written payload beside its numeric identity.
    ExactWritten {
        value: Box<WrittenWordSlot>,
        _identity: SharedMachineIntegerTerm,
    },
}

enum WrittenObservation {
    Read(WrittenMachineRead),
    Root(KernelTerm),
    Address(SharedAddress, AddressObjectClass),
}

impl WrittenObservation {
    fn root(&self, ty: MachineIntegerType) -> KernelTerm {
        match self {
            Self::Read(read) => read.producer(ty).unwrap_or_else(|| {
                KernelTerm::owned_written_machine_operand(ty, read.clone().into_word())
            }),
            Self::Root(root) => root.clone(),
            Self::Address(address, class) => {
                KernelTerm::shared_pointer_address_observation(ty, address.clone(), class.clone())
            }
        }
    }

    fn word(&self) -> OldMachineTerm {
        match self {
            Self::Read(read) => read.clone().into_word(),
            Self::Root(root) => KernelTermExport::machine(root).expect("selected observation root"),
            Self::Address(address, class) => OldMachineTerm::IntegerAddress(
                Box::new(address.export().expect("selected written address")),
                class.clone(),
            ),
        }
    }
}

/// The observation may use the exact spelling supplied by its caller. When
/// there is no such spelling, both native readers borrow the structural value.
enum MachineIntegerNativeSource {
    Written(MachineWordSpelling),
    Structural,
}

enum MachineWordSpelling {
    Supplied(Box<WrittenWordSlot>),
    Output(OldMachineTerm),
}

impl MachineWordSpelling {
    fn supplied(word: OldMachineTerm) -> Self {
        Self::Supplied(Box::new(word.into()))
    }

    fn written(&self) -> &OldMachineTerm {
        match self {
            Self::Supplied(slot) => slot.written(),
            Self::Output(word) => word,
        }
    }
}

fn retain_supplied_machine_word(
    source: &OnceLock<MachineIntegerNativeSource>,
    word: OldMachineTerm,
) {
    if source.get().is_none() {
        let _ = source.set(MachineIntegerNativeSource::Written(
            MachineWordSpelling::supplied(word),
        ));
    }
}

impl Clone for SharedMachineIntegerTerm {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl PartialOrd for SharedMachineIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SharedMachineIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}
impl fmt::Debug for SharedMachineIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SharedMachineIntegerTerm")
            .field("id", &self.id())
            .field("fingerprint", &self.0.fingerprint)
            .field("type", &self.ty())
            .finish()
    }
}

// Retained observations have exact, format-tagged identities. Hashing or
// comparing a lookup key must not request the boxed operand.
impl PartialEq for SharedMachineIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}
impl Eq for SharedMachineIntegerTerm {}
impl std::hash::Hash for SharedMachineIntegerTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state);
    }
}

thread_local! {
    // Reuse explicit boxed imports within one verification, but never make a
    // later verification's work depend on an earlier session's warm interner.
    static MACHINE_OBSERVATION_IMPORTS: std::cell::RefCell<crate::id_hash::U64Map<SharedMachineIntegerTerm>> = Default::default();
}

pub(crate) fn clear_machine_observation_memo() {
    arithmetic_imports::clear();
    observation_identity::clear();
    MACHINE_OBSERVATION_IMPORTS.with(|seen| seen.borrow_mut().clear());
}

pub(in crate::kernel::primitives) mod observation_identity;

impl KernelTerm {
    pub(in crate::kernel) fn matches_native_arithmetic(&self, word: &OldMachineTerm) -> bool {
        arithmetic_imports::matches_native_root(word, self)
    }
}

impl SharedMachineIntegerTerm {
    pub(in crate::kernel) fn read_free_arithmetic_depth(word: &OldMachineTerm) -> Option<usize> {
        arithmetic_imports::read_free_depth(word)
    }

    /// Exact retained carrier allocation, distinct from numeric equality.
    pub(super) fn payload_id(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    /// An explicit native operand already imported in this verification.
    /// Read-only: a miss does not import syntax or retain an opaque payload.
    pub(crate) fn retained_import(ty: MachineIntegerType, value: &OldMachineTerm) -> Option<Self> {
        if let Some(found) = arithmetic_imports::Probe::new(value).and_then(|probe| probe.get(ty)) {
            return Some(found);
        }
        Self::retained_import_key(&MachineIntegerKey::indexed_native(ty, value)?)
    }

    fn retained_import_key(key: &MachineIntegerKey) -> Option<Self> {
        let fingerprint = key.fingerprint();
        let found = MACHINE_INTEGER_INTERNER
            .get()?
            .lock()
            .expect("machine Integer interner lock poisoned")
            .find(key, fingerprint)?;
        (found.shared_operand().is_some()
            && MACHINE_OBSERVATION_IMPORTS.with(|seen| seen.borrow().contains_key(&found.id())))
        .then_some(found)
    }

    /// An address index owns its exact structure. Import shared operands
    /// directly: a cached native input may still contain a reserved name,
    /// and native state equality is not a cross-arena structural key.
    pub(crate) fn index(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        let mut import = KernelTermImport::default();
        if let Some(term) = import.machine_arithmetic(ty, &value) {
            let shared = Self::from_shared(ty, term).expect("admitted index operand");
            if !import.machine_input_requires_export
                && let MachineIntegerOperand::Shared { structural, .. } = &shared.0.operand
                && structural.get().is_none()
            {
                // Retain the explicit input; reconstructing it would export
                // an operand that the producer already supplied.
                let _ = structural.set(MachineWordSpelling::supplied(value));
            }
            return shared;
        }
        let identity = Self::intern_native_identity(ty, &value);
        Self::with_exact_word(identity, value)
    }

    fn with_exact_word(identity: Self, value: OldMachineTerm) -> Self {
        Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty: identity.ty(),
            operand: MachineIntegerOperand::ExactWritten {
                value: Box::new(value.into()),
                _identity: identity,
            },
            reading: OnceLock::new(),
        }))
    }

    /// Retain an unchanged index after a native mapper. Numeric syntax without
    /// reads/conversions has exact native equality; opaque payloads do not.
    /// A direct read compares arena identity before any native address data.
    pub(crate) fn with_mapped_index(&self, mapped: OldMachineTerm) -> Self {
        if let Some(root) = self.shared_operand() {
            let producer = MachineOperandView::Shared(root);
            let unchanged = if producer.read_kind().is_some() {
                producer.same_written_cell(MachineOperandView::Old(&mapped))
            } else {
                !root.has_machine_reads()
                    && !root.has_machine_conversions()
                    && self.structural_value() == &mapped
            };
            if unchanged {
                return self.clone();
            }
        }
        Self::index(self.ty(), mapped)
    }

    pub fn intern(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        match value {
            OldMachineTerm::IntegerAddress(address, class) => {
                let address = address.shared();
                Self::with_written_observation(
                    Self::address_identity(ty, address, &class),
                    WrittenObservation::Address(address.clone(), class),
                )
            }
            read @ OldMachineTerm::MemoryLoad(..) => {
                let identity = Self::intern_numeric(ty, read.clone());
                let producer = WrittenMachineRead::from_word(read).expect("matched read");
                Self::with_written_observation(identity, WrittenObservation::Read(producer))
            }
            call @ OldMachineTerm::PureFunctionApplication { .. } => {
                let identity = Self::intern_numeric(ty, call.clone());
                Self::with_exact_word(identity, call)
            }
            word => Self::intern_numeric(ty, word),
        }
    }

    pub(super) fn from_selected_read_root(
        ty: MachineIntegerType,
        root: KernelTerm,
    ) -> Option<Self> {
        let identity = Self::observe_shared(ty, root.clone())?;
        Some(Self::with_written_observation(
            identity,
            WrittenObservation::Root(root),
        ))
    }

    pub(super) fn from_selected_address_root(
        ty: MachineIntegerType,
        root: &KernelTerm,
    ) -> Option<Self> {
        let KernelTermNode::IntegerAddress {
            address,
            object_class,
            ..
        } = root.node()
        else {
            return None;
        };
        let class = AddressObjectClass::new(object_class.clone());
        let identity = Self::address_identity(ty, address, &class);
        Some(Self::with_written_observation(
            identity,
            WrittenObservation::Root(root.clone()),
        ))
    }

    pub(super) fn registered_read_observation(
        ty: MachineIntegerType,
        read: &WrittenMachineRead,
    ) -> Self {
        let (load, kind) = read.identity();
        let key = MachineIntegerKey {
            ty,
            source: MachineIntegerSourceKey::Scalar {
                arena: super::memory_arena_token(),
                value: ScalarAtom::Read(load, kind),
            },
        };
        let identity = Self::intern_key(key, || MachineIntegerOperand::Selected {
            identity: None,
            producer: WrittenObservation::Read(read.clone()),
            root: OnceLock::new(),
            word: OnceLock::new(),
        });
        Self::with_written_observation(identity, WrittenObservation::Read(read.clone()))
    }

    fn address_identity(
        ty: MachineIntegerType,
        address: &SharedAddress,
        class: &AddressObjectClass,
    ) -> Self {
        Self::intern_key(MachineIntegerKey::address(ty, address), || {
            MachineIntegerOperand::Selected {
                identity: None,
                producer: WrittenObservation::Address(address.clone(), class.clone()),
                root: OnceLock::new(),
                word: OnceLock::new(),
            }
        })
    }

    fn with_written_observation(identity: Self, producer: WrittenObservation) -> Self {
        Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty: identity.ty(),
            operand: MachineIntegerOperand::Selected {
                identity: Some(identity),
                producer,
                root: OnceLock::new(),
                word: OnceLock::new(),
            },
            reading: OnceLock::new(),
        }))
    }

    /// Look up the numeric atom used by the native graph for a word-only call
    /// with an unsized nested call argument. That argument prevents the native
    /// importer from choosing the typed arithmetic-call representation.
    pub(in crate::kernel) fn existing_int32_nested_word_call(
        root: &KernelTerm,
    ) -> Option<Option<Self>> {
        let ty = MachineIntegerType::Int32;
        if root.ty() != &KernelType::Program(ty.program_type()) {
            return None;
        }
        let written = root.node().nested_int32_word_call_key()?;
        let mut hash = crate::id_hash::FingerprintHasher::default();
        written.hash(&mut hash);
        let key = MachineIntegerKey {
            ty,
            source: MachineIntegerSourceKey::Compound {
                arena: super::memory_arena_token(),
                fingerprint: hash.finish(),
                value: root.scalar_storage_key(),
            },
        };
        Some(Self::find_existing(&key))
    }

    pub(in crate::kernel) fn existing_int32_literal(root: &KernelTerm) -> Option<Option<Self>> {
        let ty = MachineIntegerType::Int32;
        if root.ty() != &KernelType::Program(ty.program_type())
            || !matches!(
                root.node(),
                KernelTermNode::MachineLiteral(KernelMachineLiteral::Word32(_))
            )
        {
            return None;
        }
        let key = MachineIntegerKey {
            ty,
            source: MachineIntegerSourceKey::Shared {
                id: root.id(),
                fingerprint: root.fingerprint(),
            },
        };
        Some(Self::find_existing(&key))
    }

    fn find_existing(key: &MachineIntegerKey) -> Option<Self> {
        MACHINE_INTEGER_INTERNER
            .get()?
            .lock()
            .expect("machine Integer interner lock poisoned")
            .find(key, key.fingerprint())
    }

    fn intern_numeric(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        if let OldMachineTerm::RetainedLiteral(leaf) = &value {
            let root = leaf.root().with_machine_observation_type(ty);
            let shared = Self::from_shared(ty, root).expect("machine literal");
            let MachineIntegerOperand::Shared { native_source, .. } = &shared.0.operand else {
                unreachable!("literal observation")
            };
            retain_supplied_machine_word(native_source, value);
            return shared;
        }
        // Legacy callers already supply a boxed tree. Reuse its existing
        // interned observation before importing, and retain that explicit tree
        // instead of exporting it again on the first checker read.
        if let OldMachineTerm::PureApplicationCount(application) = &value {
            let root = KernelTerm::count_for_observation(ty, application, false);
            return Self::observe_shared(ty, root).expect("count observation");
        }
        if let OldMachineTerm::ClickFunctionApplication { name, arguments } = value {
            let producer = SharedPureApplication::intern(name, arguments);
            let observation = Self::application_observation(ty, &producer);
            let identity = Self::from_shared(ty, observation).expect("opaque call observation");
            return Self(Arc::new(SharedMachineIntegerNode {
                id: identity.id(),
                fingerprint: identity.0.fingerprint,
                ty,
                operand: MachineIntegerOperand::Application {
                    producer,
                    _identity: Some(identity),
                },
                reading: OnceLock::new(),
            }));
        }
        let arithmetic = arithmetic_imports::Probe::new(&value);
        let key = arithmetic
            .is_none()
            .then(|| MachineIntegerKey::indexed_native(ty, &value))
            .flatten();
        let found = arithmetic
            .as_ref()
            .and_then(|probe| probe.get(ty))
            .or_else(|| {
                let key = key.as_ref()?;
                let fingerprint = key.fingerprint();
                MACHINE_INTEGER_INTERNER
                    .get_or_init(|| Mutex::new(MachineIntegerInterner::default()))
                    .lock()
                    .expect("machine Integer interner lock poisoned")
                    .find(key, fingerprint)
                    .filter(|found| {
                        found.shared_operand().is_none()
                            || MACHINE_OBSERVATION_IMPORTS
                                .with(|seen| seen.borrow().contains_key(&found.id()))
                    })
            });
        if let Some(found) = found {
            // A graph lookup may have memoized only the shared identity.
            // This constructor receives an explicit boxed input, so retain
            // that input rather than exporting the shared DAG on a later read.
            if let MachineIntegerOperand::Shared { native_source, .. } = &found.0.operand
                && native_source.get().is_none()
            {
                retain_supplied_machine_word(native_source, value);
            }
            return found;
        }
        if let Some(term) = KernelTermImport::default().machine_arithmetic(ty, &value) {
            let shared =
                Self::arithmetic_observation(ty, term).expect("arithmetic storage fragment");
            if !arithmetic
                .as_ref()
                .is_some_and(|probe| probe.remember(&shared))
            {
                shared.remember_explicit_import(
                    key.unwrap_or_else(|| MachineIntegerKey::native(ty, &value)),
                );
            }
            let MachineIntegerOperand::Shared { native_source, .. } = &shared.0.operand else {
                unreachable!()
            };
            retain_supplied_machine_word(native_source, value);
            return shared;
        }
        let view = MachineOperandView::Old(&value);
        if view.binary().is_some()
            || view.unary().is_some()
            || view.cast().is_some()
            || matches!(value, OldMachineTerm::If { .. })
        {
            let root = KernelTerm::retained_machine_operand(ty, view);
            let shared = Self::observe_shared(ty, root).expect("retained machine observation");
            if !arithmetic
                .as_ref()
                .is_some_and(|probe| probe.remember(&shared))
            {
                shared.remember_explicit_import(
                    key.unwrap_or_else(|| MachineIntegerKey::native(ty, &value)),
                );
            }
            if let MachineIntegerOperand::Shared { native_source, .. } = &shared.0.operand {
                retain_supplied_machine_word(native_source, value);
            }
            return shared;
        }
        Self::intern_written(
            key.unwrap_or_else(|| MachineIntegerKey::native(ty, &value)),
            || value,
        )
    }

    /// Import an explicitly supplied native arithmetic operand once per
    /// verification. Unlike `intern`, a non-arithmetic payload is refused
    /// without placing its memory states in the global interner.
    pub(crate) fn import_arithmetic(
        ty: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Option<Self> {
        if let OldMachineTerm::PureApplicationCount(application) = value {
            return Self::from_shared(
                ty,
                KernelTerm::application_count(application).with_machine_observation_type(ty),
            );
        }
        // Signed and unsigned observations retain the same word syntax.
        // Admission may already have imported the opposite reading; retag its
        // root instead of walking the explicitly supplied tree a second time.
        let alternate = match ty {
            MachineIntegerType::Int8 => MachineIntegerType::UInt8,
            MachineIntegerType::UInt8 => MachineIntegerType::Int8,
            MachineIntegerType::Int16 => MachineIntegerType::UInt16,
            MachineIntegerType::UInt16 => MachineIntegerType::Int16,
            MachineIntegerType::Int32 => MachineIntegerType::UInt32,
            MachineIntegerType::UInt32 => MachineIntegerType::Int32,
            MachineIntegerType::Int64 => MachineIntegerType::UInt64,
            MachineIntegerType::UInt64 => MachineIntegerType::Int64,
            MachineIntegerType::Int128 => MachineIntegerType::UInt128,
            MachineIntegerType::UInt128 => MachineIntegerType::Int128,
        };
        if let Some(probe) = arithmetic_imports::Probe::new(value) {
            if let Some(found) = probe.get(ty) {
                return Some(found);
            }
            let root = probe
                .get(alternate)
                .and_then(|retained| {
                    retained
                        .shared_operand()
                        .map(|root| root.with_machine_observation_type(ty))
                })
                .or_else(|| KernelTermImport::default().machine_arithmetic(ty, value));
            if let Some(root) = root
                && let Some(shared) = Self::arithmetic_observation(ty, root)
                && probe.remember(&shared)
            {
                return Some(shared);
            }
        }
        let key = MachineIntegerKey::indexed_native(ty, value);
        if let Some(found) = key.as_ref().and_then(Self::retained_import_key) {
            return Some(found);
        }
        let alternate_key = key
            .as_ref()
            .map(|key| MachineIntegerKey {
                ty: alternate,
                source: key.source.clone(),
            })
            .or_else(|| MachineIntegerKey::indexed_native(alternate, value));
        let root = alternate_key
            .and_then(|key| Self::retained_import_key(&key))
            .and_then(|retained| {
                retained
                    .shared_operand()
                    .map(|root| root.with_machine_observation_type(ty))
            })
            .or_else(|| KernelTermImport::default().machine_arithmetic(ty, value))?;
        // Scoped machine forms can retain opaque calls in their bodies.
        // Use the same numeric observation as `intern`, while preserving
        // the exact imported root at its producer boundary.
        let shared = Self::arithmetic_observation(ty, root)?;
        shared
            .remember_explicit_import(key.unwrap_or_else(|| MachineIntegerKey::native(ty, value)));
        Some(shared)
    }

    /// Retain an exact arithmetic import whose leaves are literals, thread
    /// handles, or ordinary variables. Load names require a separate numeric reading.
    pub(super) fn remember_arithmetic_root(
        ty: MachineIntegerType,
        value: &OldMachineTerm,
        root: KernelTerm,
    ) {
        let shared = Self::from_shared(ty, root).expect("typed arithmetic root");
        if !arithmetic_imports::Probe::new(value).is_some_and(|probe| probe.remember(&shared)) {
            let key = MachineIntegerKey::indexed_native(ty, value)
                .unwrap_or_else(|| MachineIntegerKey::native(ty, value));
            shared.remember_explicit_import(key);
        }
    }

    fn remember_explicit_import(&self, key: MachineIntegerKey) {
        let fingerprint = key.fingerprint();
        MACHINE_INTEGER_INTERNER
            .get()
            .expect("shared machine interner")
            .lock()
            .expect("machine Integer interner lock poisoned")
            .remember(key, fingerprint, self);
        MACHINE_OBSERVATION_IMPORTS.with(|seen| seen.borrow_mut().insert(self.id(), self.clone()));
    }

    /// Observe retained arithmetic without exporting prefixes. Opaque producer
    /// identities are mapped once to their existing numeric observation keys.
    pub(crate) fn observe_shared(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        let normalized = observation_identity::normalize(&term);
        let identity = Self::from_shared(ty, normalized.clone())?;
        if term != normalized && matches!(term.node(), KernelTermNode::ApplicationCount(_)) {
            return Some(Self(Arc::new(SharedMachineIntegerNode {
                id: identity.id(),
                fingerprint: identity.0.fingerprint,
                ty,
                operand: MachineIntegerOperand::ExactShared {
                    producer: Self::from_shared(ty, term)?,
                    _identity: identity,
                },
                reading: OnceLock::new(),
            })));
        }
        Some(identity)
    }

    /// A call root, observed as an arithmetic operand, keeps its exact root
    /// under the call's normalized observation identity. The same call
    /// observed on its own (`to_integer(f(x))`) has that identity, so an
    /// operation over the call and the call alone share one Integer term.
    pub(crate) fn observe_call_root(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        let producer = Self::from_shared(ty, term.clone())?;
        let identity = Self::observe_shared(ty, term)?;
        if identity.id() == producer.id() {
            return Some(producer);
        }
        Some(Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty,
            operand: MachineIntegerOperand::ExactShared {
                producer,
                _identity: identity,
            },
            reading: OnceLock::new(),
        })))
    }

    /// A numeric word observes a read's cell and version, including when the
    /// read occurs inside arithmetic or a conditional. The exact read root
    /// is still available to producers such as a written address index.
    pub(crate) fn arithmetic_observation(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        if term.has_machine_reads()
            || (term.has_opaque_observation_boundary() && term.has_machine_control_terms())
        {
            Self::observe_shared(ty, term)
        } else {
            Self::from_shared(ty, term)
        }
    }

    /// Retain exact operand identity, including producer and read metadata.
    pub(crate) fn from_shared(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        if term.ty() != &KernelType::Program(ty.program_type()) || !term.is_shared_machine_operand()
        {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        Some(Self::intern_key(
            MachineIntegerKey {
                ty,
                source: MachineIntegerSourceKey::Shared {
                    id: term.id(),
                    fingerprint: term.fingerprint(),
                },
            },
            || MachineIntegerOperand::Shared {
                term,
                native_source: OnceLock::new(),
                structural: OnceLock::new(),
            },
        ))
    }

    fn intern_native_identity(ty: MachineIntegerType, value: &OldMachineTerm) -> Self {
        if let OldMachineTerm::IntegerAddress(address, class) = value {
            return Self::address_identity(ty, address.shared(), class);
        }
        let key = MachineIntegerKey::indexed_native(ty, value)
            .unwrap_or_else(|| MachineIntegerKey::native(ty, value));
        Self::intern_written(key, || value.clone())
    }

    fn intern_written(key: MachineIntegerKey, word: impl FnOnce() -> OldMachineTerm) -> Self {
        let fingerprint = key.fingerprint();
        let interner =
            MACHINE_INTEGER_INTERNER.get_or_init(|| Mutex::new(MachineIntegerInterner::default()));
        let existing = interner
            .lock()
            .expect("machine Integer interner lock poisoned")
            .find(&key, fingerprint);
        if let Some(existing) = existing {
            return existing;
        }
        let operand = Box::new(word().into());
        interner
            .lock()
            .expect("machine Integer interner lock poisoned")
            .intern(key, fingerprint, || MachineIntegerOperand::Written(operand))
    }

    fn intern_key(key: MachineIntegerKey, operand: impl FnOnce() -> MachineIntegerOperand) -> Self {
        let fingerprint = key.fingerprint();
        MACHINE_INTEGER_INTERNER
            .get_or_init(|| Mutex::new(MachineIntegerInterner::default()))
            .lock()
            .expect("machine Integer interner lock poisoned")
            .intern(key, fingerprint, operand)
    }

    pub(crate) fn captured_machine_application(&self) -> Option<&SharedPureApplication> {
        match &self.0.operand {
            MachineIntegerOperand::Application { producer, .. } => Some(producer),
            _ => None,
        }
    }

    fn application_observation(
        ty: MachineIntegerType,
        producer: &SharedPureApplication,
    ) -> KernelTerm {
        let key = MachineIntegerKey::application(ty, producer.identity());
        let payload = Self::intern_key(key, || MachineIntegerOperand::Application {
            producer: producer.clone(),
            _identity: None,
        });
        KernelTerm::machine_observation_leaf(ty, payload)
    }

    pub(super) fn written_call_slot(&self) -> Option<&WrittenWordSlot> {
        match &self.0.operand {
            MachineIntegerOperand::Written(value)
            | MachineIntegerOperand::ExactWritten { value, .. }
                if matches!(value.as_ref(), WrittenWordSlot::Call(_)) =>
            {
                Some(value)
            }
            _ => None,
        }
    }

    pub(crate) fn written_call_parts(&self) -> Option<(&str, &[WrittenWordSlot])> {
        let WrittenWordSlot::Call(call) = self.written_call_slot()? else {
            return None;
        };
        Some(call.parts())
    }

    pub(crate) fn match_scrutinee(&self) -> Option<&AlgebraicTerm> {
        match &self.0.operand {
            MachineIntegerOperand::Written(slot)
            | MachineIntegerOperand::ExactWritten { value: slot, .. } => {
                Some(slot.match_scrutinee()?.old_form())
            }
            MachineIntegerOperand::Shared { term, .. } => {
                MachineOperandView::Shared(term).match_scrutinee()
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.match_scrutinee(),
            MachineIntegerOperand::Selected {
                identity: Some(identity),
                ..
            } => identity.match_scrutinee(),
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Root(root),
                ..
            } => MachineOperandView::Shared(root).match_scrutinee(),
            _ => None,
        }
    }

    /// A stored Integer or a raising consumer needs the producer's declared
    /// address and written point. Numeric queries can keep the existing root.
    pub(crate) fn written_root(&self) -> Option<&KernelTerm> {
        if let MachineIntegerOperand::Selected { producer, root, .. } = &self.0.operand {
            return Some(root.get_or_init(|| producer.root(self.ty())));
        }
        self.shared_operand()
    }

    pub(crate) fn shared_operand(&self) -> Option<&KernelTerm> {
        match &self.0.operand {
            MachineIntegerOperand::Selected { identity, .. } => {
                identity.as_ref().and_then(Self::shared_operand)
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.shared_operand(),
            MachineIntegerOperand::Shared { term, .. } => Some(term),
            MachineIntegerOperand::Application { .. }
            | MachineIntegerOperand::Written(_)
            | MachineIntegerOperand::ExactWritten { .. } => None,
        }
    }
    /// Recover a supplied written operand or a compatibility output that
    /// already exists. A shared root alone does not require an export here.
    pub(crate) fn retained_written_operand(&self) -> Option<&OldMachineTerm> {
        match &self.0.operand {
            MachineIntegerOperand::Selected { word, .. } => word.get(),
            MachineIntegerOperand::ExactShared { producer, .. } => {
                producer.retained_written_operand()
            }
            MachineIntegerOperand::Shared {
                native_source,
                structural,
                ..
            } => match native_source.get() {
                Some(MachineIntegerNativeSource::Written(value)) => Some(value.written()),
                Some(MachineIntegerNativeSource::Structural) | None => {
                    structural.get().map(MachineWordSpelling::written)
                }
            },
            MachineIntegerOperand::Application { producer, .. } => Some(producer.native_call()),
            MachineIntegerOperand::Written(value)
            | MachineIntegerOperand::ExactWritten { value, .. } => Some(value.written()),
        }
    }

    #[cfg(test)]
    pub(crate) fn has_boxed_operand(&self) -> bool {
        self.retained_written_operand().is_some()
    }

    pub fn id(&self) -> u64 {
        self.0.id
    }
    /// The observation's stored content fingerprint.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0.fingerprint
    }
    pub fn ty(&self) -> MachineIntegerType {
        self.0.ty
    }
    /// An exact read can supply its atom directly before this observation
    /// has a separate written spelling. Prefer an established spelling.
    pub(in crate::kernel) fn unexported_read_leaf(&self) -> Option<&OldMachineTerm> {
        match &self.0.operand {
            MachineIntegerOperand::Shared {
                term,
                native_source,
                structural,
            } if native_source.get().is_none() && structural.get().is_none() => {
                term.machine_read_leaf()
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.unexported_read_leaf(),
            _ => None,
        }
    }

    /// Explicit legacy structural output. May expand shared arithmetic; checked
    /// consumers must use `operand_view` instead. The
    /// separate written-input cache can contain a registered read name.
    pub(crate) fn structural_value(&self) -> &OldMachineTerm {
        match &self.0.operand {
            MachineIntegerOperand::Selected { producer, word, .. } => {
                word.get_or_init(|| producer.word())
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.structural_value(),
            MachineIntegerOperand::Shared {
                term, structural, ..
            } => structural
                .get_or_init(|| {
                    MachineWordSpelling::Output(
                        KernelTermExport::machine(term).expect("shared machine operand"),
                    )
                })
                .written(),
            MachineIntegerOperand::Application { producer, .. } => producer.native_call(),
            MachineIntegerOperand::Written(value)
            | MachineIntegerOperand::ExactWritten { value, .. } => value.written(),
        }
    }

    pub fn value(&self) -> &OldMachineTerm {
        match &self.0.operand {
            MachineIntegerOperand::Selected { .. } => self.structural_value(),
            MachineIntegerOperand::ExactShared { producer, .. } => producer.value(),
            MachineIntegerOperand::Shared {
                term,
                native_source,
                structural,
            } => {
                match native_source.get_or_init(|| {
                    if structural.get().is_some() {
                        MachineIntegerNativeSource::Structural
                    } else {
                        MachineIntegerNativeSource::Written(MachineWordSpelling::Output(
                            KernelTermExport::machine(term).expect("shared machine operand"),
                        ))
                    }
                }) {
                    MachineIntegerNativeSource::Written(value) => value.written(),
                    MachineIntegerNativeSource::Structural => self.structural_value(),
                }
            }
            MachineIntegerOperand::Application { producer, .. } => producer.native_call(),
            MachineIntegerOperand::Written(value)
            | MachineIntegerOperand::ExactWritten { value, .. } => value.written(),
        }
    }

    fn has_written_address(&self) -> bool {
        match &self.0.operand {
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Address(..),
                ..
            } => true,
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Root(root),
                ..
            } => matches!(root.node(), KernelTermNode::IntegerAddress { .. }),
            _ => false,
        }
    }

    pub(crate) fn literal_conversion_value(&self) -> Option<MachineIntegerConstant> {
        if self.has_written_address()
            || self.captured_machine_application().is_some()
            || self.written_call_slot().is_some()
        {
            return None;
        }
        // This check only needs the written destination and the literal
        // operand. A native conversion output would materialize an
        // unnecessary compatibility view.
        let operand = self
            .shared_operand()
            .map(MachineOperandView::Shared)
            .unwrap_or_else(|| self.operand_view());
        let (destination, value) = operand.checked_literal_integer_conversion()?;
        (destination == self.ty()).then_some(value)
    }

    /// The Integer term this observation equals by the value relations of
    /// conversions (rule W): `to_integer(widen(v))` is `to_integer(v)`, an
    /// observation of σ(x) at either 32-bit format is `x` read at that
    /// format, and a conversion into a type the observation's type contains
    /// is read at that type. `None` when no relation applies: the
    /// observation is its own reading. [`IntegerTerm::from_machine`] builds
    /// the observation as written; reasoning that identifies values (the
    /// Integer engines' atoms, certificate premise matching) reads it
    /// through this. Computed once per interned observation: a bounded walk
    /// through at most three conversions, one interning of the operand.
    /// The reading of a node the walk stopped at. The walk reads through
    /// every value relation, so the node's own reading is final unless it
    /// is a literal conversion, which reads as its constant. Settling that
    /// here keeps a reading final without writing the other node's cache,
    /// which must stay a function of that node alone: interned nodes outlive
    /// a session, and either node may be read first.
    fn settled_reading(read: SharedMachineIntegerTerm) -> IntegerTerm {
        match read.literal_conversion_value() {
            Some(value) => IntegerTerm::constant(value.to_integer()),
            None => IntegerTerm::Machine(read),
        }
    }

    pub fn value_reading(&self) -> Option<&IntegerTerm> {
        if self.has_written_address()
            || self.captured_machine_application().is_some()
            || self.written_call_slot().is_some()
        {
            return None;
        }
        // Reading work is session-local even when the interned observation's
        // OnceLock survives an earlier verification. Warm global nodes must
        // not change the work charged for otherwise identical input.
        let shared_reading = self.shared_operand().map(|root| {
            let reading = if matches!(
                root.node(),
                KernelTermNode::MachineCast { .. } | KernelTermNode::MachineLiteral(_)
            ) {
                machine_view::shared_value_reading(self.ty(), root)
            } else {
                Some((self.ty(), root.clone()))
            };
            (root, reading)
        });
        self.0
            .reading
            .get_or_init(|| {
                if let Some(value) = self.literal_conversion_value() {
                    return Some(IntegerTerm::constant(value.to_integer()));
                }
                if let Some((root, reading)) = shared_reading {
                    let (ty, read) = reading?;
                    if let KernelTermNode::MachineLiteral(value) = read.node() {
                        return Some(IntegerTerm::constant(value.constant_at(ty)?.to_integer()));
                    }
                    if ty == self.ty() && read.id() == root.id() {
                        return None;
                    }
                    if let KernelTermNode::MachineObservationInput { observation, .. } = read.node()
                        && let Some(application) = observation.captured_machine_application()
                    {
                        let read = Self::application_observation(ty, application);
                        return Some(IntegerTerm::Machine(Self::from_shared(ty, read)?));
                    }
                    let read = SharedMachineIntegerTerm::from_shared(
                        ty,
                        read.with_machine_observation_type(ty),
                    )?;
                    return Some(Self::settled_reading(read));
                }
                let reading = machine_value_reading(self.ty(), self.value())?;
                match &reading {
                    ValueReading::Observation(ty, value)
                        if *ty == self.ty() && std::ptr::eq(*value, self.value()) =>
                    {
                        None
                    }
                    ValueReading::Observation(ty, value) => {
                        let read = SharedMachineIntegerTerm::intern(*ty, (*value).clone());
                        Some(Self::settled_reading(read))
                    }
                    ValueReading::Constant(value) => Some(IntegerTerm::constant(value.clone())),
                }
            })
            .as_ref()
    }
}

#[derive(Debug, Eq, PartialEq, Hash)]
struct MachineIntegerKey {
    ty: MachineIntegerType,
    source: MachineIntegerSourceKey,
}

/// Equality is exact, arena and term id included. Hashing omits the arena
/// token and writes a shared term's content fingerprint in place of its id:
/// both are allocation counters that depend on what the process ran before,
/// and the hash is the observation's stored fingerprint.
#[derive(Clone, Debug, Eq, PartialEq)]
enum MachineIntegerSourceKey {
    // The shared operand's term id and content fingerprint. The key does not
    // retain the term: a dead entry must not keep the term, or readings cached
    // on it, alive for a later verification run. Term ids are never reused.
    Shared {
        id: u64,
        fingerprint: u64,
    },
    Address {
        arena: u32,
        value: AddressKey,
    },
    Scalar {
        arena: u32,
        value: ScalarAtom,
    },
    Compound {
        arena: u32,
        fingerprint: u64,
        value: ScalarStorageKey,
    },
    Application {
        arena: u32,
        application: Arc<PureApplicationIdentity>,
    },
}
impl Hash for MachineIntegerSourceKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Shared { fingerprint, .. } => fingerprint.hash(state),
            Self::Address { value, .. } => value.hash(state),
            Self::Scalar { value, .. } => value.hash(state),
            Self::Compound { fingerprint, .. } => fingerprint.hash(state),
            Self::Application { application, .. } => application.hash(state),
        }
    }
}

impl MachineIntegerKey {
    // A boxed conversion's Integer child may read a machine observation while
    // preparing its identity. Hash it before taking the machine interner lock.
    fn fingerprint(&self) -> u64 {
        if let MachineIntegerSourceKey::Compound {
            arena, fingerprint, ..
        } = &self.source
        {
            return Self::compound_bucket(self.ty, *arena, *fingerprint);
        }
        let mut hasher = crate::id_hash::FingerprintHasher::default();
        self.hash(&mut hasher);
        hasher.finish()
    }

    fn native(ty: MachineIntegerType, value: &OldMachineTerm) -> Self {
        Self::native_key(ty, value, false).expect("insertion can prepare a new word key")
    }

    fn indexed_native(ty: MachineIntegerType, value: &OldMachineTerm) -> Option<Self> {
        Self::native_key(ty, value, true)
    }

    fn native_key(ty: MachineIntegerType, value: &OldMachineTerm, indexed: bool) -> Option<Self> {
        if let OldMachineTerm::ClickFunctionApplication { name, arguments } = value {
            return Some(Self::application(
                ty,
                SharedPureApplication::identity_for(name, arguments),
            ));
        }
        if let OldMachineTerm::IntegerAddress(address, _) = value {
            return Some(Self::address(ty, address.shared()));
        }
        let arena = super::memory_arena_token();
        let source = if let Some(value) = ScalarAtom::native(value) {
            MachineIntegerSourceKey::Scalar { arena, value }
        } else {
            let mut hash = crate::id_hash::FingerprintHasher::default();
            value.hash(&mut hash);
            let fingerprint = hash.finish();
            let key = if indexed {
                let bucket = Self::compound_bucket(ty, arena, fingerprint);
                let candidates = MACHINE_INTEGER_INTERNER
                    .get()?
                    .lock()
                    .expect("machine Integer interner lock poisoned")
                    .compound_candidates(bucket, ty, arena, fingerprint)?;
                candidates
                    .into_iter()
                    .find(|key| key.matches_native(value))?
            } else {
                ScalarStorageKey::native(value)
            };
            MachineIntegerSourceKey::Compound {
                arena,
                fingerprint,
                value: key,
            }
        };
        Some(Self { ty, source })
    }

    /// A compound key's bucket. The arena token is no part of it: the token
    /// is an allocation counter, and the bucket is the observation's stored
    /// fingerprint. Candidates still compare their arena exactly.
    fn compound_bucket(ty: MachineIntegerType, _arena: u32, fingerprint: u64) -> u64 {
        let mut hash = crate::id_hash::FingerprintHasher::default();
        (ty, fingerprint).hash(&mut hash);
        hash.finish()
    }

    fn address(ty: MachineIntegerType, address: &SharedAddress) -> Self {
        Self {
            ty,
            source: MachineIntegerSourceKey::Address {
                arena: super::memory_arena_token(),
                value: AddressKey::shared(address),
            },
        }
    }

    fn application(ty: MachineIntegerType, application: Arc<PureApplicationIdentity>) -> Self {
        Self {
            ty,
            source: MachineIntegerSourceKey::Application {
                arena: super::memory_arena_token(),
                application,
            },
        }
    }
}

#[derive(Default)]
struct MachineIntegerInterner {
    next_id: u64,
    values: crate::id_hash::U64Map<Vec<(MachineIntegerKey, Weak<SharedMachineIntegerNode>)>>,
    cleanup_queue: VecDeque<(u64, usize)>,
}

static MACHINE_INTEGER_INTERNER: OnceLock<Mutex<MachineIntegerInterner>> = OnceLock::new();

impl MachineIntegerInterner {
    fn compound_candidates(
        &self,
        bucket: u64,
        format: MachineIntegerType,
        arena: u32,
        fingerprint: u64,
    ) -> Option<Vec<ScalarStorageKey>> {
        Some(
            self.values
                .get(&bucket)?
                .iter()
                .filter_map(|(key, _)| {
                    let MachineIntegerSourceKey::Compound {
                        arena: candidate_arena,
                        fingerprint: candidate_fingerprint,
                        value,
                    } = &key.source
                    else {
                        return None;
                    };
                    (key.ty == format
                        && *candidate_arena == arena
                        && *candidate_fingerprint == fingerprint)
                        .then(|| value.clone())
                })
                .collect(),
        )
    }

    fn find(&self, key: &MachineIntegerKey, fingerprint: u64) -> Option<SharedMachineIntegerTerm> {
        self.values
            .get(&fingerprint)?
            .iter()
            .find_map(|(candidate, node)| {
                (candidate == key)
                    .then(|| node.upgrade().map(SharedMachineIntegerTerm))
                    .flatten()
            })
    }

    fn remember(
        &mut self,
        key: MachineIntegerKey,
        fingerprint: u64,
        node: &SharedMachineIntegerTerm,
    ) {
        if self.find(&key, fingerprint).is_some() {
            return;
        }
        self.values
            .entry(fingerprint)
            .or_default()
            .push((key, Arc::downgrade(&node.0)));
        self.cleanup_queue
            .push_back((fingerprint, Arc::as_ptr(&node.0) as usize));
    }

    fn intern(
        &mut self,
        key: MachineIntegerKey,
        fingerprint: u64,
        operand: impl FnOnce() -> MachineIntegerOperand,
    ) -> SharedMachineIntegerTerm {
        for _ in 0..8 {
            let Some((fingerprint, pointer)) = self.cleanup_queue.pop_front() else {
                break;
            };
            if let Some(bucket) = self.values.get_mut(&fingerprint) {
                if bucket
                    .iter()
                    .any(|(_, node)| node.as_ptr() as usize == pointer && node.strong_count() != 0)
                {
                    self.cleanup_queue.push_back((fingerprint, pointer));
                }
                bucket.retain(|(_, node)| {
                    node.as_ptr() as usize != pointer || node.strong_count() != 0
                });
                if bucket.is_empty() {
                    self.values.remove(&fingerprint);
                }
            }
        }
        if let Some(bucket) = self.values.get(&fingerprint) {
            for (candidate, node) in bucket {
                if candidate == &key
                    && let Some(node) = node.upgrade()
                {
                    return SharedMachineIntegerTerm(node);
                }
            }
        }
        let id = self.next_id;
        self.next_id = self
            .next_id
            .checked_add(1)
            .expect("machine Integer identity exhausted");
        let operand = operand();
        let node = Arc::new(SharedMachineIntegerNode {
            id,
            fingerprint,
            ty: key.ty,
            operand,
            reading: OnceLock::new(),
        });
        self.values
            .entry(fingerprint)
            .or_default()
            .push((key, Arc::downgrade(&node)));
        self.cleanup_queue
            .push_back((fingerprint, Arc::as_ptr(&node) as usize));
        SharedMachineIntegerTerm(node)
    }
}

/// An immutable Integer node.  Children are interned by shallow identity, so
/// cloning a shared child never clones its transitive DAG.
pub struct SharedIntegerTerm(KernelTerm);

impl SharedIntegerTerm {
    pub(in crate::kernel) fn from_root(root: KernelTerm) -> Self {
        debug_assert_eq!(root.ty(), &KernelType::Integer);
        Self(root)
    }

    pub(crate) fn root(&self) -> &KernelTerm {
        &self.0
    }

    pub(crate) fn mathematical_root(&self) -> Option<&KernelTerm> {
        self.0.is_mathematical_integer().then_some(&self.0)
    }

    #[cfg(test)]
    pub(crate) fn downgrade(&self) -> super::kernel_term::WeakKernelTerm {
        self.0.downgrade()
    }

    pub(crate) fn is_literal_arithmetic(&self) -> bool {
        self.0.is_literal_integer_arithmetic()
    }

    pub(super) fn mathematical_id(root: &KernelTerm) -> u64 {
        (1 << 63) | root.id()
    }

    pub(crate) fn id(&self) -> u64 {
        self.0
            .retained_integer_exact_id()
            .expect("Integer identity")
    }

    /// The content fingerprint stored with [`Self::id`]'s identity.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0
            .retained_integer_fingerprint()
            .expect("Integer identity")
    }

    pub(crate) fn as_ref(&self) -> &IntegerTerm {
        self.0.integer_native_compat().expect("Integer operand")
    }

    /// Read arithmetic through its observations' value relations (rule W).
    /// The retained reading is memoized on each node of the selected DAG.
    pub(crate) fn read_through(&self) -> SharedIntegerTerm {
        self.read_through_ref().clone()
    }

    pub(crate) fn read_through_ref(&self) -> &SharedIntegerTerm {
        if self.0.is_mathematical_integer() {
            return self;
        }
        if self.0.integer_reading().get().is_none() {
            self.compute_read_through();
        }
        self.0
            .integer_reading()
            .get()
            .and_then(Option::as_ref)
            .unwrap_or(self)
    }

    fn compute_read_through(&self) {
        let mut pending = vec![(&self.0, false)];
        while let Some((root, expanded)) = pending.pop() {
            if root.is_mathematical_integer() || root.integer_reading().get().is_some() {
                continue;
            }
            let reading = match root.node() {
                // Rule W relates values through conversions. A retained
                // read already names its value at the written format.
                KernelTermNode::MachineObservation { operand, .. }
                    if matches!(operand.node(), KernelTermNode::MemoryLoad { .. }) =>
                {
                    None
                }
                KernelTermNode::MachineObservation { .. } => root
                    .exact_shared_integer_observation()
                    .and_then(|observation| observation.value_reading().cloned())
                    .map(Self::intern),
                KernelTermNode::IntegerOperation {
                    operator,
                    arguments,
                } => {
                    if !expanded {
                        pending.push((root, true));
                        pending.extend(arguments.iter().rev().map(|child| (child, false)));
                        continue;
                    }
                    let children: Vec<_> = arguments
                        .iter()
                        .map(|child| {
                            child
                                .integer_reading()
                                .get()
                                .and_then(Option::as_ref)
                                .map_or(child, SharedIntegerTerm::root)
                                .clone()
                        })
                        .collect();
                    (children != *arguments).then(|| {
                        Self::from_root(KernelTerm::intern_native_integer(
                            KernelTermNode::IntegerOperation {
                                operator: *operator,
                                arguments: children,
                            },
                        ))
                    })
                }
                _ => None,
            };
            if let Some(reading) = &reading {
                if reading.root() == root {
                    let _ = root.integer_reading().set(None);
                    continue;
                }
                let _ = reading.root().integer_reading().set(None);
            }
            let _ = root.integer_reading().set(reading);
        }
    }

    pub(crate) fn intern(term: IntegerTerm) -> Self {
        if let Some(root) = term.mathematical_root() {
            return Self::from_root(root);
        }
        let root = KernelTermImport::default().integer_input(&term);
        root.remember_integer_identity(&term);
        let shared = Self::from_root(root);
        // Native callers introduce a node before they publish its identity or
        // rule-W reading as a fact. Preserve lookup-only identity and reading.
        let _ = shared.read_through_ref().id();
        shared
    }
}

impl From<IntegerTerm> for SharedIntegerTerm {
    fn from(term: IntegerTerm) -> Self {
        Self::intern(term)
    }
}

impl std::ops::Deref for SharedIntegerTerm {
    type Target = IntegerTerm;

    fn deref(&self) -> &Self::Target {
        self.as_ref()
    }
}

impl Clone for SharedIntegerTerm {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl PartialEq for SharedIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for SharedIntegerTerm {}

impl Hash for SharedIntegerTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id().hash(state);
    }
}

impl PartialOrd for SharedIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SharedIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl fmt::Debug for SharedIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SharedIntegerTerm")
            .field("id", &self.id())
            .finish()
    }
}

impl PartialEq for IntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == std::cmp::Ordering::Equal
    }
}

impl Eq for IntegerTerm {}

impl Hash for IntegerTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.shallow_key().hash(state);
    }
}

impl PartialOrd for IntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.shallow_key().cmp(&other.shallow_key())
    }
}

impl fmt::Debug for IntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Constant(value) => formatter.debug_tuple("Constant").field(value).finish(),
            Self::Variable(variable) => formatter.debug_tuple("Variable").field(variable).finish(),
            Self::Machine(value) => formatter.debug_tuple("Machine").field(&value.id()).finish(),
            Self::Negate(value) => formatter.debug_tuple("Negate").field(&value.id()).finish(),
            Self::Add(left, right) => formatter
                .debug_tuple("Add")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::Subtract(left, right) => formatter
                .debug_tuple("Subtract")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::Multiply(left, right) => formatter
                .debug_tuple("Multiply")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::TruncatingQuotient(left, right) => formatter
                .debug_tuple("TruncatingQuotient")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::TruncatingRemainder(left, right) => formatter
                .debug_tuple("TruncatingRemainder")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::PureFunctionApplication(application) => formatter
                .debug_struct("PureFunctionApplication")
                .field("id", &application.id())
                .finish(),
            Self::AlgebraicMatch { scrutinee, arms } => formatter
                .debug_struct("AlgebraicMatch")
                .field("scrutinee", scrutinee)
                .field("arms", arms)
                .finish(),
            Self::If {
                condition,
                then_term,
                else_term,
            } => formatter
                .debug_struct("If")
                .field("condition", condition)
                .field("then_term", &then_term.id())
                .field("else_term", &else_term.id())
                .finish(),
            Self::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => formatter
                .debug_struct("RangeFold")
                .field("index", index)
                .field("initial", &initial.id())
                .field("accumulator", accumulator)
                .field("item", item)
                .field("body", &body.id())
                .finish(),
        }
    }
}

impl fmt::Display for SharedIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut seen = std::collections::BTreeSet::new();
        fmt_integer_shared(self, formatter, &mut seen)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) enum IntegerShallowKey {
    Constant(BigInt),
    Variable(Variable),
    Machine(u64),
    Negate(u64),
    Add(u64, u64),
    Subtract(u64, u64),
    Multiply(u64, u64),
    TruncatingQuotient(u64, u64),
    TruncatingRemainder(u64, u64),
    PureFunctionApplication(u64),
    AlgebraicMatch {
        scrutinee: Box<AlgebraicTerm>,
        arms: Vec<AlgebraicIntegerMatchArm>,
    },
    If(crate::kernel::StoredConditionTerm, u64, u64),
    RangeFold(IntegerRangeIdentity, u64, Variable, Variable, u64),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) enum IntegerRangeIdentity {
    Int32(u64, u64),
    UInt64(u64, u64),
    Integer(u64, u64),
}

impl IntegerShallowKey {
    /// A content fingerprint: the key's shape and non-identity payload, with
    /// `slots` the stored fingerprints of its identity children in order.
    pub(super) fn content_fingerprint(&self, slots: &[u64]) -> u64 {
        let mut hasher = crate::id_hash::FingerprintHasher::default();
        std::mem::discriminant(self).hash(&mut hasher);
        match self {
            Self::Constant(value) => value.hash(&mut hasher),
            Self::Variable(variable) => variable.hash(&mut hasher),
            Self::AlgebraicMatch { scrutinee, arms } => {
                scrutinee.hash(&mut hasher);
                for arm in arms {
                    arm.variant.hash(&mut hasher);
                }
            }
            Self::If(condition, ..) => condition.root_fingerprint().hash(&mut hasher),
            Self::RangeFold(index, _, accumulator, item, _) => {
                std::mem::discriminant(index).hash(&mut hasher);
                accumulator.hash(&mut hasher);
                item.hash(&mut hasher);
            }
            _ => {}
        }
        slots.hash(&mut hasher);
        hasher.finish()
    }

    pub(super) fn operation(
        operator: KernelIntegerOperator,
        left: u64,
        right: Option<u64>,
    ) -> Self {
        use KernelIntegerOperator as Op;
        match operator {
            Op::Negate => Self::Negate(left),
            Op::Add => Self::Add(left, right.unwrap()),
            Op::Subtract => Self::Subtract(left, right.unwrap()),
            Op::Multiply => Self::Multiply(left, right.unwrap()),
            Op::TruncatingQuotient => Self::TruncatingQuotient(left, right.unwrap()),
            Op::TruncatingRemainder => Self::TruncatingRemainder(left, right.unwrap()),
        }
    }

    pub(super) fn mathematical(root: &KernelTerm) -> Self {
        let id = SharedIntegerTerm::mathematical_id;
        match root.node() {
            KernelTermNode::IntegerLiteral(value) => Self::Constant(value.clone()),
            KernelTermNode::Variable(variable) => Self::Variable(*variable),
            KernelTermNode::IntegerOperation {
                operator,
                arguments,
            } => Self::operation(*operator, id(&arguments[0]), arguments.get(1).map(id)),
            KernelTermNode::Fold(fold) => {
                let [start, end, initial, body] = &fold.arguments;
                Self::RangeFold(
                    IntegerRangeIdentity::Integer(id(start), id(end)),
                    id(initial),
                    fold.accumulator,
                    fold.item,
                    id(body),
                )
            }
            _ => unreachable!("mathematical Integer key"),
        }
    }
}

impl IntegerTerm {
    /// This term read through its root observation's value relations
    /// (rule W, [`SharedMachineIntegerTerm::value_reading`]): the reading of
    /// a machine observation that has one, and the term itself otherwise.
    /// O(1) after the observation's first reading.
    pub fn value_read(&self) -> &IntegerTerm {
        match self {
            Self::Machine(machine) => machine.value_reading().unwrap_or(self),
            _ => self,
        }
    }

    #[track_caller]
    pub fn from_machine(ty: MachineIntegerType, value: OldMachineTerm) -> Option<Self> {
        if ty.format().bits() == 128 && !ty.accepts_wide_term(&value) {
            return None;
        }
        {
            use crate::kernel::machine_integer::format_audit as audit;
            if audit::is_sign_free_word_operator(&value) {
                if ty == MachineIntegerType::UInt32 {
                    audit::record(
                        audit::WordIdentity::UInt32OperatorAtInt32,
                        std::panic::Location::caller(),
                    );
                } else if ty.format().bits() < 32 {
                    audit::record(
                        audit::WordIdentity::NarrowValueAsWord,
                        std::panic::Location::caller(),
                    );
                }
            }
        }
        // A constant's observation is its value (kept: a literal has no
        // structure an Integer constant loses).
        if let Some(constant) = ty.constant_from_term(&value) {
            return Some(Self::constant(constant.to_integer()));
        }
        if is_machine_constant(&value) {
            return None;
        }
        // The observation is built as written (lowering is structural):
        // `to_integer(x as int32)` keeps its widening and an observation of
        // σ keeps σ. The value relations between such an observation and
        // its operand's (rule W) are read by reasoning through
        // `SharedMachineIntegerTerm::value_reading`, not folded here. The
        // reading also decides which observations are well-formed, so an
        // observation is built exactly when its reading exists.
        if let ValueReading::Constant(constant) = machine_value_reading(ty, &value)? {
            return Some(Self::constant(constant));
        }
        // A conversion into a type `ty` contains, observed at `ty`, is
        // observed at its own type: the value is that type's, and the
        // observation names it at its own format (kept: an observation type
        // wider than the value's format is the caller's, not structure the
        // source wrote, and the conversion itself is retained).
        match &value {
            OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                to: destination,
                ..
            } if *destination != ty
                && ty.format().bits() <= 32
                && ty.format().contains(destination.format()) =>
            {
                Self::from_machine(*destination, value)
            }
            _ => Some(Self::Machine(SharedMachineIntegerTerm::intern(ty, value))),
        }
    }

    pub(crate) fn is_mathematical(&self) -> bool {
        let retained = |value: &SharedIntegerTerm| value.mathematical_root().is_some();
        match self {
            Self::Constant(_) | Self::Variable(_) => true,
            Self::Negate(value) => retained(value),
            crate::kernel::binary_integer_term!(left, right) => retained(left) && retained(right),
            Self::RangeFold {
                index: IntegerRangeFoldIndex::Integer { start, end },
                initial,
                body,
                ..
            } => [start, end, initial, body].into_iter().all(retained),
            _ => false,
        }
    }

    pub(super) fn mathematical_root(&self) -> Option<KernelTerm> {
        use KernelIntegerOperator as Op;
        let operation = |operator, left: &SharedIntegerTerm, right: &SharedIntegerTerm| {
            Some(KernelTerm::intern_native_integer(
                KernelTermNode::IntegerOperation {
                    operator,
                    arguments: vec![
                        left.mathematical_root()?.clone(),
                        right.mathematical_root()?.clone(),
                    ],
                },
            ))
        };
        let root = match self {
            Self::Constant(value) => KernelTermNode::IntegerLiteral(value.clone()),
            Self::Variable(variable) => KernelTermNode::Variable(*variable),
            Self::Negate(value) => KernelTermNode::IntegerOperation {
                operator: Op::Negate,
                arguments: vec![value.mathematical_root()?.clone()],
            },
            Self::Add(left, right) => return operation(Op::Add, left, right),
            Self::Subtract(left, right) => return operation(Op::Subtract, left, right),
            Self::Multiply(left, right) => return operation(Op::Multiply, left, right),
            Self::TruncatingQuotient(left, right) => {
                return operation(Op::TruncatingQuotient, left, right);
            }
            Self::TruncatingRemainder(left, right) => {
                return operation(Op::TruncatingRemainder, left, right);
            }
            Self::RangeFold {
                index: IntegerRangeFoldIndex::Integer { start, end },
                initial,
                accumulator,
                item,
                body,
            } => KernelTermNode::Fold(KernelFold {
                index: KernelFoldIndex::Integer,
                accumulator: *accumulator,
                item: *item,
                arguments: [
                    start.mathematical_root()?.clone(),
                    end.mathematical_root()?.clone(),
                    initial.mathematical_root()?.clone(),
                    body.mathematical_root()?.clone(),
                ],
            }),
            _ => return None,
        };
        Some(KernelTerm::intern_native_integer(root))
    }

    /// The stored fingerprints of [`Self::shallow_key`]'s identity children.
    pub(super) fn slot_fingerprints(&self) -> Vec<u64> {
        match self {
            Self::Constant(_) | Self::Variable(_) => Vec::new(),
            Self::Machine(value) => vec![value.fingerprint()],
            Self::Negate(value) => vec![value.fingerprint()],
            Self::Add(left, right)
            | Self::Subtract(left, right)
            | Self::Multiply(left, right)
            | Self::TruncatingQuotient(left, right)
            | Self::TruncatingRemainder(left, right) => {
                vec![left.fingerprint(), right.fingerprint()]
            }
            Self::PureFunctionApplication(application) => vec![application.fingerprint()],
            Self::AlgebraicMatch { arms, .. } => {
                arms.iter().map(|arm| arm.body.fingerprint()).collect()
            }
            Self::If {
                then_term,
                else_term,
                ..
            } => vec![then_term.fingerprint(), else_term.fingerprint()],
            Self::RangeFold {
                index,
                initial,
                body,
                ..
            } => {
                let (start, end) = match index {
                    IntegerRangeFoldIndex::Int32 { start, end }
                    | IntegerRangeFoldIndex::UInt64 { start, end } => {
                        (start.fingerprint(), end.fingerprint())
                    }
                    IntegerRangeFoldIndex::Integer { start, end } => {
                        (start.fingerprint(), end.fingerprint())
                    }
                };
                vec![start, end, initial.fingerprint(), body.fingerprint()]
            }
        }
    }

    pub(super) fn shallow_key(&self) -> IntegerShallowKey {
        match self {
            Self::Constant(value) => IntegerShallowKey::Constant(value.clone()),
            Self::Variable(variable) => IntegerShallowKey::Variable(*variable),
            Self::Machine(value) => IntegerShallowKey::Machine(value.id()),
            Self::Negate(value) => IntegerShallowKey::Negate(value.id()),
            Self::Add(left, right) => IntegerShallowKey::Add(left.id(), right.id()),
            Self::Subtract(left, right) => IntegerShallowKey::Subtract(left.id(), right.id()),
            Self::Multiply(left, right) => IntegerShallowKey::Multiply(left.id(), right.id()),
            Self::TruncatingQuotient(left, right) => {
                IntegerShallowKey::TruncatingQuotient(left.id(), right.id())
            }
            Self::TruncatingRemainder(left, right) => {
                IntegerShallowKey::TruncatingRemainder(left.id(), right.id())
            }
            Self::PureFunctionApplication(application) => {
                IntegerShallowKey::PureFunctionApplication(application.id())
            }
            Self::AlgebraicMatch { scrutinee, arms } => IntegerShallowKey::AlgebraicMatch {
                scrutinee: scrutinee.clone(),
                arms: arms.clone(),
            },
            Self::If {
                condition,
                then_term,
                else_term,
            } => IntegerShallowKey::If(condition.clone(), then_term.id(), else_term.id()),
            Self::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => IntegerShallowKey::RangeFold(
                match index {
                    IntegerRangeFoldIndex::Int32 { start, end } => {
                        IntegerRangeIdentity::Int32(start.id(), end.id())
                    }
                    IntegerRangeFoldIndex::UInt64 { start, end } => {
                        IntegerRangeIdentity::UInt64(start.id(), end.id())
                    }
                    IntegerRangeFoldIndex::Integer { start, end } => {
                        IntegerRangeIdentity::Integer(start.id(), end.id())
                    }
                },
                initial.id(),
                *accumulator,
                *item,
                body.id(),
            ),
        }
    }
}

/// A value reading of a machine observation: an Integer constant, or the
/// observation at `.0` of the operand `.1`, borrowed from the observed term.
pub(crate) enum ValueReading<'a> {
    Constant(BigInt),
    Observation(MachineIntegerType, &'a OldMachineTerm),
}

fn is_machine_constant(value: &OldMachineTerm) -> bool {
    value.written_literal_bits().is_some()
}

/// The value relations of an Integer observation of a conversion (rule W),
/// read through at most a σ, a retyping and a widening chain, each strictly
/// narrowing or removing one conversion, so the walk is bounded by the
/// closed set of machine widths:
/// - an `int32` or `uint32` observation reads its operand's 32 bits, which
///   σ keeps: `to_integer` of σ(x) at either format is `x` read there;
/// - a conversion's result is a value of its destination type, and a wider
///   type that contains that type observes the same value in it;
/// - a widening preserves its operand's value: `to_integer(widen(v))` is
///   `to_integer(v)`.
///
/// `None` for an observation no reading supports (a conversion's result
/// observed at a type that does not contain its destination).
pub(crate) fn machine_value_reading(
    ty: MachineIntegerType,
    value: &OldMachineTerm,
) -> Option<ValueReading<'_>> {
    let mut value = value;
    if matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::UInt32) {
        // Rule W: σ keeps its operand's 32 bits, so σ(x) observed at
        // either 32-bit format is `x` read there. σ of σ is kept as
        // written, so each σ is read through in turn: the walk is the
        // written chain.
        while let Some((_, operand)) = value.sign_cast32_operand() {
            value = operand;
        }
    }
    match value {
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            to: destination,
            ..
        } if *destination != ty
            && ty.format().bits() <= 32
            && ty.format().contains(destination.format()) =>
        {
            return machine_value_reading(*destination, value);
        }
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            to: destination,
            ..
        } if *destination != ty => {
            return None;
        }
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: source,
            value: operand,
            ..
        } if ty.format().bits() > source.format().bits()
            && ty.format().contains(source.format()) =>
        {
            return machine_value_reading(*source, operand);
        }
        // A value-preserving 32-to-64-bit extension node, the spelling C
        // lowering builds, is read as its operand like the generic widening.
        cast_term!(Int64From32, operand) if ty == MachineIntegerType::Int64 => {
            return machine_value_reading(MachineIntegerType::Int32, operand);
        }
        cast_term!(Int64FromUInt32, operand) if ty == MachineIntegerType::Int64 => {
            return machine_value_reading(MachineIntegerType::UInt32, operand);
        }
        cast_term!(UInt64From32, operand) if ty == MachineIntegerType::UInt64 => {
            return machine_value_reading(MachineIntegerType::UInt32, operand);
        }
        _ => {}
    }
    if is_machine_constant(value) {
        ty.constant_from_term(value)
            .map(|constant| ValueReading::Constant(constant.to_integer()))
    } else {
        Some(ValueReading::Observation(ty, value))
    }
}

/// Exact identity shared by a native node and retained syntax. The optional
/// observation keeps its ID live even when the native node goes away.
pub(super) struct IntegerIdentity {
    pub(super) id: u64,
    /// A content fingerprint over the key's children's stored fingerprints,
    /// fixed by the first interning. Never an id.
    pub(super) fingerprint: u64,
    pub(super) key: IntegerShallowKey,
    pub(super) observation: Option<SharedMachineIntegerTerm>,
}

impl IntegerIdentity {
    pub(super) fn retained(
        key: IntegerShallowKey,
        content: u64,
        observation: Option<SharedMachineIntegerTerm>,
    ) -> Arc<Self> {
        let fingerprint = integer_key_fingerprint(&key);
        integer_interner()
            .lock()
            .expect("Integer interner lock poisoned")
            .intern_identity(key, observation, fingerprint, content)
    }
}

#[derive(Default)]
struct IntegerInterner {
    next_id: u64,
    identities: crate::id_hash::U64Map<Vec<Weak<IntegerIdentity>>>,
    cleanup_queue: VecDeque<(u64, usize)>,
}

static INTEGER_INTERNER: OnceLock<Mutex<IntegerInterner>> = OnceLock::new();

fn integer_interner() -> &'static Mutex<IntegerInterner> {
    INTEGER_INTERNER.get_or_init(Default::default)
}

impl IntegerInterner {
    fn intern_identity(
        &mut self,
        key: IntegerShallowKey,
        observation: Option<SharedMachineIntegerTerm>,
        fingerprint: u64,
        content: u64,
    ) -> Arc<IntegerIdentity> {
        for _ in 0..8 {
            let Some((fingerprint, pointer)) = self.cleanup_queue.pop_front() else {
                break;
            };
            if let Some(bucket) = self.identities.get_mut(&fingerprint) {
                if bucket
                    .iter()
                    .any(|entry| entry.as_ptr() as usize == pointer && entry.strong_count() != 0)
                {
                    self.cleanup_queue.push_back((fingerprint, pointer));
                }
                bucket.retain(|entry| {
                    entry.as_ptr() as usize != pointer || entry.strong_count() != 0
                });
                if bucket.is_empty() {
                    self.identities.remove(&fingerprint);
                }
            }
        }
        let bucket = self.identities.entry(fingerprint).or_default();
        if let Some(identity) = bucket
            .iter()
            .filter_map(Weak::upgrade)
            .find(|entry| entry.key == key)
        {
            return identity;
        }
        let id = self.next_id;
        self.next_id = id
            .checked_add(1)
            .filter(|id| *id < (1 << 63))
            .expect("native Integer node identity exhausted");
        let identity = Arc::new(IntegerIdentity {
            id,
            fingerprint: content,
            key,
            observation,
        });
        bucket.push(Arc::downgrade(&identity));
        self.cleanup_queue
            .push_back((fingerprint, Arc::as_ptr(&identity) as usize));
        identity
    }
}

fn integer_key_fingerprint(key: &IntegerShallowKey) -> u64 {
    let mut hasher = crate::id_hash::FingerprintHasher::default();
    key.hash(&mut hasher);
    hasher.finish()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum IntegerComparisonOperator {
    LessThan,
    LessEqual,
    GreaterThan,
    GreaterEqual,
    Equal,
    NotEqual,
}

impl IntegerComparisonOperator {
    fn compare_literals(self, left: &BigInt, right: &BigInt) -> bool {
        charge_binary_bits(left, right);
        self.accepts_order(left.cmp(right))
    }

    pub(in crate::kernel) fn accepts_order(self, order: std::cmp::Ordering) -> bool {
        match self {
            Self::LessThan => order.is_lt(),
            Self::LessEqual => order.is_le(),
            Self::GreaterThan => order.is_gt(),
            Self::GreaterEqual => order.is_ge(),
            Self::Equal => order.is_eq(),
            Self::NotEqual => !order.is_eq(),
        }
    }
}

impl IntegerTerm {
    pub fn var(variable: Variable) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        Self::Variable(variable)
    }

    pub fn constant(value: BigInt) -> Self {
        charge_integer_bits(&value);
        Self::Constant(value)
    }

    pub fn constant_i64(value: i64) -> Self {
        Self::Constant(BigInt::from(value))
    }

    pub fn parse_constant(value: &str) -> Option<Self> {
        BigInt::from_str(value).ok().map(Self::constant)
    }

    pub fn range_fold(
        index: IntegerRangeFoldIndex,
        initial: Self,
        accumulator: Variable,
        item: Variable,
        body: Self,
    ) -> Self {
        let native = Self::RangeFold {
            index,
            initial: SharedIntegerTerm::intern(initial),
            accumulator,
            item,
            body: SharedIntegerTerm::intern(body),
        };
        let fold = KernelFold::import_integer(&mut KernelTermImport::default(), &native)
            .expect("Integer fold producer");
        let root = fold.into_term();
        // This native API returns one shallow root reading; its children retain
        // common handles. Common producers retain KernelFold directly.
        KernelTermExport::default()
            .integer(&root)
            .expect("Integer fold result reading")
            .as_ref()
            .clone()
    }

    /// Apply the checked empty-range or one-element fold law when both
    /// endpoints are concrete. Symbolic and reversed ranges remain opaque;
    /// this helper never enumerates a range.
    #[cfg(test)]
    pub(crate) fn range_fold_empty_or_step(
        index: &IntegerRangeFoldIndex,
        initial: &Self,
        accumulator: Variable,
        item: Variable,
        body: &Self,
    ) -> Result<Option<Self>, crate::kernel::reasoning::IntegerPureSubstitutionError> {
        if matches!(index, IntegerRangeFoldIndex::Integer { .. }) && accumulator == item {
            return Err(crate::kernel::reasoning::IntegerPureSubstitutionError::UnsupportedCarrier);
        }
        let (start, end) = match index {
            IntegerRangeFoldIndex::Int32 { start, end } => (
                match start.value() {
                    literal_word if let Some(value) = &literal_word.written_word32_bits() => {
                        Some(i64::from(constant_u32(*value) as i32))
                    }
                    _ => None,
                },
                match end.value() {
                    literal_word if let Some(value) = &literal_word.written_word32_bits() => {
                        Some(i64::from(constant_u32(*value) as i32))
                    }
                    _ => None,
                },
            ),
            IntegerRangeFoldIndex::UInt64 { start, end } => {
                let constant = |endpoint: &SharedIntegerRangeEndpoint| {
                    endpoint
                        .value()
                        .uint64_as_const()
                        .and_then(|value| i64::try_from(value).ok())
                };
                (constant(start), constant(end))
            }
            IntegerRangeFoldIndex::Integer { start, end } => (
                start.as_const().and_then(|value| value.to_i64()),
                end.as_const().and_then(|value| value.to_i64()),
            ),
        };
        let (Some(start), Some(end)) = (start, end) else {
            return Ok(None);
        };
        if start >= end {
            return Ok(Some(initial.clone()));
        }
        if end == start + 1 {
            return Ok(Some(
                crate::kernel::reasoning::instantiate_integer_range_fold_step(
                    body,
                    accumulator,
                    initial,
                    item,
                    &Self::constant_i64(start),
                    index.machine_item_type(),
                )?,
            ));
        }
        Ok(None)
    }

    pub(crate) fn if_then_else_stored(
        condition: crate::kernel::StoredConditionTerm,
        then_term: Self,
        else_term: Self,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        match condition.producer_view().constant() {
            Some(true) => then_term,
            Some(false) => else_term,
            None => {
                let then_term = SharedIntegerTerm::intern(then_term);
                let else_term = SharedIntegerTerm::intern(else_term);
                if then_term == else_term {
                    return then_term.as_ref().clone();
                }
                Self::If {
                    condition,
                    then_term,
                    else_term,
                }
            }
        }
    }

    pub fn as_const(&self) -> Option<&BigInt> {
        match self {
            Self::Constant(value) => Some(value),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn negate(value: Self) -> Self {
        match value {
            Self::Constant(value) => {
                charge_integer_bits(&value);
                Self::Constant(-value)
            }
            Self::Negate(inner) => inner.as_ref().clone(),
            value => Self::Negate(SharedIntegerTerm::intern(value)),
        }
    }

    pub(crate) fn add(left: Self, right: Self) -> Self {
        if let (Self::Constant(left), Self::Constant(right)) = (&left, &right) {
            charge_binary_bits(left, right);
            return Self::Constant(left + right);
        }
        if left.as_const().is_some_and(Zero::is_zero) {
            return right;
        }
        if right.as_const().is_some_and(Zero::is_zero) {
            return left;
        }
        Self::Add(
            SharedIntegerTerm::intern(left),
            SharedIntegerTerm::intern(right),
        )
    }

    pub(crate) fn subtract(left: Self, right: Self) -> Self {
        if let (Self::Constant(left), Self::Constant(right)) = (&left, &right) {
            charge_binary_bits(left, right);
            return Self::Constant(left - right);
        }
        if right.as_const().is_some_and(Zero::is_zero) {
            return left;
        }
        Self::Subtract(
            SharedIntegerTerm::intern(left),
            SharedIntegerTerm::intern(right),
        )
    }

    pub(crate) fn truncating_quotient(left: Self, right: Self) -> Self {
        Self::truncating_division(left, right, false)
    }

    pub(crate) fn truncating_remainder(left: Self, right: Self) -> Self {
        Self::truncating_division(left, right, true)
    }

    fn truncating_division(left: Self, right: Self, remainder: bool) -> Self {
        if let Some(value) = Self::truncating_division_literal(&left, &right, remainder) {
            return value;
        }
        Self::raw_truncating_division(left.into(), right.into(), remainder)
    }

    pub(crate) fn truncating_division_shared(
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
        remainder: bool,
    ) -> Self {
        if let Some(value) = Self::truncating_division_literal(&left, &right, remainder) {
            return value;
        }
        Self::raw_truncating_division(left, right, remainder)
    }

    fn truncating_division_literal(left: &Self, right: &Self, remainder: bool) -> Option<Self> {
        let (Self::Constant(a), Self::Constant(b)) = (left, right) else {
            return None;
        };
        if b.is_zero() {
            return None;
        }
        // Charge before arbitrary precision division.
        charge_multiply_bits(a, b);
        Some(Self::Constant(if remainder { a % b } else { a / b }))
    }

    fn raw_truncating_division(
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
        remainder: bool,
    ) -> Self {
        // Do not cancel x/x or simplify 0/x before execution's zero guard.
        if remainder {
            Self::TruncatingRemainder(left, right)
        } else {
            Self::TruncatingQuotient(left, right)
        }
    }

    pub(crate) fn multiply(left: Self, right: Self) -> Self {
        if let (Self::Constant(left), Self::Constant(right)) = (&left, &right) {
            charge_multiply_bits(left, right);
            return Self::Constant(left * right);
        }
        if left.as_const().is_some_and(Zero::is_zero) || right.as_const().is_some_and(Zero::is_zero)
        {
            return Self::Constant(BigInt::zero());
        }
        if left.as_const().is_some_and(One::is_one) {
            return right;
        }
        if right.as_const().is_some_and(One::is_one) {
            return left;
        }
        Self::Multiply(
            SharedIntegerTerm::intern(left),
            SharedIntegerTerm::intern(right),
        )
    }
}

impl From<i64> for IntegerTerm {
    fn from(value: i64) -> Self {
        Self::constant_i64(value)
    }
}

impl fmt::Display for IntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut seen = std::collections::BTreeSet::new();
        fmt_integer_term(self, formatter, &mut seen)
    }
}

fn fmt_integer_term(
    term: &IntegerTerm,
    formatter: &mut fmt::Formatter<'_>,
    seen: &mut std::collections::BTreeSet<u64>,
) -> fmt::Result {
    match term {
        IntegerTerm::Constant(value) => write!(formatter, "{value}"),
        IntegerTerm::Variable(variable) => write!(formatter, "i{}", variable.0),
        IntegerTerm::Machine(value) => write!(formatter, "machine_integer#{}", value.id()),
        IntegerTerm::Negate(value) => {
            write!(formatter, "(-")?;
            fmt_integer_shared(value, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::Add(left, right) => {
            write!(formatter, "(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, " + ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::Subtract(left, right) => {
            write!(formatter, "(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, " - ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::Multiply(left, right) => {
            write!(formatter, "(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, " * ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::TruncatingQuotient(left, right)
        | IntegerTerm::TruncatingRemainder(left, right) => {
            let name = if matches!(term, IntegerTerm::TruncatingQuotient(_, _)) {
                "truncating_quotient"
            } else {
                "truncating_remainder"
            };
            write!(formatter, "{name}(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, ", ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::PureFunctionApplication(application) => {
            let name = application.name();
            let arguments = application.arguments();
            write!(formatter, "{name}(")?;
            for (index, argument) in arguments.iter().enumerate() {
                if index != 0 {
                    write!(formatter, ", ")?;
                }
                write!(formatter, "{argument:?}")?;
            }
            write!(formatter, ")")
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            write!(formatter, "match {:?} {{", scrutinee)?;
            for arm in arms {
                write!(formatter, " {} => ", arm.variant)?;
                fmt_integer_shared(&arm.body, formatter, seen)?;
                write!(formatter, ",")?;
            }
            write!(formatter, " }}")
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            write!(formatter, "if {condition:?} {{ ")?;
            fmt_integer_shared(then_term, formatter, seen)?;
            write!(formatter, " }} else {{ ")?;
            fmt_integer_shared(else_term, formatter, seen)?;
            write!(formatter, " }}")
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            write!(formatter, "fold({index:?}; ")?;
            fmt_integer_shared(initial, formatter, seen)?;
            write!(formatter, ", i{} / i{} => ", accumulator.0, item.0)?;
            fmt_integer_shared(body, formatter, seen)?;
            write!(formatter, ")")
        }
    }
}

fn fmt_integer_shared(
    term: &SharedIntegerTerm,
    formatter: &mut fmt::Formatter<'_>,
    seen: &mut std::collections::BTreeSet<u64>,
) -> fmt::Result {
    if !seen.insert(term.id()) {
        return write!(formatter, "#{}", term.id());
    }
    fmt_integer_term(term.as_ref(), formatter, seen)
}

impl IntegerComparisonOperator {
    pub(crate) fn condition(self, left: IntegerTerm, right: IntegerTerm) -> StoredConditionTerm {
        if let (Some(a), Some(b)) = (left.as_const(), right.as_const()) {
            return StoredConditionTerm::constant(self.compare_literals(a, b));
        }
        self.written(left.into(), right.into())
    }

    /// Build a lookup key in the requested direction. A previously interned
    /// comparison can retain a different producer's written spelling.
    pub(crate) fn written_lookup(
        self,
        left: &SharedIntegerTerm,
        right: &SharedIntegerTerm,
    ) -> StoredConditionTerm {
        self.written(left.clone(), right.clone())
    }

    /// Keep the comparison spelling, including when both operands are literals.
    pub(crate) fn written(
        self,
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
    ) -> StoredConditionTerm {
        let root =
            KernelTerm::integer_comparison(self, [left.0, right.0]).expect("Integer operands");
        StoredConditionTerm::from_root(root).expect("Integer comparison")
    }
}

impl StoredConditionTerm {
    pub(crate) fn integer_comparison(
        operator: IntegerComparisonOperator,
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
    ) -> Self {
        if let [
            KernelTermNode::IntegerLiteral(a),
            KernelTermNode::IntegerLiteral(b),
        ] = [left.root().node(), right.root().node()]
        {
            return Self::constant(operator.compare_literals(a, b));
        }
        operator.written(left, right)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rebuild_mixed_application_slots_preserves_order_carriers_and_producers() {
        use ApplicationSlotRewrite as Rewrite;

        let _session = crate::kernel::VerificationSession::enter();
        let entry = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let point = entry.for_indexed_cell_read();
        let address = Address::symbolic(Variable(997560));
        let read = OldMachineTerm::read_named(point.clone(), address, LoadKind::Int32);
        let source = SharedPureApplication::intern(
            "rebuild_mixed_slots".into(),
            vec![
                PureFunctionArgument::Value(ProgramValue::Int32(read)),
                PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::index(
                    MachineIntegerType::UInt64,
                    OldMachineTerm::uint64_constant(1 << 63),
                )),
                PureFunctionArgument::Value(ProgramValue::Int32(OldMachineTerm::constant(5))),
            ],
        );
        let keep = source
            .rebuild_slots(vec![Rewrite::Keep, Rewrite::Keep, Rewrite::Keep])
            .unwrap();
        assert_eq!(keep.payload_id(), source.payload_id());
        assert!(source.rebuild_slots(vec![Rewrite::Keep]).is_none());
        assert!(
            source
                .rebuild_slots(vec![
                    Rewrite::Keep,
                    Rewrite::Keep,
                    Rewrite::BoxedMachine(KernelTerm::machine_word(MachineIntegerType::UInt32, 7)),
                ])
                .is_none()
        );
        assert!(
            source
                .rebuild_slots(vec![
                    Rewrite::Keep,
                    Rewrite::BoxedMachine(KernelTerm::machine_word(MachineIntegerType::UInt64, 7)),
                    Rewrite::Keep,
                ])
                .is_none()
        );

        let root = KernelTerm::int32_literal(7);
        let rebuilt = source
            .rebuild_slots(vec![
                Rewrite::Keep,
                Rewrite::Keep,
                Rewrite::BoxedMachine(root.clone()),
            ])
            .unwrap();
        assert_ne!(rebuilt.payload_id(), source.payload_id());
        assert_eq!(rebuilt.common_argument(2).unwrap().id(), root.id());
        let kept = source.written_machine_argument(0).unwrap();
        let copied = rebuilt.written_machine_argument(0).unwrap();
        assert_eq!(
            kept.producer_root().unwrap().id(),
            copied.producer_root().unwrap().id()
        );
        let kept_root = copied.producer_root().unwrap();
        let (selected, _, _) = MachineOperandView::Shared(&kept_root)
            .written_read_point()
            .unwrap();
        assert!(selected.written_read_key() == point.written_read_key());
        assert!(!source.has_written_scalar_argument_output(0));
        assert!(!rebuilt.has_written_scalar_argument_output(0));
        assert!(!rebuilt.has_written_scalar_argument_output(2));

        let [
            PureFunctionArgument::Value(ProgramValue::Int32(_)),
            PureFunctionArgument::SharedMachine(shared),
            PureFunctionArgument::Value(ProgramValue::Int32(word)),
        ] = rebuilt.arguments()
        else {
            panic!("kept boxed, shared, and replaced boxed arguments in order");
        };
        assert_eq!(shared.ty(), MachineIntegerType::UInt64);
        assert_eq!(word, &OldMachineTerm::constant(7));
        let native =
            SharedPureApplication::intern(rebuilt.name().into(), rebuilt.arguments().to_vec());
        assert_eq!(rebuilt.id(), native.id());
    }

    use std::collections::BTreeSet;

    /// The shared root a lowering builds for `tree`: leaves as retained
    /// operands, each operation and cast as its shared node over its children.
    fn shared_root(ty: MachineIntegerType, tree: &OldMachineTerm) -> KernelTerm {
        match tree {
            OldMachineTerm::RetainedBinary {
                format,
                op,
                left,
                right,
            } => KernelTerm::machine_binary_shared_as(
                ty,
                *format,
                *op,
                [shared_root(*format, left), shared_root(*format, right)],
            ),
            OldMachineTerm::Cast {
                spelling,
                from,
                to,
                value,
            } => KernelTerm::machine_cast_shared(*spelling, *from, *to, shared_root(*from, value)),
            leaf => KernelTerm::retained_native_machine_operand(ty, leaf),
        }
    }

    /// A machine value has one observation identity whether a producer
    /// supplies it as a boxed tree or as a shared root, so a comparison can
    /// hold the observation handle and compare operands by id.
    #[test]
    fn stored_read_guards_keep_the_native_conditional_observation() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Address::symbolic(Variable(954004)),
            LoadKind::Int32,
        );
        let zero = OldMachineTerm::constant(0);
        let native = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            format,
            CompareRelation::Equal,
            [&read, &zero],
        );
        let stored = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [&read, &zero].map(MachineOperandView::Old),
        );
        let observe = |condition| {
            IntegerTerm::from_machine(
                format,
                OldMachineTerm::If {
                    condition,
                    then_term: Box::new(OldMachineTerm::constant(1)),
                    else_term: Box::new(zero.clone()),
                },
            )
            .expect("conditional observation")
        };
        assert_eq!(observe(stored), observe(native));
    }

    #[test]
    fn typed_algebraic_argument_keys_keep_each_written_read() {
        for exact_first in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let points = [exact_first, !exact_first].map(|exact| {
                if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                }
            });
            let address = Address::symbolic(Variable(993281));
            let algebraic_type =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)])
                    .algebraic_type;
            let calls = points.each_ref().map(|point| {
                let argument = PureFunctionArgument::algebraic(AlgebraicTerm {
                    algebraic_type: algebraic_type.clone(),
                    node: AlgebraicTermNode::Constructor {
                        variant: "Arm".into(),
                        fields: vec![AlgebraicValue::Program(ProgramValue::Int32(
                            OldMachineTerm::read_named(
                                point.clone(),
                                address.clone(),
                                LoadKind::Int32,
                            ),
                        ))],
                    },
                });
                SharedPureApplication::intern("selected_read_argument".into(), vec![argument])
            });
            assert_eq!(calls[0].identity(), calls[1].identity());
            for (call, point) in calls.iter().zip(&points).rev() {
                let PureFunctionArgument::Algebraic(value) = call.argument(0) else {
                    panic!("retained constructor");
                };
                let AlgebraicTermNode::Constructor { fields, .. } = &value.node else {
                    panic!("retained constructor");
                };
                let [AlgebraicValue::Program(ProgramValue::Int32(word))] = fields.as_slice() else {
                    panic!("retained read field");
                };
                let (selected, _, _) = MachineOperandView::Old(word)
                    .written_read_point()
                    .expect("selected read");
                assert!(selected.written_read_key() == point.written_read_key());
            }
        }
    }

    #[test]
    fn float_argument_keys_distinguish_written_carriers_and_keep_each_reads_point() {
        for exact_first in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = crate::kernel::ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(997553));
            let call = |value| {
                SharedPureApplication::intern(
                    "float_argument".into(),
                    vec![PureFunctionArgument::Value(value)],
                )
            };
            let [first, second] = [exact_first, !exact_first].map(|exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                call(ProgramValue::Float32(OldMachineTerm::read_named(
                    at,
                    address.clone(),
                    LoadKind::Float32,
                )))
            });
            assert_eq!(first, second);
            let key =
                crate::kernel::execution_value::storage_keys::ScalarStorageKey::mixed_call(&first);
            assert_eq!(
                key,
                crate::kernel::execution_value::storage_keys::ScalarStorageKey::mixed_call(&second)
            );
            for application in [&first, &second] {
                let ApplicationArguments::Slots { slots, .. } = &application.0.arguments else {
                    panic!("retained slots");
                };
                let [ApplicationSlot::Scalar { producer, output }] = slots.as_slice() else {
                    panic!("one float slot");
                };
                assert!(output.get().is_none());
                assert!(matches!(
                    producer.root().expect("retained float read").node(),
                    KernelTermNode::FloatRead(_)
                ));
                assert!(!application.has_native_call_output());
            }
            for (application, exact) in [(second, !exact_first), (first, exact_first)] {
                let PureFunctionArgument::Value(ProgramValue::Float32(OldMachineTerm::MemoryLoad(
                    at,
                    _,
                    _,
                ))) = application.argument(0)
                else {
                    panic!("written float read")
                };
                assert_eq!(at.is_exact_read(), exact);
            }
            let literal = OldMachineTerm::uint32_constant(0x7fc0_0001);
            let a = call(ProgramValue::Float32(literal.clone()));
            for other in [
                ProgramValue::Float32(OldMachineTerm::uint32_constant(0x7fc0_0002)),
                ProgramValue::Float32(OldMachineTerm::constant(0x7fc0_0001)),
                ProgramValue::Float64(literal),
            ] {
                assert_ne!(a, call(other));
            }
        }
    }

    #[test]
    fn descriptor_only_machine_call_lends_the_selected_slot_before_native_output() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let address = Address::symbolic(Variable(998855));
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let pointer = Pointer::new(address.clone(), ProgramType::Int32Pointer)
            .with_declared_object_class(Some(class.clone()));
        let arguments = vec![
            PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
                MachineIntegerType::UInt16,
                OldMachineTerm::read_named(point.clone(), address.clone(), LoadKind::UInt16),
            )),
            PureFunctionArgument::ArrayRef {
                point: Some(point.clone()),
                pointer: ProgramValue::Pointer(pointer),
                element_type: ProgramType::Int32,
            },
        ];
        let application = SharedPureApplication::intern("selected_array".into(), arguments);
        let root =
            KernelTermImport::default().machine_call(MachineIntegerType::UInt64, &application);
        let exports = KernelTermExport::machine_export_count();
        assert!(MachineOperandView::Shared(&root).root_width().is_none());
        let call = root.captured_machine_application().unwrap();
        assert_eq!(call.name(), "selected_array");
        assert_eq!(call.arity(), 2);
        let Some(ApplicationArgumentView::Descriptor(argument)) = call.argument_slot(1) else {
            panic!("borrowed array slot");
        };
        assert!(std::ptr::eq(argument, application.argument(1)));
        let PureFunctionArgument::ArrayRef {
            point: Some(at),
            pointer: ProgramValue::Pointer(pointer),
            element_type,
        } = argument
        else {
            panic!("selected array descriptor")
        };
        assert_eq!(*element_type, ProgramType::Int32);
        assert_eq!(pointer.address(), &address);
        assert_eq!(pointer.object_class(), Some(class));
        assert!(at.written_read_key() == point.written_read_key());
        let Some(ApplicationArgumentView::Descriptor(PureFunctionArgument::SharedMachine(word))) =
            call.argument_slot(0)
        else {
            panic!("selected machine descriptor")
        };
        assert_eq!(word.ty(), MachineIntegerType::UInt16);
        let (read, cell, kind) = word.operand_view().written_read_point().unwrap();
        assert!(read.written_read_key() == point.written_read_key());
        assert_eq!((cell, kind), (address, LoadKind::UInt16));
        assert!(!call.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let written = root.machine_conversion_leaf().unwrap();
        assert!(std::ptr::eq(written, call.native_call()));
        let OldMachineTerm::ClickFunctionApplication { name, arguments } = written else {
            panic!("explicit whole-call output")
        };
        assert_eq!(name, call.name());
        assert_eq!(arguments.as_slice(), call.arguments());

        let observation =
            SharedMachineIntegerTerm::intern(MachineIntegerType::UInt64, written.clone());
        let observed_call = observation.captured_machine_application().unwrap();
        assert_eq!(observed_call.name(), call.name());
        assert_eq!(observed_call.argument(1), argument);
        let observed_call = observed_call.clone();
        let integer: SharedIntegerTerm = IntegerTerm::Machine(observation).into();
        let observed_root = &integer.root().children()[0];
        let operand = MachineOperandView::Shared(observed_root);
        assert!(operand.written_leaf().is_none());
        assert!(operand.word_call().is_none());
        assert!(operand.conditional_view().is_none());
        assert!(operand.integer_address_parts().is_none());
        assert!(operand.counted_application().is_none());
        assert!(operand.written_read_point().is_none());
        assert!(operand.read_point().is_none());
        assert!(observed_root.machine_literal().is_none());
        assert!(!observed_call.has_native_call_output());
    }

    #[test]
    fn equal_array_slot_keys_keep_each_calls_read_selection() {
        for first_exact in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
            let point = state.program_point();
            let pointer = ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(998854)),
                ProgramType::Int32Pointer,
            ));
            let make = |exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let argument = PureFunctionArgument::ArrayRef {
                    point: Some(at),
                    pointer: pointer.clone(),
                    element_type: ProgramType::Int32,
                };
                let application =
                    SharedPureApplication::intern("selected_read".into(), vec![argument]);
                let slot = application.common_argument(0).unwrap();
                let root = KernelTermImport::for_exact_field_inputs()
                    .machine_call(MachineIntegerType::Int32, &application);
                let branch = state
                    .clone()
                    .with_retained_local("result", crate::kernel::ExecutionValue::Shared(root));
                let observation = SharedMachineIntegerTerm::intern(
                    MachineIntegerType::Int32,
                    application.native_call().clone(),
                );
                (application, slot, branch, observation)
            };
            let first = make(first_exact);
            let second = make(!first_exact);
            assert_eq!(first.0, second.0);
            assert_ne!(first.1, second.1);
            assert_eq!(first.3, second.3);
            assert_eq!(
                KernelTerm::observe_pointer_argument(&first.1),
                KernelTerm::observe_pointer_argument(&second.1)
            );
            for ((application, slot, branch, observation), exact) in
                [(first, first_exact), (second, !first_exact)]
            {
                let raised = branch.locals.get("result").unwrap().clone().into_native();
                let ProgramValue::Int32(OldMachineTerm::ClickFunctionApplication {
                    arguments, ..
                }) = raised
                else {
                    panic!("machine call")
                };
                let MachineIntegerOperand::Application { producer, .. } = &observation.0.operand
                else {
                    panic!("stored call observation");
                };
                assert!(std::ptr::eq(observation.value(), producer.native_call()));
                for argument in [
                    producer.argument(0),
                    &arguments[0],
                    application.argument(0),
                    &KernelTermExport::default().argument(&slot).unwrap(),
                ] {
                    let PureFunctionArgument::ArrayRef {
                        point: Some(at), ..
                    } = argument
                    else {
                        panic!("array argument")
                    };
                    assert_eq!(at.is_exact_read(), exact);
                }
            }
        }
    }

    #[test]
    fn equal_integer_address_observations_keep_their_selected_class() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Int, CScalarClass::Char],
            [CScalarClass::Char, CScalarClass::Int],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let address = Address::symbolic(Variable(998942));
            let [first, second] = classes.map(|class| {
                SharedMachineIntegerTerm::intern(
                    MachineIntegerType::UInt64,
                    OldMachineTerm::IntegerAddress(
                        Box::new(address.clone()),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    ),
                )
            });
            assert_eq!(first.id(), second.id());
            for (selected, class) in [(&second, classes[1]), (&first, classes[0])] {
                let ty = Some(CAccessClass::Scalar(class));
                let exports = KernelTermExport::machine_export_count();
                let root = selected.written_root().expect("selected address");
                let integer = SharedIntegerTerm::intern(IntegerTerm::Machine(selected.clone()));
                let Some(IntegerTerm::Machine(recovered)) = integer.root().integer_native_compat()
                else {
                    panic!("retained observation");
                };
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(selected.retained_written_operand().is_none());
                assert!(recovered.retained_written_operand().is_none());
                assert_eq!(recovered.id(), selected.id());
                let word = KernelTermExport::machine(root).unwrap();
                let indexed = SharedMachineIntegerTerm::index(selected.ty(), word.clone());
                assert_eq!(indexed.id(), selected.id());
                for written in [&word, selected.value(), recovered.value(), indexed.value()] {
                    let OldMachineTerm::IntegerAddress(pointer, class) = written else {
                        panic!("written address");
                    };
                    assert_eq!(pointer.as_ref(), &address);
                    assert_eq!(class.class(), ty);
                }
            }
        }
    }

    #[test]
    fn equal_opaque_indices_keep_their_own_written_declaration() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        for classes in [
            [CScalarClass::Int, CScalarClass::Char],
            [CScalarClass::Char, CScalarClass::Int],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let address = Address::symbolic(Variable(997561));
            let terms = classes.map(|class| {
                SharedMachineIntegerTerm::index(
                    MachineIntegerType::UInt64,
                    OldMachineTerm::IntegerAddress(
                        Box::new(address.clone()),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    ),
                )
            });
            assert_eq!(terms[0].id(), terms[1].id());
            for i in [1, 0] {
                let MachineIntegerOperand::ExactWritten { value, .. } = &terms[i].0.operand else {
                    panic!("retained address index");
                };
                let WrittenWordSlot::Address(_, _, output) = value.as_ref() else {
                    panic!("retained address");
                };
                assert!(output.get().is_none());
                let Some(OldMachineTerm::IntegerAddress(selected, declaration)) =
                    terms[i].retained_written_operand()
                else {
                    panic!("written address");
                };
                assert_eq!(selected.as_ref(), &address);
                assert_eq!(declaration.class(), Some(CAccessClass::Scalar(classes[i])));
            }
        }
    }

    #[test]
    fn count_observations_share_lookup_and_keep_the_selected_slice() {
        for first_exact in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = crate::kernel::ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let pointer = ProgramValue::Pointer(Pointer::new(
                crate::kernel::Address::symbolic(Variable(994315)),
                ProgramType::Int32Pointer,
            ));
            let make = |exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let application = SharedPureApplication::intern(
                    "selected_count".into(),
                    vec![PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: pointer.clone(),
                        element_type: ProgramType::Int32,
                    }],
                );
                let ty = MachineIntegerType::UInt64;
                let typed = SharedMachineIntegerTerm::observe_shared(
                    ty,
                    KernelTerm::application_count(&application),
                )
                .unwrap();
                let memory = crate::kernel::StoredMemoryValue::from(ProgramValue::UInt64(
                    OldMachineTerm::PureApplicationCount(application.clone()),
                ));
                let stored = SharedMachineIntegerTerm::intern(
                    ty,
                    OldMachineTerm::PureApplicationCount(application),
                );
                assert_eq!(typed, stored);
                assert!(!stored.has_boxed_operand());
                (stored, memory)
            };
            let first = make(first_exact);
            let second = make(!first_exact);
            assert_eq!(first, second);
            for ((stored, memory), exact) in [(second, !first_exact), (first, first_exact)] {
                let application = stored.operand_view().counted_application().unwrap();
                let PureFunctionArgument::ArrayRef {
                    point: Some(at), ..
                } = application.argument(0)
                else {
                    panic!("counted slice")
                };
                assert_eq!(at.is_exact_read(), exact);
                let OldMachineTerm::PureApplicationCount(written) = stored.value() else {
                    panic!("written count")
                };
                assert_eq!(written.payload_id(), application.payload_id());
                let value = memory.into_value();
                let root = value.shared().expect("typed count in memory");
                let count = MachineOperandView::Shared(root)
                    .counted_application()
                    .unwrap();
                assert_eq!(count.payload_id(), application.payload_id());
            }
        }
    }

    #[test]
    fn boxed_and_shared_producers_get_one_observation_identity() {
        use MachineBinaryOp as O;
        use MachineIntegerType as Ty;
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |id| OldMachineTerm::var(Variable(id));
        let binary =
            |format, op, left, right| OldMachineTerm::written_binary(format, op, left, right);
        let cases = [
            (Ty::Int64, variable(954000)),
            (
                Ty::Int64,
                binary(
                    Ty::Int64,
                    O::Add,
                    variable(954000),
                    OldMachineTerm::int64_constant(1),
                ),
            ),
            (
                Ty::Int64,
                binary(
                    Ty::Int64,
                    O::Subtract,
                    binary(
                        Ty::Int64,
                        O::Multiply,
                        binary(Ty::Int64, O::Add, variable(954000), variable(954001)),
                        OldMachineTerm::int64_constant(3),
                    ),
                    variable(954002),
                ),
            ),
            (
                Ty::Int64,
                binary(
                    Ty::Int64,
                    O::Add,
                    OldMachineTerm::int64_from_32(variable(954003)),
                    variable(954000),
                ),
            ),
            (
                Ty::UInt64,
                binary(
                    Ty::UInt64,
                    O::Add,
                    OldMachineTerm::opaque_conversion("observed_leaf", variable(954004)),
                    OldMachineTerm::uint64_constant(1),
                ),
            ),
            (
                Ty::UInt32,
                binary(
                    Ty::Int32,
                    O::Add,
                    variable(954005),
                    OldMachineTerm::constant(1),
                ),
            ),
        ];
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("cells", 16),
        );
        let read = OldMachineTerm::read_named(
            crate::kernel::ProgramPoint::at(&memory),
            Box::new(Address::new(
                crate::kernel::AddressBase::Concrete("cells".into()),
                AddressOffset::constant(4),
            )),
            crate::kernel::LoadKind::Int32,
        );
        let reads = [
            (Ty::Int32, read.clone()),
            (
                Ty::Int32,
                binary(Ty::Int32, O::Subtract, read, OldMachineTerm::constant(1)),
            ),
        ];
        for (ty, tree) in cases.into_iter().chain(reads) {
            let boxed = SharedMachineIntegerTerm::intern(ty, tree.clone());
            let shared = SharedMachineIntegerTerm::observe_shared(ty, shared_root(ty, &tree))
                .expect("shared observation");
            assert_eq!(boxed.id(), shared.id(), "{ty:?} {tree:?}");
            assert_eq!(
                SharedMachineIntegerTerm::intern(ty, tree.clone()).id(),
                boxed.id(),
                "{ty:?} {tree:?}"
            );
        }
    }

    #[test]
    fn boxed_observation_imports_are_session_local_and_released_on_reset() {
        let value = OldMachineTerm::written_binary(
            MachineIntegerType::Int64,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(953000)),
            OldMachineTerm::int64_constant(1),
        );
        let mut costs = Vec::new();
        let mut previous = Weak::<SharedMachineIntegerNode>::new();
        for _ in 0..3 {
            let _session = crate::kernel::VerificationSession::enter();
            assert!(previous.upgrade().is_none());
            let (observation, work) = crate::instrumentation::measure_deterministic_work(|| {
                SharedMachineIntegerTerm::intern(MachineIntegerType::Int64, value.clone())
            });
            assert_eq!(observation.value(), &value);
            let id = observation.id();
            previous = Arc::downgrade(&observation.0);
            drop(observation);
            // Dropping a caller must not make later imports in this session
            // depend on the weak interner's cleanup order.
            assert!(previous.upgrade().is_some());
            assert_eq!(
                SharedMachineIntegerTerm::intern(MachineIntegerType::Int64, value.clone()).id(),
                id
            );
            costs.push(work);
        }
        assert!(costs[0] > 0);
        assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
        clear_machine_observation_memo();
        assert!(previous.upgrade().is_none());
    }

    fn shared_node_count(root: &SharedIntegerTerm) -> usize {
        let mut pending = vec![root.clone()];
        let mut seen = BTreeSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node.id()) {
                continue;
            }
            match node.as_ref() {
                IntegerTerm::Constant(_)
                | IntegerTerm::Variable(_)
                | IntegerTerm::Machine(_)
                | IntegerTerm::PureFunctionApplication { .. }
                | IntegerTerm::AlgebraicMatch { .. } => {}
                IntegerTerm::If {
                    then_term,
                    else_term,
                    ..
                } => {
                    pending.push(then_term.clone());
                    pending.push(else_term.clone());
                }
                IntegerTerm::Negate(value) => pending.push(value.clone()),
                crate::kernel::binary_integer_term!(left, right) => {
                    pending.push(left.clone());
                    pending.push(right.clone());
                }
                IntegerTerm::RangeFold {
                    index,
                    initial,
                    body,
                    ..
                } => {
                    if let IntegerRangeFoldIndex::Integer { start, end } = index {
                        pending.push(start.clone());
                        pending.push(end.clone());
                    }
                    pending.push(initial.clone());
                    pending.push(body.clone());
                }
            }
        }
        seen.len()
    }

    #[test]
    fn opaque_application_alias_chain_stays_shallow() {
        for depth in [8usize, 16, 32, 64] {
            let mut value = IntegerTerm::var(Variable(1));
            for _ in 0..depth {
                let argument = PureFunctionArgument::Integer(value.clone().into());
                value = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                    "successor".to_string(),
                    vec![argument],
                ));
            }
            assert!(shared_node_count(&value.into()) <= depth + 1);
        }
    }

    #[test]
    fn application_cleanup_revisits_live_entries_and_releases_dead_arguments() {
        let mut interner = PureApplicationInterner {
            buckets: HashMap::new(),
            cleanup: VecDeque::new(),
            next_id: 0,
        };
        let child: SharedIntegerTerm = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(790_100)),
            then_term: IntegerTerm::constant_i64(31).into(),
            else_term: IntegerTerm::constant_i64(32).into(),
        }
        .into();
        let weak_child = child.downgrade();
        let parent = interner.intern("parent".into(), vec![PureFunctionArgument::Integer(child)]);
        let parent_id = parent.id();
        for _ in 0..16 {
            interner.intern("noise".into(), vec![]);
        }
        assert_eq!(
            interner
                .intern("parent".into(), parent.arguments().to_vec())
                .id(),
            parent_id
        );
        assert!(weak_child.upgrade().is_some());
        drop(parent);
        for _ in 0..16 {
            interner.intern("noise".into(), vec![]);
        }
        assert!(
            weak_child.upgrade().is_none(),
            "dead application key retained its argument DAG"
        );
        assert!(interner.intern("later".into(), vec![]).id() > parent_id);
    }

    #[test]
    fn integer_function_aliases_keep_shallow_application_identity() {
        for depth in [8usize, 16, 32, 64] {
            let mut value: SharedIntegerTerm = IntegerTerm::var(Variable(71_000)).into();
            for _ in 0..depth {
                let application = SharedPureApplication::intern(
                    "successor".to_string(),
                    vec![PureFunctionArgument::Integer(value.clone())],
                );
                value = IntegerTerm::PureFunctionApplication(application).into();
            }
            let duplicate = SharedPureApplication::intern(
                "successor".to_string(),
                vec![PureFunctionArgument::Integer(value.clone())],
            );
            let duplicate_again = SharedPureApplication::intern(
                "successor".to_string(),
                vec![PureFunctionArgument::Integer(value)],
            );
            assert_eq!(duplicate.id(), duplicate_again.id(), "depth {depth}");
        }
    }

    #[test]
    fn doubling_chain_interns_each_logical_level_once() {
        for depth in [8, 16, 32, 64] {
            let mut term = IntegerTerm::var(Variable(20_000));
            for _ in 0..depth {
                term = IntegerTerm::add(term.clone(), term.clone());
            }
            let shared = SharedIntegerTerm::from(term);
            assert_eq!(shared_node_count(&shared), depth + 1);
            assert_eq!(
                shared.id(),
                SharedIntegerTerm::from(shared.as_ref().clone()).id()
            );
        }
    }

    #[test]
    fn range_fold_checked_empty_and_step_laws_do_not_unroll_ranges() {
        let accumulator = Variable(30_000);
        let item = Variable(30_001);
        let body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let initial = IntegerTerm::constant_i64(4);
        for index in [
            IntegerRangeFoldIndex::Int32 {
                start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(3)),
                end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(3)),
            },
            IntegerRangeFoldIndex::Integer {
                start: SharedIntegerTerm::from(IntegerTerm::constant_i64(3)),
                end: SharedIntegerTerm::from(IntegerTerm::constant_i64(3)),
            },
        ] {
            assert_eq!(
                IntegerTerm::range_fold_empty_or_step(&index, &initial, accumulator, item, &body,)
                    .unwrap(),
                Some(initial.clone())
            );
        }
        let next = IntegerRangeFoldIndex::Integer {
            start: SharedIntegerTerm::from(IntegerTerm::constant_i64(3)),
            end: SharedIntegerTerm::from(IntegerTerm::constant_i64(4)),
        };
        assert_eq!(
            IntegerTerm::range_fold_empty_or_step(&next, &initial, accumulator, item, &body)
                .unwrap(),
            Some(IntegerTerm::Add(
                IntegerTerm::constant_i64(4).into(),
                IntegerTerm::constant_i64(3).into(),
            ))
        );
        let reversed = IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(4)),
            end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(3)),
        };
        assert_eq!(
            IntegerTerm::range_fold_empty_or_step(&reversed, &initial, accumulator, item, &body,)
                .unwrap(),
            Some(initial)
        );
    }

    #[test]
    fn range_fold_rejects_duplicate_integer_binders_for_checked_steps() {
        let binder = Variable(30_010);
        let index = IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant_i64(0).into(),
            end: IntegerTerm::constant_i64(1).into(),
        };
        let initial = IntegerTerm::constant_i64(0);
        let body = IntegerTerm::var(binder);
        assert_eq!(
            IntegerTerm::range_fold_empty_or_step(&index, &initial, binder, binder, &body),
            Err(crate::kernel::reasoning::IntegerPureSubstitutionError::UnsupportedCarrier)
        );
        assert!(
            crate::kernel::prove_integer_range_fold_append(index, initial, binder, binder, body,)
                .is_none()
        );
    }

    #[test]
    fn range_fold_theorem_laws_keep_exact_guards_and_fold_shapes() {
        let index = IntegerRangeFoldIndex::Integer {
            start: SharedIntegerTerm::from(IntegerTerm::constant_i64(-1)),
            end: SharedIntegerTerm::from(IntegerTerm::constant_i64(7)),
        };
        let body = IntegerTerm::var(Variable(31_000));
        let empty = crate::kernel::prove_integer_range_fold_empty(
            index.clone(),
            IntegerTerm::constant_i64(9),
            Variable(31_000),
            Variable(31_001),
            body.clone(),
        );
        let Proposition::Implies(_, conclusion) = empty.proposition() else {
            unreachable!()
        };
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert!(matches!(left.as_ref(), IntegerTerm::RangeFold { .. }));
        assert!(right.as_const().is_some_and(|value| value == &9.into()));
        let append = crate::kernel::prove_integer_range_fold_append(
            index,
            IntegerTerm::constant_i64(9),
            Variable(31_000),
            Variable(31_001),
            body,
        )
        .expect("well-formed Integer append law");
        let Proposition::Implies(guard, conclusion) = append.proposition() else {
            unreachable!()
        };
        assert!(matches!(guard.as_ref(), Proposition::ConditionIs(_, true)));
        let Some((IntegerComparisonOperator::Equal, [left, _], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        let IntegerTerm::RangeFold { initial, .. } = left.as_ref() else {
            unreachable!()
        };
        assert!(initial.as_const().is_some_and(|value| value == &9.into()));
    }

    #[test]
    fn range_fold_over_equal_terms_carries_the_defining_equations_as_premises() {
        let accumulator = Variable(31_100);
        let item = Variable(31_101);
        let start = Variable(31_102);
        let end = Variable(31_103);
        let index = IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(start)),
            end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(end)),
        };
        let initial = IntegerTerm::constant_i64(0);
        let body = IntegerTerm::var(accumulator);
        let whole = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
            "counted".to_string(),
            vec![
                crate::kernel::PureFunctionArgument::Value(ProgramValue::Int32(
                    OldMachineTerm::var(start),
                )),
                crate::kernel::PureFunctionArgument::Value(ProgramValue::Int32(
                    OldMachineTerm::var(end),
                )),
            ],
        ));

        // The empty form carries `whole == fold` beside the ordering guard,
        // and concludes over `whole`, not over the fold.
        let empty = crate::kernel::prove_integer_range_fold_over_equal_terms(
            index.clone(),
            initial.clone(),
            accumulator,
            item,
            body.clone(),
            whole.clone(),
            None,
        )
        .expect("the empty form is always statable");
        let Proposition::Implies(guard, conclusion) = empty.proposition() else {
            unreachable!()
        };
        let Proposition::And(defining, ordering) = guard.as_ref() else {
            unreachable!("the empty form carries the defining equation beside its guard")
        };
        assert!(matches!(
            defining.as_ref().written_integer_comparison().as_ref(),
            Some((crate::kernel::IntegerComparisonOperator::Equal, _, true))
        ));
        assert!(
            matches!(&ordering.as_ref(), condition_source_0 @ Proposition::ConditionIs(
                _,
                true
            ) if matches!(condition_source_0.written_machine_comparison(), Some((MachineIntegerType::Int32, CompareRelation::LessEqual, [_, _], _))))
        );
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(left.as_ref(), &whole);
        assert!(right.as_const().is_some_and(|value| value == &0.into()));

        // The append form is stated at the predecessor endpoint and restates
        // the shorter fold as the same application one endpoint lower.
        let prior = crate::kernel::integer_range_fold_predecessor_application(&whole, 1)
            .expect("the end argument is an int32 value");
        let append = crate::kernel::prove_integer_range_fold_over_equal_terms(
            index,
            initial,
            accumulator,
            item,
            body,
            whole.clone(),
            Some(prior.clone()),
        )
        .expect("the append form is statable at a symbolic endpoint");
        let Proposition::Implies(guard, conclusion) = append.proposition() else {
            unreachable!()
        };
        let mut premises = Vec::new();
        fn flatten<'a>(proposition: &'a Proposition, into: &mut Vec<&'a Proposition>) {
            match proposition {
                Proposition::And(left, right) => {
                    flatten(left, into);
                    flatten(right, into);
                }
                proposition => into.push(proposition),
            }
        }
        flatten(guard, &mut premises);
        let defining = premises
            .iter()
            .filter(|premise| {
                matches!(
                    premise.written_integer_comparison().as_ref(),
                    Some((crate::kernel::IntegerComparisonOperator::Equal, _, true))
                )
            })
            .count();
        assert_eq!(defining, 2, "both defining equations must be premises");
        assert!(premises.iter().any(|premise| matches!(premise.written_integer_comparison().as_ref(), Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) if (left.as_ref() == &prior))));
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(left.as_ref(), &whole);
        // The right-hand side is the body stepped over the predecessor
        // application, so it mentions `prior` and never the shorter fold.
        assert_eq!(right.as_ref(), &prior);
    }

    #[test]
    fn integer_term_substitution_reaches_the_arithmetic_spine_only() {
        let application = SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(
            SharedPureApplication::intern("counted".to_string(), Vec::new()),
        ));
        let replacement = SharedIntegerTerm::from(IntegerTerm::constant_i64(7));
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(
                SharedIntegerTerm::from(IntegerTerm::constant_i64(0)),
                SharedIntegerTerm::from(IntegerTerm::Add(
                    application.clone(),
                    SharedIntegerTerm::from(IntegerTerm::constant_i64(1)),
                )),
            ),
            true,
        );
        let rewritten = crate::kernel::substitute_integer_term_in_proposition(
            &goal,
            &application,
            &replacement,
        )
        .expect("the application occurs on the arithmetic spine");
        let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [_, right], true)) =
            &rewritten.written_integer_comparison()
        else {
            unreachable!()
        };
        let IntegerTerm::Add(left, _) = right.as_ref() else {
            unreachable!()
        };
        assert_eq!(left, &replacement);
        // A term the walk never reaches leaves the proposition unchanged, and
        // an absent term reports no rewrite rather than a silent copy.
        let absent = SharedIntegerTerm::from(IntegerTerm::constant_i64(42));
        assert!(
            crate::kernel::substitute_integer_term_in_proposition(&goal, &absent, &replacement)
                .is_none()
        );
    }

    #[test]
    fn range_fold_append_theorem_evaluates_both_sides_for_both_carriers() {
        fn eval_bits(term: &OldMachineTerm, bits: &BTreeMap<Variable, i64>) -> i64 {
            match term {
                literal_word if let Some(value) = &literal_word.written_word32_bits() => {
                    constant_u32(*value) as i32 as i64
                }
                OldMachineTerm::RetainedVariable(variable) => {
                    let variable = variable.variable();
                    bits[variable]
                }
                binary_term!(Int32, Add, left, right) => {
                    eval_bits(left, bits) + eval_bits(right, bits)
                }
                _ => panic!("test evaluator only needs signed constants, variables, and add"),
            }
        }
        fn eval_integer(
            term: &IntegerTerm,
            integers: &mut BTreeMap<Variable, BigInt>,
            bits: &mut BTreeMap<Variable, i64>,
        ) -> BigInt {
            match term {
                IntegerTerm::Constant(value) => value.clone(),
                IntegerTerm::Variable(variable) => integers[variable].clone(),
                IntegerTerm::Machine(machine) => BigInt::from(eval_bits(machine.value(), bits)),
                IntegerTerm::Add(left, right) => {
                    eval_integer(left, integers, bits) + eval_integer(right, integers, bits)
                }
                IntegerTerm::Subtract(left, right) => {
                    eval_integer(left, integers, bits) - eval_integer(right, integers, bits)
                }
                IntegerTerm::Multiply(left, right) => {
                    eval_integer(left, integers, bits) * eval_integer(right, integers, bits)
                }
                IntegerTerm::TruncatingQuotient(left, right) => {
                    eval_integer(left, integers, bits) / eval_integer(right, integers, bits)
                }
                IntegerTerm::TruncatingRemainder(left, right) => {
                    eval_integer(left, integers, bits) % eval_integer(right, integers, bits)
                }
                IntegerTerm::Negate(value) => -eval_integer(value, integers, bits),
                IntegerTerm::PureFunctionApplication(_) => {
                    unreachable!("the range-fold law test evaluator has no pure-function model")
                }
                IntegerTerm::AlgebraicMatch { .. } => {
                    unreachable!("the range-fold law test evaluator has no match model")
                }
                IntegerTerm::If { .. } => {
                    unreachable!("the range-fold law test evaluator has no condition model")
                }
                IntegerTerm::RangeFold {
                    index,
                    initial,
                    accumulator,
                    item,
                    body,
                } => {
                    let (start, end) = match index {
                        IntegerRangeFoldIndex::Int32 { start, end } => (
                            BigInt::from(eval_bits(start.value(), bits)),
                            BigInt::from(eval_bits(end.value(), bits)),
                        ),
                        IntegerRangeFoldIndex::UInt64 { .. } => {
                            unreachable!("the range-fold law test evaluator has no uint64 model")
                        }
                        IntegerRangeFoldIndex::Integer { start, end } => (
                            eval_integer(start, integers, bits),
                            eval_integer(end, integers, bits),
                        ),
                    };
                    let mut value = eval_integer(initial, integers, bits);
                    let mut current = start;
                    while current < end {
                        let old_accumulator = integers.insert(*accumulator, value.clone());
                        let old_integer_item =
                            if matches!(index, IntegerRangeFoldIndex::Integer { .. }) {
                                Some(integers.insert(*item, current.clone()))
                            } else {
                                None
                            };
                        let old_bit_item = if matches!(index, IntegerRangeFoldIndex::Int32 { .. }) {
                            Some(bits.insert(*item, current.to_i64().unwrap()))
                        } else {
                            None
                        };
                        let next = eval_integer(body, integers, bits);
                        value = next;
                        if let Some(previous) = old_accumulator {
                            integers.insert(*accumulator, previous);
                        } else {
                            integers.remove(accumulator);
                        }
                        if let Some(previous) = old_integer_item {
                            if let Some(previous) = previous {
                                integers.insert(*item, previous);
                            } else {
                                integers.remove(item);
                            }
                        }
                        if let Some(previous) = old_bit_item.flatten() {
                            bits.insert(*item, previous);
                        } else if old_bit_item.is_some() {
                            bits.remove(item);
                        }
                        current += 1;
                    }
                    value
                }
            }
        }
        let accumulator = Variable(32_000);
        let item = Variable(32_001);
        for start in [-2_i64, 0, 2] {
            let end = start + 2;
            let index = IntegerRangeFoldIndex::Int32 {
                start: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(
                    start as i32 as u32,
                )),
                end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(
                    end as i32 as u32,
                )),
            };
            let body = IntegerTerm::add(
                IntegerTerm::var(accumulator),
                IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                    MachineIntegerType::Int32,
                    OldMachineTerm::var(item),
                )),
            );
            let theorem = crate::kernel::prove_integer_range_fold_append(
                index,
                IntegerTerm::constant_i64(7),
                accumulator,
                item,
                body,
            )
            .unwrap();
            let Proposition::Implies(_, conclusion) = theorem.proposition() else {
                unreachable!()
            };
            let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
                conclusion.written_integer_comparison()
            else {
                unreachable!()
            };
            assert_eq!(
                eval_integer(&left, &mut BTreeMap::new(), &mut BTreeMap::new()),
                eval_integer(&right, &mut BTreeMap::new(), &mut BTreeMap::new())
            );
        }
        let huge: BigInt = BigInt::from(1_u64) << 100;
        let index = IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant(huge.clone()).into(),
            end: IntegerTerm::constant(huge + 2).into(),
        };
        let body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let theorem = crate::kernel::prove_integer_range_fold_append(
            index,
            IntegerTerm::constant_i64(7),
            accumulator,
            item,
            body,
        )
        .unwrap();
        let Proposition::Implies(_, conclusion) = theorem.proposition() else {
            unreachable!()
        };
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(
            eval_integer(&left, &mut BTreeMap::new(), &mut BTreeMap::new()),
            eval_integer(&right, &mut BTreeMap::new(), &mut BTreeMap::new())
        );
    }

    #[test]
    fn range_fold_append_keeps_outer_initial_when_item_identity_is_shared() {
        let item = Variable(41_001);
        let accumulator = Variable(41_002);
        let index = IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant_i64(0).into(),
            end: IntegerTerm::constant_i64(2).into(),
        };
        let body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let theorem = crate::kernel::prove_integer_range_fold_append(
            index,
            IntegerTerm::var(item),
            accumulator,
            item,
            body,
        )
        .expect("the concrete two-step range has an append theorem");
        let Proposition::Implies(_, conclusion) = theorem.proposition() else {
            unreachable!()
        };
        let Some((IntegerComparisonOperator::Equal, [left, _], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        let IntegerTerm::RangeFold { initial, .. } = left.as_ref() else {
            unreachable!()
        };
        assert_eq!(initial.as_ref(), &IntegerTerm::var(item));
    }

    #[test]
    fn range_fold_keeps_shared_bodies_across_nested_depths() {
        for depth in [8, 16, 32, 64] {
            let shared_body = IntegerTerm::add(
                IntegerTerm::var(Variable(9)),
                IntegerTerm::var(Variable(10)),
            );
            let mut term = IntegerTerm::range_fold(
                IntegerRangeFoldIndex::Integer {
                    start: IntegerTerm::constant_i64(0).into(),
                    end: IntegerTerm::var(Variable(8)).into(),
                },
                IntegerTerm::constant_i64(0),
                Variable(9),
                Variable(10),
                shared_body,
            );
            for _ in 1..depth {
                term = IntegerTerm::range_fold(
                    IntegerRangeFoldIndex::Integer {
                        start: IntegerTerm::constant_i64(0).into(),
                        end: IntegerTerm::var(Variable(8)).into(),
                    },
                    term.clone(),
                    Variable(9),
                    Variable(10),
                    term,
                );
            }
            let shared = SharedIntegerTerm::from(term);
            assert_eq!(
                shared.id(),
                SharedIntegerTerm::from(shared.as_ref().clone()).id()
            );
        }
    }

    #[test]
    fn typed_machine_observations_are_canonical_but_signedness_is_distinct() {
        let value = OldMachineTerm::var(Variable(77));
        let signed = SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, value.clone());
        let signed_again =
            SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, value.clone());
        let unsigned = SharedMachineIntegerTerm::intern(MachineIntegerType::UInt32, value);
        assert_eq!(signed.id(), signed_again.id());
        assert_ne!(signed.id(), unsigned.id());
        assert_eq!(signed.ty(), MachineIntegerType::Int32);
        assert_eq!(signed.value(), signed_again.value());
    }

    /// Interned identities are allocation counters, so a term's id depends on
    /// what the process interned before it. Its hash must not: `Load`'s order
    /// and slot hash addresses whose offsets hold these terms, and a verdict
    /// that changed with an earlier file's work was traced to that hash.
    #[test]
    fn interned_term_hashes_do_not_depend_on_earlier_allocations() {
        fn hash_of(value: &impl Hash) -> u64 {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut hasher);
            hasher.finish()
        }
        let build = || {
            let index = OldMachineTerm::add(
                OldMachineTerm::var(Variable(912_001)),
                OldMachineTerm::constant(3),
            );
            let call = SharedPureApplication::intern(
                "stable_hash_call".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Int32(
                    OldMachineTerm::var(Variable(912_002)),
                ))],
            );
            let observed = SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int32,
                OldMachineTerm::ClickFunctionApplication {
                    name: "stable_hash_call".into(),
                    arguments: vec![PureFunctionArgument::Value(ProgramValue::Int32(
                        OldMachineTerm::var(Variable(912_002)),
                    ))],
                },
            );
            let index = SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, index);
            let root = index.shared_operand().cloned();
            (index, call, observed, root)
        };
        let hashes = |terms: &(
            SharedMachineIntegerTerm,
            SharedPureApplication,
            SharedMachineIntegerTerm,
            Option<KernelTerm>,
        )| {
            (
                hash_of(&terms.0),
                hash_of(&terms.1),
                hash_of(&terms.2),
                terms.3.as_ref().map(hash_of),
            )
        };
        let first = build();
        let (first_hashes, first_ids) = (hashes(&first), (first.0.id(), first.1.id()));
        drop(first);
        clear_machine_observation_memo();
        // Unrelated work in between moves every allocation counter on.
        let unrelated: Vec<_> = (0..64)
            .map(|value| {
                (
                    SharedMachineIntegerTerm::intern(
                        MachineIntegerType::Int32,
                        OldMachineTerm::add(
                            OldMachineTerm::var(Variable(913_000 + value)),
                            OldMachineTerm::constant(1),
                        ),
                    ),
                    SharedPureApplication::intern(format!("unrelated_{value}"), Vec::new()),
                )
            })
            .collect();
        let second = build();
        assert_ne!(first_ids, (second.0.id(), second.1.id()));
        assert_eq!(first_hashes, hashes(&second));
        drop(unrelated);
    }

    #[test]
    fn range_endpoints_retain_machine_interner_identity_while_live() {
        let first = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(17));
        let first_id = first.id();
        for value in 0..32 {
            let _ = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(value));
        }
        let second = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(17));
        assert_eq!(first_id, second.id());
        assert_eq!(first.value(), second.value());
    }

    #[test]
    fn machine_conversion_preserves_width_and_signedness_for_constants() {
        assert_eq!(
            IntegerTerm::from_machine(
                MachineIntegerType::Int32,
                OldMachineTerm::constant(u32::MAX)
            )
            .and_then(|v| v.as_const().cloned()),
            Some(BigInt::from(-1))
        );
        assert_eq!(
            IntegerTerm::from_machine(
                MachineIntegerType::UInt32,
                OldMachineTerm::constant(u32::MAX)
            )
            .and_then(|v| v.as_const().cloned()),
            Some(BigInt::from(u32::MAX))
        );
        assert_eq!(
            IntegerTerm::from_machine(
                MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(u64::MAX)
            )
            .and_then(|v| v.as_const().cloned()),
            Some(BigInt::from(u64::MAX))
        );
        assert!(
            IntegerTerm::from_machine(MachineIntegerType::UInt8, OldMachineTerm::constant(256))
                .is_none()
        );
        assert!(
            IntegerTerm::from_machine(
                MachineIntegerType::Int32,
                OldMachineTerm::int64_constant(i64::MAX)
            )
            .is_none()
        );
    }

    #[test]
    fn arbitrary_precision_constants_and_exact_operations() {
        let wide = BigInt::one() << 256usize;
        let term = IntegerTerm::add(
            IntegerTerm::constant(wide.clone()),
            IntegerTerm::constant_i64(7),
        );
        assert_eq!(term.as_const(), Some(&(wide + 7)));
        assert_eq!(
            IntegerTerm::negate(IntegerTerm::constant_i64(-3)).as_const(),
            Some(&BigInt::from(3))
        );
        assert_eq!(
            IntegerTerm::multiply(IntegerTerm::constant_i64(-6), IntegerTerm::constant_i64(7))
                .as_const(),
            Some(&BigInt::from(-42))
        );
    }

    #[test]
    fn comparison_constructors_fold_only_root_constants() {
        assert_eq!(
            crate::kernel::IntegerComparisonOperator::LessThan
                .condition(IntegerTerm::constant_i64(2), IntegerTerm::constant_i64(3)),
            StoredConditionTerm::constant(true)
        );
        let x = IntegerTerm::var(Variable(17));
        let equality = IntegerComparisonOperator::Equal.condition(x.clone(), x.clone());
        let shape = crate::kernel::machine_integer::comparison::written_integer_comparison(
            equality.producer_view(),
        );
        assert_eq!(
            shape,
            Some((
                IntegerComparisonOperator::Equal,
                [x.clone().into(), x.into()]
            ))
        );
    }

    #[test]
    fn arithmetic_work_scales_with_numeric_bit_length() {
        let (_, small_work) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::add(IntegerTerm::constant_i64(1), IntegerTerm::constant_i64(2))
        });
        let wide = BigInt::one() << 1024usize;
        let (_, wide_work) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::add(
                IntegerTerm::constant(wide.clone()),
                IntegerTerm::constant(wide),
            )
        });
        assert!(wide_work > small_work * 100);
    }

    #[test]
    fn truncating_integer_nodes_fold_exactly_with_signed_remainders() {
        use num_traits::Signed;
        let values = [
            BigInt::from(i128::MIN),
            BigInt::from(i128::MAX),
            BigInt::from(u128::MAX),
            BigInt::from(-7),
            BigInt::from(7),
            BigInt::zero(),
        ];
        for a in &values {
            for b in values.iter().filter(|b| !b.is_zero()) {
                let q = IntegerTerm::truncating_quotient(
                    IntegerTerm::constant(a.clone()),
                    IntegerTerm::constant(b.clone()),
                );
                let r = IntegerTerm::truncating_remainder(
                    IntegerTerm::constant(a.clone()),
                    IntegerTerm::constant(b.clone()),
                );
                let q = q.as_const().unwrap();
                let r = r.as_const().unwrap();
                assert_eq!(a, &(q * b + r));
                assert!(r.abs() < b.abs());
                assert!(r.is_zero() || r.sign() == a.sign());
            }
        }
        assert_eq!(
            IntegerTerm::truncating_quotient(
                IntegerTerm::constant_i64(-7),
                IntegerTerm::constant_i64(3)
            )
            .as_const(),
            Some(&BigInt::from(-2))
        );
        assert_eq!(
            IntegerTerm::truncating_remainder(
                IntegerTerm::constant_i64(-7),
                IntegerTerm::constant_i64(3)
            )
            .as_const(),
            Some(&BigInt::from(-1))
        );
        // Representation arithmetic is unbounded: native MIN/-1 overflow is
        // an execution guard, not a property of the mathematical quotient.
        assert_eq!(
            IntegerTerm::truncating_quotient(
                IntegerTerm::constant(BigInt::from(i128::MIN)),
                IntegerTerm::constant_i64(-1)
            )
            .as_const(),
            Some(&(BigInt::one() << 127usize))
        );
    }

    #[test]
    fn truncating_integer_nodes_do_not_cancel_unguarded_divisors() {
        let x = IntegerTerm::var(Variable(81));
        for (a, b) in [
            (x.clone(), x.clone()),
            (IntegerTerm::constant_i64(0), x),
            (IntegerTerm::constant_i64(7), IntegerTerm::constant_i64(0)),
            (IntegerTerm::constant_i64(0), IntegerTerm::constant_i64(0)),
        ] {
            assert!(matches!(
                IntegerTerm::truncating_quotient(a.clone(), b.clone()),
                IntegerTerm::TruncatingQuotient(_, _)
            ));
            assert!(matches!(
                IntegerTerm::truncating_remainder(a, b),
                IntegerTerm::TruncatingRemainder(_, _)
            ));
        }
    }

    #[test]
    fn truncating_integer_congruence_rewrites_both_operands() {
        let x: SharedIntegerTerm = IntegerTerm::var(Variable(82)).into();
        let y: SharedIntegerTerm = IntegerTerm::var(Variable(83)).into();
        for remainder in [false, true] {
            let term = if remainder {
                IntegerTerm::TruncatingRemainder(x.clone(), y.clone())
            } else {
                IntegerTerm::TruncatingQuotient(x.clone(), y.clone())
            };
            let proposition = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(term.into(), IntegerTerm::constant_i64(99).into()),
                true,
            );
            let first = crate::kernel::substitute_integer_term_in_proposition(
                &proposition,
                &x,
                &IntegerTerm::constant_i64(-7).into(),
            )
            .unwrap();
            let rewritten = crate::kernel::substitute_integer_term_in_proposition(
                &first,
                &y,
                &IntegerTerm::constant_i64(3).into(),
            )
            .unwrap();
            let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) =
                &rewritten.written_integer_comparison()
            else {
                unreachable!()
            };
            assert_eq!(
                left.as_const(),
                Some(&BigInt::from(if remainder { -1 } else { -2 }))
            );
            let zero = crate::kernel::substitute_integer_term_in_proposition(
                &first,
                &y,
                &IntegerTerm::constant_i64(0).into(),
            )
            .unwrap();
            let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) =
                &zero.written_integer_comparison()
            else {
                unreachable!()
            };
            assert!(left.as_const().is_none(), "zero substitution stays opaque");
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/primitives/integer/tests.rs");
    }
}

#[cfg(test)]
mod explicit_input_after_lookup_tests {
    use super::*;

    /// The readings of `widen<uint8, int32>(to_uint8(k))`, of the Integer
    /// observation of it, and then of `to_uint8(k)` itself, optionally after an earlier session kept
    /// `to_uint8(k)` alive and read it first. Interned nodes outlive a
    /// session, so each node's cached reading must be its own, whichever node
    /// was read first.
    fn widened_literal_readings(
        literal: i64,
        seed_earlier_session: bool,
    ) -> (Option<IntegerTerm>, IntegerTerm, Option<IntegerTerm>) {
        let uint8 = MachineIntegerType::UInt8;
        let int32 = MachineIntegerType::Int32;
        let literal_term = || {
            KernelTerm::integer_to_machine(
                uint8,
                KernelTerm::integer_literal(BigInt::from(literal)),
            )
            .expect("Integer operand")
        };
        let direct = || {
            SharedMachineIntegerTerm::from_shared(uint8, literal_term())
                .expect("literal conversion")
        };
        let kept = seed_earlier_session.then(|| {
            let _session = crate::kernel::VerificationSession::enter();
            let kept = direct();
            assert!(kept.value_reading().is_some());
            kept
        });
        let _session = crate::kernel::VerificationSession::enter();
        let widened = SharedMachineIntegerTerm::from_shared(
            int32,
            KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                uint8,
                int32,
                literal_term(),
            ),
        )
        .expect("widening");
        let widened_reading = widened.value_reading().cloned();
        let observed_reading = SharedIntegerTerm::intern(IntegerTerm::Machine(widened))
            .read_through()
            .as_ref()
            .clone();
        let direct_reading = direct().value_reading().cloned();
        drop(kept);
        (widened_reading, observed_reading, direct_reading)
    }

    #[test]
    fn a_reading_does_not_depend_on_an_earlier_session() {
        let readings = |value| {
            let constant = IntegerTerm::constant_i64(value);
            (Some(constant.clone()), constant.clone(), Some(constant))
        };
        assert_eq!(widened_literal_readings(201, false), readings(201));
        assert_eq!(widened_literal_readings(202, true), readings(202));
    }

    #[test]
    fn compound_observation_probes_keep_their_format_and_arena() {
        let word = OldMachineTerm::PureFunctionApplication {
            name: "selected_compound_observation".into(),
            arguments: vec![OldMachineTerm::var(Variable(993279))],
        };
        let signed = MachineIntegerType::Int32;
        let unsigned = MachineIntegerType::UInt32;
        for [first, second] in [[signed, unsigned], [unsigned, signed]] {
            let _session = crate::kernel::VerificationSession::enter();
            assert!(MachineIntegerKey::indexed_native(first, &word).is_none());
            let first_observation = SharedMachineIntegerTerm::intern(first, word.clone());
            let first_key =
                MachineIntegerKey::indexed_native(first, &word).expect("admitted compound");
            assert_eq!(first_key, MachineIntegerKey::native(first, &word));
            assert!(MachineIntegerKey::indexed_native(second, &word).is_none());
            let second_observation = SharedMachineIntegerTerm::intern(second, word.clone());
            assert_ne!(first_observation, second_observation);
            assert_eq!(
                SharedMachineIntegerTerm::intern(first, word.clone()),
                first_observation
            );
        }
    }

    #[test]
    fn equal_compound_observations_raise_their_own_read_point() {
        let ty = MachineIntegerType::Int32;
        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let points = [exact_first, !exact_first].map(|exact| {
                if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                }
            });
            let address = Address::symbolic(Variable(993280));
            let observations = points.each_ref().map(|point| {
                SharedMachineIntegerTerm::intern(
                    ty,
                    OldMachineTerm::PureFunctionApplication {
                        name: "read_argument_observation".into(),
                        arguments: vec![OldMachineTerm::read_named(
                            point.clone(),
                            address.clone(),
                            LoadKind::Int32,
                        )],
                    },
                )
            });
            assert_eq!(observations[0], observations[1]);
            for (observation, point) in observations.iter().zip(&points).rev() {
                let OldMachineTerm::PureFunctionApplication { arguments, .. } = observation.value()
                else {
                    panic!("written call");
                };
                let (retained, _, _) = MachineOperandView::Old(&arguments[0])
                    .written_read_point()
                    .expect("selected argument read");
                assert!(retained.written_read_key() == point.written_read_key());
            }
        }
    }

    #[test]
    fn default_observation_output_borrows_the_existing_structural_value() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let native = OldMachineTerm::written_binary(
            ty,
            MachineBinaryOp::Multiply,
            OldMachineTerm::var(Variable(993273)),
            OldMachineTerm::var(Variable(993274)),
        );
        let observation = SharedMachineIntegerTerm::index(ty, native.clone());
        let structural = observation.structural_value();
        assert_eq!(structural, &native);
        assert!(std::ptr::eq(structural, observation.value()));
        let supplied = SharedMachineIntegerTerm::intern(ty, native);
        assert_eq!(supplied, observation);
        assert!(std::ptr::eq(structural, supplied.value()));
    }

    #[test]
    fn native_lookup_keeps_shared_storage_until_a_boxed_input_is_supplied() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let native = OldMachineTerm::written_binary(
            ty,
            MachineBinaryOp::Multiply,
            OldMachineTerm::var(Variable(993271)),
            OldMachineTerm::var(Variable(993272)),
        );
        let root = KernelTermImport::default()
            .machine_arithmetic(ty, &native)
            .unwrap();
        let observation = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let lookup = SharedMachineIntegerTerm::import_arithmetic(ty, &native).unwrap();
        assert!(lookup == observation);
        assert!(!observation.has_boxed_operand());
        let supplied = SharedMachineIntegerTerm::intern(ty, native.clone());
        assert!(supplied == observation);
        assert!(supplied.has_boxed_operand());
        assert_eq!(supplied.value(), &native);
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
    }
}
