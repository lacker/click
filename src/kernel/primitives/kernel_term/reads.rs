//! Exact read terms at the native/shared boundary. This does not choose a
//! memory version, follow an alias, or read a stored value.
use super::*;

#[derive(Clone, Debug)]
pub struct KernelMemoryRead {
    point: ProgramPoint,
    address: SharedAddress,
    observation: Option<SharedAddress>,
}
impl PartialEq for KernelMemoryRead {
    fn eq(&self, other: &Self) -> bool {
        match (&self.observation, &other.observation) {
            (None, None) => {
                // Preserve the point and declaration the producer wrote.
                self.point.written_read_key() == other.point.written_read_key()
                    && self.address == other.address
                    && self.address.atom().block_payload() == other.address.atom().block_payload()
            }
            (Some(a), Some(b)) => self.point == other.point && a == b,
            _ => false,
        }
    }
}
impl Eq for KernelMemoryRead {}
impl Hash for KernelMemoryRead {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.observation.is_some().hash(state);
        if let Some(address) = &self.observation {
            self.point.hash(state);
            address.hash(state);
        } else {
            self.point.written_read_key().hash(state);
            self.address.hash(state);
            self.address.atom().block_payload().hash(state);
        }
    }
}
impl KernelMemoryRead {
    pub(crate) fn new(point: ProgramPoint, address: SharedAddress) -> Self {
        Self {
            point,
            address,
            observation: None,
        }
    }
    pub(crate) fn at(point: impl Into<ProgramPoint>, address: &Address) -> Self {
        Self::new(point.into(), address.shared().clone())
    }

    pub(crate) fn parts(&self) -> (&ProgramPoint, &SharedAddress) {
        (&self.point, &self.address)
    }
    #[cfg_attr(test, track_caller)]
    pub(crate) fn written_read(&self, kind: LoadKind) -> WrittenMachineRead {
        WrittenMachineRead::named(
            self.point.clone(),
            Box::new(self.address.export().expect("written read address")),
            kind,
        )
    }

    /// Explicit output for callers that still return a native machine value.
    #[cfg_attr(test, track_caller)]
    pub(crate) fn written_scalar(&self, kind: LoadKind) -> OldMachineTerm {
        self.written_read(kind).into_word()
    }

    pub(crate) fn scalar_operand(&self, format: MachineIntegerType, kind: LoadKind) -> KernelTerm {
        KernelTerm::shared_scalar_read_descriptor(format, &self.point, &self.address, kind)
    }

    pub(crate) fn observe(&self, address: SharedAddress) -> Self {
        Self {
            point: self.point.clone(),
            address: self.address.clone(),
            observation: Some(address),
        }
    }
}

impl KernelTermImport {
    pub(super) fn scalar_read(
        &mut self,
        format: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Option<KernelTerm> {
        match value {
            OldMachineTerm::MemoryLoad(point, address, kind) => {
                KernelTerm::scalar_read_descriptor(format, point, address, *kind)
            }
            // Exact field carriers retain the producer's written name. A
            // registered name and its structural read have different native
            // reader scopes and must not share a selected output slot.
            OldMachineTerm::RetainedVariable(variable)
                if !self.exact_field_inputs
                    && crate::kernel::eval::is_load_variable(variable.variable()) =>
            {
                let variable = variable.variable();
                self.machine_input_requires_export = true;
                crate::kernel::eval::registered_scalar_read_term(variable, format)
            }
            _ => None,
        }
    }
}

impl KernelTerm {
    /// Retain a pointer result only when its producer already retained a read
    /// definition. This reads term metadata, never hypotheses or stored values.
    pub(crate) fn retained_pointer_read(value: &Pointer) -> Option<Self> {
        // Later arithmetic and ordinary pointer values belong to their own
        // producer slices. Do not clone or hash a growing displacement merely
        // to ask whether it is an undisplaced read atom.
        if !matches!(value.address().offset.view(), OffsetView::Constant(0))
            || !matches!(
                value.address().base,
                AddressBase::Load(_) | AddressBase::FunctionSymbolic(_)
            )
        {
            return None;
        }
        let cell = crate::kernel::equality_graph::logical_pointer_read_cell(value.address())?;
        let (point, address) = cell.parts();
        Some(Self::shared_pointer_read(
            value.shared().clone(),
            point.clone(),
            address.clone(),
        ))
    }

    pub(crate) fn shared_pointer_read(
        value: SharedPointer,
        point: ProgramPoint,
        address: SharedAddress,
    ) -> Self {
        Self::intern(
            KernelType::Program(value.node().program_type),
            KernelTermNode::PointerRead {
                value,
                point,
                address,
            },
        )
    }

    /// A compared read can outlive its producing memory arena. Preserve the
    /// existing load handle for consumers that request its written operand.
    pub(in crate::kernel::primitives) fn compared_read_operand(
        format: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Self {
        let root = KernelTermImport::for_exact_field_inputs().machine(format, value);
        if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) {
            root.0.machine_leaf.get_or_init(|| value.clone());
        }
        root
    }

    /// A previously selected native read can outlive its load interner. Keep
    /// its existing load identity when projecting a storage key in another arena.
    pub(in crate::kernel) fn selected_read_load(&self) -> Option<&Load> {
        match self.0.machine_leaf.0.get()? {
            MachineLeaf::Old(OldMachineTerm::MemoryLoad(_, cell, _)) => Some(cell.load()),
            _ => None,
        }
    }

    /// The selected read descriptor without populating its compatibility leaf.
    /// Compared reads can carry the producer's original spelling.
    pub(crate) fn written_read_descriptor(&self) -> Option<(&ProgramPoint, Address, LoadKind)> {
        let KernelTermNode::MemoryLoad {
            point,
            address,
            kind,
            ..
        } = self.node()
        else {
            return None;
        };
        if let Some(MachineLeaf::Old(OldMachineTerm::MemoryLoad(point, address, kind))) =
            self.0.machine_leaf.0.get()
        {
            return Some((point.point(), address.address().clone(), *kind));
        }
        Some((point, address.export().ok()?, *kind))
    }

    /// Borrow a cached producer's address or the address stored directly in the read.
    pub(crate) fn borrowed_read_descriptor(&self) -> Option<(&ProgramPoint, &Address, LoadKind)> {
        let KernelTermNode::MemoryLoad {
            point,
            address,
            kind,
            ..
        } = self.node()
        else {
            return None;
        };
        if let Some(MachineLeaf::Old(OldMachineTerm::MemoryLoad(point, address, kind))) =
            self.0.machine_leaf.0.get()
        {
            return Some((point.point(), address.address(), *kind));
        }
        Some((point, address.written().ok()?, *kind))
    }

    /// Own the selected UInt64 read before opening a compatibility word.
    pub(in crate::kernel) fn retained_uint64_read(&self) -> Option<WrittenMachineRead> {
        if self.ty() != &KernelType::Program(ProgramType::UInt64) {
            return None;
        }
        let expected_kind = LoadKind::of_type(ProgramType::UInt64)?;
        if let Some(WrittenWordSlot::Read(read, _)) = self.node().written_word_slot() {
            let (point, _, kind) = read.written_read_parts();
            return (kind == expected_kind && point.read_version_id().is_some())
                .then(|| read.clone());
        }
        let (point, address, kind) = self.borrowed_read_descriptor()?;
        if kind != expected_kind {
            return None;
        }
        if let Some(MachineLeaf::Old(word @ OldMachineTerm::MemoryLoad(..))) =
            self.0.machine_leaf.0.get()
        {
            return WrittenMachineRead::from_word(word.clone()).ok();
        }
        point.read_version_id()?;
        Some(WrittenMachineRead::named(
            point.clone(),
            Box::new(address.clone()),
            kind,
        ))
    }

    /// Selected native read leaf for consumers still using the native atom
    /// interface. Never expands a surrounding shared arithmetic expression.
    pub(crate) fn machine_read_leaf(&self) -> Option<&OldMachineTerm> {
        let KernelTermNode::MemoryLoad {
            point,
            address,
            kind,
            ..
        } = self.node()
        else {
            return None;
        };
        Some(self.0.machine_leaf.get_or_init(|| {
            crate::kernel::OldMachineTerm::read_named(
                point.clone(),
                address.export().expect("retained read address"),
                *kind,
            )
        }))
    }

    #[cfg(test)]
    pub(crate) fn has_cached_machine_leaf(&self) -> bool {
        self.0.machine_leaf.0.get().is_some()
    }

    pub(crate) fn scalar_read_descriptor(
        format: MachineIntegerType,
        point: &ProgramPoint,
        address: &Address,
        kind: LoadKind,
    ) -> Option<Self> {
        let address = Self::scalar_read_address(address)?;
        Some(Self::shared_scalar_read_descriptor(
            format, point, &address, kind,
        ))
    }

    /// Prepare the immutable address at a native read's admission boundary.
    pub(crate) fn scalar_read_address(address: &Address) -> Option<SharedAddress> {
        if !exact_address(address) {
            return None;
        }
        Some(address.shared().clone())
    }

    /// Retain the selected common address. This only constructs read syntax;
    /// memory selection, access evidence and value resolution stay with callers.
    pub(crate) fn shared_scalar_read_descriptor(
        format: MachineIntegerType,
        point: &ProgramPoint,
        address: &SharedAddress,
        kind: LoadKind,
    ) -> Self {
        // Named as `OldMachineTerm::read_named` names a read.
        let point = match point.read_version_id() {
            None => address
                .export()
                .ok()
                .and_then(|pointer| point.point_for_read(&pointer, kind))
                .unwrap_or_else(|| point.clone().for_exact_read()),
            Some(_) => point.clone(),
        };
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MemoryLoad {
                point,
                address: address.clone(),
                written_point: true,
                block_payload: address.atom().block_payload(),
                kind,
            },
        )
    }
}

/// Native pointer equality can omit auxiliary metadata in opaque machine
/// payloads. Do not use it to intern such a payload: those addresses retain
/// the producer-local legacy boundary until their own shared forms migrate.
/// Shared index identities include their nested read states, so admitting
/// an address never re-walks the retained index expression.
fn exact_address(address: &Address) -> bool {
    let mut pending = vec![&address.offset];
    while let Some(offset) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match offset.view() {
            OffsetView::Constant(_) | OffsetView::Variable(_) => {}
            OffsetView::Add(a, b) => pending.extend([b, a]),
            OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                // The child identity already includes every read state.
                // Never export or walk its retained expression prefix here.
                if index.shared_operand().is_none() {
                    return false;
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::VerificationSession;

    #[test]
    fn selected_read_storage_key_keeps_the_load_across_verifications() {
        let (root, expected) = {
            let _session = VerificationSession::enter();
            let memory = crate::kernel::intern_memory(SymbolicMemory::new());
            let read = OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Address::symbolic(Variable(998895)),
                LoadKind::UInt32,
            );
            let root = KernelTerm::compared_read_operand(MachineIntegerType::UInt32, &read);
            let key = crate::kernel::execution_value::storage_keys::ScalarStorageKey::native(&read);
            (root, key)
        };
        let _session = VerificationSession::enter();
        assert_eq!(root.scalar_storage_key(), expected);
    }

    #[test]
    fn pointer_read_execution_results_keep_definition_type_and_complete_payload() {
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let address = Address::symbolic(Variable(1018000));
        for ty in [
            ProgramType::Int32Pointer,
            ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED),
        ] {
            let ProgramValue::Pointer(pointer) = memory.symbolic_pointer_load_here(&address, ty)
            else {
                panic!("pointer producer");
            };
            let pointer = pointer;
            let expected = pointer.shared().clone();
            let native = ProgramValue::Pointer(pointer);
            let result = crate::kernel::ExecutionValue::retain_native(native.clone());
            let root = result.shared().expect("retained pointer read");
            let KernelTermNode::PointerRead {
                value,
                point: retained_point,
                address: cell,
            } = root.node()
            else {
                panic!("pointer read root");
            };
            let retained_state = retained_point.seen_memory();
            assert_eq!(root.ty(), &KernelType::Program(ty));
            assert_eq!(
                retained_state.arena_id(),
                intern_memory(memory.clone()).arena_id()
            );
            assert_eq!(cell, address.shared());
            assert!(value.same_source_payload(&expected));
            assert!(root.0.argument_leaf.get().is_none());
            let ProgramValue::Pointer(restored) = result.native_payload().unwrap() else {
                panic!("compatibility value");
            };
            assert!(restored.shared().clone().same_source_payload(&expected));
            assert_eq!(result.clone().into_native(), native);
            // Locals retain their existing compatibility policy until their slice.
            assert_eq!(
                crate::kernel::StoredExecutionValue::from(result).into_native(),
                native
            );
        }
    }

    #[test]
    fn pointer_read_root_retains_definition_after_registry_reset() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(1018001));
        let memory = SymbolicMemory::new();
        let native = memory.symbolic_pointer_load_here(&address, ProgramType::UInt8Pointer);
        let retained = crate::kernel::ExecutionValue::retain_native(native);
        let root = retained.shared().expect("read root").clone();
        crate::kernel::eval::clear_load_variable_registry();
        crate::kernel::equality_graph::clear_logical_pointer_reads();
        let KernelTermNode::PointerRead {
            point: retained_point,
            address: cell,
            ..
        } = root.node()
        else {
            panic!("read root");
        };
        let retained_state = retained_point.seen_memory();
        assert_eq!(retained_state.arena_id(), intern_memory(memory).arena_id());
        assert_eq!(cell, address.shared());
        assert!(matches!(
            root.old_pointer_value(),
            Some(ProgramValue::Pointer(_))
        ));
    }

    #[test]
    fn scalar_reads_retain_exact_descriptors_and_survive_registry_reset() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(993100));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(7)),
        ));
        for (kind, format) in [
            (LoadKind::Int8, MachineIntegerType::Int8),
            (LoadKind::UInt8, MachineIntegerType::UInt8),
            (LoadKind::Int16, MachineIntegerType::Int16),
            (LoadKind::UInt16, MachineIntegerType::UInt16),
            (LoadKind::Int32, MachineIntegerType::Int32),
            (LoadKind::UInt32, MachineIntegerType::UInt32),
            (LoadKind::Bits64, MachineIntegerType::UInt64),
            (LoadKind::Int128, MachineIntegerType::Int128),
            (LoadKind::UInt128, MachineIntegerType::UInt128),
        ] {
            let native = crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                address.clone(),
                kind,
            );
            let term = KernelTermImport::default().machine(format, &native);
            assert!(
                matches!(term.node(), KernelTermNode::MemoryLoad { point: m, address: p, kind: k, .. } if m.seen_memory() == memory && p == address.shared() && *k == kind)
            );
            assert!(term.is_shared_machine_operand());
            let view = MachineOperandView::Shared(&term);
            let (point, selected, selected_kind) = view.written_read_parts().unwrap();
            assert_eq!(&point.seen_memory(), &memory);
            assert_eq!(selected, &address);
            assert_eq!(selected_kind, kind);
            assert!(!term.has_cached_machine_leaf());
            crate::kernel::eval::clear_load_variable_registry();
            assert_eq!(
                crate::kernel::MachineOperandView::Shared(&term)
                    .read_source()
                    .as_deref(),
                Some(&native)
            );
            assert_eq!(KernelTermExport::machine(&term).unwrap(), native);
            assert_eq!(KernelTermImport::default().machine(format, &native), term);
        }
    }

    #[test]
    fn shared_read_addresses_preserve_call_payloads_ignored_by_logical_identity() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let pointer = Pointer::new(
            Address::symbolic(Variable(1017200)),
            ProgramType::Int32Pointer,
        );
        let mut outputs = Vec::new();
        let mut roots = Vec::new();
        for constant in [false, true] {
            let call = SharedPureApplication::intern(
                "read_address".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(
                    pointer
                        .clone()
                        .with_declared_object_class(constant.then_some(
                            crate::kernel::effective_type::CAccessClass::Scalar(
                                crate::kernel::effective_type::CScalarClass::Int,
                            ),
                        )),
                ))],
            );
            let payload = call.payload_id();
            let address = Address::new(
                AddressBase::PureFunctionApplication(call),
                AddressOffset::constant(0),
            );
            let root = KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                &crate::kernel::ProgramPoint::at(&memory),
                &address,
                LoadKind::Int32,
            )
            .unwrap();
            let output = KernelTermExport::machine(&root).unwrap();
            let OldMachineTerm::MemoryLoad(_, address, _) = &output else {
                panic!("read")
            };
            let AddressBase::PureFunctionApplication(call) = &address.base else {
                panic!("call address")
            };
            assert_eq!(call.payload_id(), payload);
            let [PureFunctionArgument::Value(ProgramValue::Pointer(argument))] = call.arguments()
            else {
                panic!("pointer argument")
            };
            assert_eq!(argument.object_class().is_some(), constant);
            roots.push(root);
            outputs.push(output);
        }
        assert_eq!(
            outputs[0], outputs[1],
            "native logical read identity is unchanged"
        );
        assert_ne!(roots[0], roots[1], "exact payloads must not coalesce");
    }

    #[test]
    fn scalar_read_identity_distinguishes_state_address_and_kind() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(993110));
        let memory = intern_memory(SymbolicMemory::new());
        let written = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(7)),
        ));
        let load = |memory, address, kind| {
            KernelTermImport::default().machine(
                MachineIntegerType::Int32,
                &crate::kernel::OldMachineTerm::read_named(memory, address, kind),
            )
        };
        let first = load(ProgramPoint::at(&memory), address.clone(), LoadKind::Int32);
        assert_ne!(
            first,
            load(ProgramPoint::at(&written), address.clone(), LoadKind::Int32)
        );
        assert_ne!(
            first,
            load(
                ProgramPoint::at(&memory),
                Address::symbolic(Variable(993111)),
                LoadKind::Int32
            )
        );
        assert_ne!(
            first,
            load(ProgramPoint::at(&memory), address, LoadKind::UInt32)
        );
    }

    #[test]
    fn registered_read_handle_imports_as_its_owned_read_descriptor() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let raw = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Address::symbolic(Variable(993120)),
            LoadKind::Int32,
        );
        let (name, descriptor) = crate::kernel::eval::load_variable_for_term(&raw).unwrap();
        let term = crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap();
        assert!(matches!(term.node(), KernelTermNode::MemoryLoad { .. }));
        assert_eq!(
            term,
            KernelTermImport::default().machine(format, &descriptor)
        );
        crate::kernel::eval::clear_load_variable_registry();
        assert_eq!(KernelTermExport::machine(&term).unwrap(), descriptor);
    }
    #[test]
    fn named_read_import_and_arithmetic_storage_retain_the_same_descriptor() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let raw = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Address::symbolic(Variable(993126)),
            LoadKind::UInt32,
        );
        let (name, descriptor) = crate::kernel::eval::load_variable_for_term(&raw).unwrap();
        let named = OldMachineTerm::var(name);
        let arithmetic = KernelTermImport::default()
            .machine_arithmetic(format, &named)
            .unwrap();
        let general = KernelTermImport::default().machine(format, &named);
        assert_eq!(general, arithmetic);
        assert_eq!(KernelTermExport::machine(&general).unwrap(), descriptor);
        crate::kernel::eval::clear_load_variable_registry();
        assert_eq!(
            KernelTermImport::default().machine(format, &descriptor),
            general
        );
        assert_eq!(KernelTermExport::machine(&arithmetic).unwrap(), descriptor);
    }

    #[test]
    fn registered_read_cache_follows_registry_capture_and_restore() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let raw = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Address::symbolic(Variable(993125)),
            LoadKind::Int32,
        );
        let (name, descriptor) = crate::kernel::eval::load_variable_for_term(&raw).unwrap();
        let term = crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap();
        let registry = crate::kernel::eval::capture_load_variable_registry();
        crate::kernel::eval::clear_load_variable_registry();
        assert!(crate::kernel::eval::registered_scalar_read_term(&name, format).is_none());
        crate::kernel::eval::restore_load_variable_registry(&registry);
        assert_eq!(
            crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap(),
            term
        );
        assert_eq!(KernelTermExport::machine(&term).unwrap(), descriptor);
    }

    #[test]
    fn nested_scalar_reads_retain_both_states_without_registered_names() {
        let _session = VerificationSession::enter();
        let p = Address::symbolic(Variable(993140));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(
            SymbolicMemory::new()
                .store(p.clone(), ProgramValue::Int32(OldMachineTerm::constant(1))),
        );
        let nested = |inner: SharedMemory, outer: SharedMemory, kind| {
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&outer),
                Address::new(
                    AddressBase::Symbolic(Variable(993141)),
                    AddressOffset::scaled_int32_node(
                        OldMachineTerm::read_named(
                            ProgramPoint::at(&inner),
                            Box::new(p.clone()),
                            kind,
                        ),
                        4,
                    ),
                ),
                LoadKind::Int32,
            )
        };
        let raw = nested(before.clone(), after.clone(), LoadKind::Int32);
        let term = KernelTermImport::default().machine(MachineIntegerType::Int32, &raw);
        assert!(matches!(term.node(), KernelTermNode::MemoryLoad { .. }));
        for other in [
            nested(after.clone(), after.clone(), LoadKind::Int32),
            nested(before.clone(), before.clone(), LoadKind::Int32),
            nested(before, after, LoadKind::UInt32),
        ] {
            assert_ne!(
                term,
                KernelTermImport::default().machine(MachineIntegerType::Int32, &other)
            );
        }
        crate::kernel::eval::clear_load_variable_registry();
        assert_eq!(KernelTermExport::machine(&term).unwrap(), raw);
        assert_eq!(
            term,
            KernelTermImport::default().machine(MachineIntegerType::Int32, &raw)
        );
    }

    #[test]
    fn index_producers_retain_structural_reads_despite_a_cached_written_name() {
        let _session = VerificationSession::enter();
        for (format, kind, wide) in [
            (MachineIntegerType::Int32, LoadKind::Int32, false),
            (MachineIntegerType::Int64, LoadKind::Bits64, true),
        ] {
            let read = crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
                Address::symbolic(Variable(993160)),
                kind,
            );
            let (name, descriptor) = crate::kernel::eval::load_variable_for_term(&read).unwrap();
            let written = SharedMachineIntegerTerm::intern(format, OldMachineTerm::var(name));
            assert_eq!(written.value().written_variable(), Some(&name));
            let mut facts = crate::kernel::ExecutionFacts::new();
            let index = crate::kernel::canonicalized_offset_index_term(
                OldMachineTerm::var(name),
                &mut facts,
            );
            assert_eq!(index, descriptor);
            let offset = if wide {
                AddressOffset::scaled_int64_node(index, 4, true)
            } else {
                AddressOffset::scaled_int32_node(index, 4)
            };
            let (crate::kernel::OffsetView::Int32Scaled { index: value, .. }
            | crate::kernel::OffsetView::Int64Scaled { index: value, .. }) = offset.clone().view()
            else {
                unreachable!()
            };
            assert!(matches!(
                value.shared_operand().unwrap().node(),
                KernelTermNode::MemoryLoad { .. }
            ));
            crate::kernel::eval::clear_load_variable_registry();
            assert_eq!(value.structural_value(), &descriptor);
            let restored = if wide {
                AddressOffset::scaled_int64_node(value.structural_value().clone(), 4, true)
            } else {
                AddressOffset::scaled_int32_node(value.structural_value().clone(), 4)
            };
            assert_eq!(offset, restored);
        }
    }

    #[test]
    fn forming_an_outer_read_does_not_fold_the_index_read_to_its_stored_value() {
        let _session = VerificationSession::enter();
        let p = Address::symbolic(Variable(993162));
        let memory = intern_memory(
            SymbolicMemory::new()
                .store(p.clone(), ProgramValue::Int32(OldMachineTerm::constant(3))),
        );
        let index = crate::kernel::eval::canonical_form_of_load(memory.clone(), p, LoadKind::Int32);
        let address = Address::new(
            AddressBase::Symbolic(Variable(993163)),
            AddressOffset::scaled_int32_node(index, 4),
        );
        let outer =
            crate::kernel::eval::canonical_form_of_load(memory, address.clone(), LoadKind::Int32);
        let shared = KernelTermImport::default().machine(MachineIntegerType::Int32, &outer);
        let KernelTermNode::MemoryLoad {
            address: actual, ..
        } = shared.node()
        else {
            panic!("outer read")
        };
        assert_eq!(actual, address.shared());
        let KernelAddressOffset::Int32Scaled { value, .. } = actual.offset().node() else {
            panic!("index read retained")
        };
        assert!(matches!(value.node(), KernelTermNode::MemoryLoad { .. }));
    }

    #[test]
    fn read_addresses_outside_the_shared_fragment_keep_the_exact_legacy_payload() {
        let _session = VerificationSession::enter();
        let address = Address::new(
            AddressBase::Symbolic(Variable(993130)),
            AddressOffset::scaled_int32_node(
                OldMachineTerm::IntegerAddress(
                    Box::new(Address::symbolic(Variable(993131))),
                    crate::kernel::AddressObjectClass::NONE,
                ),
                4,
            ),
        );
        let native = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            address,
            LoadKind::Int32,
        );
        let term = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        assert!(matches!(term.node(), KernelTermNode::ImportedScalar(_)));
        assert_eq!(KernelTermExport::machine(&term).unwrap(), native);
    }
}
