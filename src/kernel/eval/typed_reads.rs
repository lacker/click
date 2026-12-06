//! Typed observations produced by logical reads. Consumers use these values,
//! never reconstruct their address/provenance from caches or memory history.
use super::*;
use crate::kernel::RetainedProgramValue;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) enum ReadType {
    Pointer(ProgramType),
    Abstract,
    Boolean,
    IntegerAddress,
    Integer(MachineIntegerType),
}

impl ReadType {
    fn key(self) -> Self {
        // Equality of 64-bit words uses Int64 in the kernel, irrespective of
        // signedness. Preserve the producer's bits under that same identity.
        match self {
            Self::Integer(MachineIntegerType::UInt64) => Self::Integer(MachineIntegerType::Int64),
            other => other,
        }
    }

    /// The read's kind as a refusal names it.
    pub(in crate::kernel) fn describe(self) -> &'static str {
        match self {
            Self::Pointer(_) => "pointer",
            Self::Abstract => "abstract",
            Self::Boolean => "bool",
            Self::IntegerAddress => "integer address",
            Self::Integer(format) => format.name(),
        }
    }

    pub(in crate::kernel) fn bytes(self) -> u32 {
        match self {
            Self::Pointer(_) | Self::IntegerAddress => C_POINTER_BYTE_WIDTH,
            Self::Abstract => ABSTRACT_VALUE_WIDTH,
            Self::Boolean => 1,
            Self::Integer(format) => format.program_type().byte_width(),
        }
    }
}

use crate::kernel::program_point::ReadKey;

type Read = (ReadKey, Address, ReadType);
#[derive(Default)]
struct Reads {
    values: imbl::HashMap<Read, RetainedProgramValue>,
    single_addresses: imbl::HashMap<(ReadKey, ReadType), Option<Address>>,
}

impl Reads {
    fn insert(
        &mut self,
        point: ReadKey,
        address: &Address,
        kind: ReadType,
        value: RetainedProgramValue,
    ) {
        self.values.insert((point, address.clone(), kind), value);
        let selected = self
            .single_addresses
            .entry((point, kind))
            .or_insert_with(|| Some(address.clone()));
        if selected.as_ref() != Some(address) {
            *selected = None;
        }
    }
}
thread_local! {
    static READS: std::cell::RefCell<Option<Reads>> = const { std::cell::RefCell::new(None) };
}

/// Retain observations only while lowering and applying an explicit preservation step.
/// Nested scopes have isolated tables; dropping a scope restores its caller.
pub(crate) struct ReadScope(Option<Reads>);
impl ReadScope {
    pub(crate) fn enter() -> Self {
        Self(READS.with(|reads| reads.replace(Some(Reads::default()))))
    }
}
impl Drop for ReadScope {
    fn drop(&mut self) {
        READS.with(|reads| *reads.borrow_mut() = self.0.take());
    }
}

pub(in crate::kernel) fn is_active() -> bool {
    READS.with(|reads| reads.borrow().is_some())
}

pub(in crate::kernel) fn record_at(point: &ProgramPoint, address: &Address, value: &ProgramValue) {
    if is_active() {
        record_read(
            point.observation_key(),
            address,
            value.numeric_value().clone().into(),
        );
    }
}

pub(in crate::kernel) fn record_execution_at(
    point: &ProgramPoint,
    address: &Address,
    value: &crate::kernel::ExecutionValue,
) {
    if is_active() {
        record_read(
            point.observation_key(),
            address,
            RetainedProgramValue::from(value.clone()).numeric_value(),
        );
    }
}

fn record_read(point: ReadKey, address: &Address, value: RetainedProgramValue) {
    let kind = match value.program_type() {
        ty if ty.is_pointer() => ReadType::Pointer(ty),
        ProgramType::Parameter(_) => ReadType::Abstract,
        ProgramType::Bool => ReadType::Boolean,
        ty => match MachineIntegerType::from_program_type(ty) {
            Some(format) => ReadType::Integer(format),
            None => return,
        },
    };
    crate::instrumentation::record_deterministic_work(1);
    let kind = kind.key();
    READS.with(|reads| {
        let mut slot = reads.borrow_mut();
        let reads = slot.as_mut().expect("active typed read scope");
        reads.insert(point, address, kind, value.clone());
        if matches!(kind, ReadType::Pointer(_)) {
            reads.insert(point, address, ReadType::IntegerAddress, value);
        }
    });
}

/// Only the producer can file observations. A missing entry is not permission
/// to evaluate a read here. The preservation goal names its reads by lowering
/// them before applying the primitive.
pub(in crate::kernel) fn get_at(
    point: &ProgramPoint,
    address: &Address,
    kind: ReadType,
) -> Option<RetainedProgramValue> {
    get_read(point.observation_key(), address, kind)
}

/// Why no single address of a kind is read at both endpoints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::kernel) enum SharedAddressMiss {
    /// No read of the kind is recorded at the endpoint (`true` for the entry).
    Unread { entry: bool },
    /// More than one address of the kind is read at the endpoint.
    Ambiguous { entry: bool },
    /// Each endpoint reads one address, but not the same one.
    Different,
}

/// The single address of this kind explicitly read at both endpoints.
pub(in crate::kernel) fn shared_address(
    before: &ProgramPoint,
    after: &ProgramPoint,
    kind: ReadType,
) -> Result<Address, SharedAddressMiss> {
    crate::instrumentation::record_deterministic_work(2);
    READS.with(|reads| {
        let slot = reads.borrow();
        let addresses = slot.as_ref().map(|reads| &reads.single_addresses);
        let single = |point: &ProgramPoint, entry: bool| {
            addresses
                .and_then(|addresses| addresses.get(&(point.observation_key(), kind.key())))
                .ok_or(SharedAddressMiss::Unread { entry })?
                .as_ref()
                .ok_or(SharedAddressMiss::Ambiguous { entry })
        };
        let before = single(before, true)?;
        let after = single(after, false)?;
        (before == after)
            .then(|| before.clone())
            .ok_or(SharedAddressMiss::Different)
    })
}

fn get_read(point: ReadKey, address: &Address, kind: ReadType) -> Option<RetainedProgramValue> {
    crate::instrumentation::record_deterministic_work(1);
    READS.with(|reads| {
        reads
            .borrow()
            .as_ref()?
            .values
            .get(&(point, address.clone(), kind.key()))
            .cloned()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_read_keys_keep_each_selected_producer_and_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let exact = point.clone().for_exact_read();
        let indexed = point.clone().for_indexed_cell_read();
        let address = Address::symbolic(Variable(998911));
        let native = ProgramValue::Int64(OldMachineTerm::read_named(
            exact.clone(),
            address.clone(),
            LoadKind::Bits64,
        ));
        let root = KernelTerm::shared_scalar_read_descriptor(
            MachineIntegerType::UInt64,
            &indexed,
            address.shared(),
            LoadKind::Bits64,
        );
        let typed = crate::kernel::ExecutionValue::from(root.clone());
        let kind = ReadType::Integer(MachineIntegerType::Int64);
        let record = |native_first| {
            if native_first {
                record_at(&point, &address, &native);
            } else {
                record_execution_at(&point, &address, &typed);
            }
        };
        let observe = || get_at(&point, &address, kind);
        let check = |value: &RetainedProgramValue, expected: &ProgramPoint| {
            let root = value.producer_root().unwrap();
            let (selected, _, _) = crate::kernel::MachineOperandView::Shared(&root)
                .read_point()
                .unwrap();
            assert!(selected.written_read_key() == expected.written_read_key());
        };
        for native_first in [true, false] {
            let _outer = ReadScope::enter();
            let (first, second) = if native_first {
                (&exact, &indexed)
            } else {
                (&indexed, &exact)
            };
            record(native_first);
            let selected = observe().unwrap();
            check(&selected, first);
            {
                let _inner = ReadScope::enter();
                assert!(observe().is_none());
                record(!native_first);
                check(&observe().unwrap(), second);
            }
            check(&observe().unwrap(), first);
            record(!native_first);
            check(&observe().unwrap(), second);
            check(&selected, first);
            assert!(!root.has_cached_machine_leaf());
        }
        assert!(observe().is_none());
    }

    #[test]
    fn shared_address_names_why_the_endpoints_lack_one_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new();
        let exit = entry.clone().with_memory(SymbolicMemory::new().store(
            Address::symbolic(Variable(998_920)),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        ));
        let [before, after] = [entry, exit].map(|state| state.program_point());
        assert!(before.observation_key() != after.observation_key());
        let kind = ReadType::Integer(MachineIntegerType::Int32);
        let [cell, other] = [998_921, 998_922].map(|id| Address::symbolic(Variable(id)));
        let read = |point: &ProgramPoint, address: &Address| {
            record_at(
                point,
                address,
                &ProgramValue::Int32(OldMachineTerm::read_named(
                    point.clone(),
                    address.clone(),
                    LoadKind::Int32,
                )),
            )
        };
        let shared = || shared_address(&before, &after, kind);
        let _reads = ReadScope::enter();
        assert_eq!(shared(), Err(SharedAddressMiss::Unread { entry: true }));
        read(&before, &cell);
        assert_eq!(shared(), Err(SharedAddressMiss::Unread { entry: false }));
        read(&after, &other);
        assert_eq!(shared(), Err(SharedAddressMiss::Different));
        read(&after, &cell);
        assert_eq!(shared(), Err(SharedAddressMiss::Ambiguous { entry: false }));
        read(&before, &other);
        assert_eq!(shared(), Err(SharedAddressMiss::Ambiguous { entry: true }));
        {
            let _inner = ReadScope::enter();
            read(&before, &cell);
            read(&after, &cell);
            assert_eq!(shared(), Ok(cell.clone()));
        }
    }
}

/// A selected field, supplied by the resource-field evaluator. No ambient
/// resource or field search is needed to apply the preservation primitive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct FieldSelection {
    pub(crate) identity: InstanceId,
    pub(crate) index: usize,
}
thread_local! {
    static FIELD_SELECTION: std::cell::RefCell<Option<Result<Option<FieldSelection>, ()>>> = const { std::cell::RefCell::new(None) };
}

pub(crate) struct FieldScope(Option<Result<Option<FieldSelection>, ()>>);
impl FieldScope {
    pub(crate) fn enter() -> Self {
        Self(FIELD_SELECTION.with(|slot| slot.replace(Some(Ok(None)))))
    }
    pub(crate) fn selected(&self) -> Result<Option<FieldSelection>, &'static str> {
        FIELD_SELECTION.with(|slot| *slot.borrow().as_ref().unwrap())
            .map_err(|_| "preserve must select one resource field; split compound observations into explicit links")
    }
}
impl Drop for FieldScope {
    fn drop(&mut self) {
        FIELD_SELECTION.with(|slot| *slot.borrow_mut() = self.0.take());
    }
}
pub(crate) fn record_field(instance: &ResourceInstance, index: usize) {
    FIELD_SELECTION.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(selection) = slot.as_mut() else {
            return;
        };
        crate::instrumentation::record_deterministic_work(1);
        let current = FieldSelection {
            identity: instance.identity(),
            index,
        };
        match selection {
            Ok(None) => *selection = Ok(Some(current)),
            Ok(Some(previous)) if previous == &current => {}
            _ => *selection = Err(()),
        }
    });
}
