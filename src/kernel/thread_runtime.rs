//! The kernel's model of a thread runtime: thread creation and join, shared
//! mutexes, and one-shot atomic publication. A front end binds its library's
//! function names to these operations ([`ThreadRuntimeBinding`]); the kernel
//! decides from the operation, never from a library's names.

use super::{
    DependentTransfer, FunctionContractInterface, InstanceId, ProgramType, ResourceBinderIds,
};
use std::collections::BTreeMap;
use std::sync::Arc;

/// The storage a modeled mutex object occupies. A binding's mutex type must
/// have this size and alignment; the front end checks its declaration.
pub const MUTEX_STORAGE_BYTES: u32 = 40;
pub const MUTEX_STORAGE_ALIGNMENT: u32 = 8;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MutexOperation {
    Init,
    Lock,
    Unlock,
    Destroy,
}

impl MutexOperation {
    pub const ALL: [Self; 4] = [Self::Init, Self::Lock, Self::Unlock, Self::Destroy];
}

/// Publication has one type binder. Thread declarations use the rest of
/// the runtime namespace, in declaration order, independent of user files.
pub fn publication_payload() -> InstanceId {
    ResourceBinderIds::runtime().instance()
}

pub fn runtime_binder_ids() -> ResourceBinderIds {
    let mut ids = ResourceBinderIds::runtime();
    ids.instance();
    ids
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ThreadOperation {
    Create,
    Join,
    Mutex(MutexOperation),
}

impl ThreadOperation {
    pub fn all() -> impl Iterator<Item = Self> {
        [Self::Create, Self::Join]
            .into_iter()
            .chain(MutexOperation::ALL.map(Self::Mutex))
    }
}

/// The one-shot publication subset: initialize a flag, release-store it,
/// acquire-load it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PublicationOperation {
    Init,
    Store,
    Load,
}

impl PublicationOperation {
    /// The number of call arguments the modeled operation takes.
    pub(crate) const fn arity(self) -> usize {
        match self {
            Self::Store => 3,
            Self::Init | Self::Load => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RuntimeOperation {
    Thread(ThreadOperation),
    Publication(PublicationOperation),
}

/// A front end's binding of its thread library to the kernel's runtime
/// operations: the function name each operation is called by, and an
/// identity that changes whenever the binding or its trusted specification
/// does.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ThreadRuntimeBinding {
    names: Arc<[(String, RuntimeOperation)]>,
    contracts: Arc<BTreeMap<String, FunctionContractInterface>>,
    identity: String,
}

impl ThreadRuntimeBinding {
    pub fn new(
        names: impl IntoIterator<Item = (String, RuntimeOperation)>,
        identity: String,
    ) -> Self {
        Self {
            names: names.into_iter().collect(),
            contracts: Default::default(),
            identity,
        }
    }

    /// Attach the library's declaration to the selected trusted transition.
    /// It cannot also be applied as an opaque extern contract. Only the
    /// transition may create acquisition and initialization identities.
    pub fn declare(
        &mut self,
        name: &str,
        mut interface: FunctionContractInterface,
        transfers: Vec<DependentTransfer>,
    ) -> Result<(), &'static str> {
        let operation = self
            .thread_operation(name)
            .ok_or("unknown runtime declaration")?;
        let arity = match operation {
            ThreadOperation::Create => 4,
            ThreadOperation::Join | ThreadOperation::Mutex(MutexOperation::Init) => 2,
            ThreadOperation::Mutex(_) => 1,
        };
        if interface.parameters().len() != arity || interface.return_type() != ProgramType::Int32 {
            return Err("runtime declaration has an incompatible signature");
        }
        if self.contracts.contains_key(name) {
            return Err("duplicate runtime declaration");
        }
        interface.opaque_contract_supported = false;
        interface.dependent_transfers = transfers.into();
        Arc::make_mut(&mut self.contracts).insert(name.into(), interface);
        Ok(())
    }

    pub fn interface(&self, name: &str) -> Option<&FunctionContractInterface> {
        self.contracts.get(name)
    }

    /// The operation a call to `name` performs, if this binding names it.
    pub fn operation(&self, name: &str) -> Option<RuntimeOperation> {
        self.names
            .iter()
            .find(|(bound, _)| bound == name)
            .map(|(_, operation)| *operation)
    }

    pub fn thread_operation(&self, name: &str) -> Option<ThreadOperation> {
        match self.operation(name)? {
            RuntimeOperation::Thread(operation) => Some(operation),
            RuntimeOperation::Publication(_) => None,
        }
    }

    pub fn publication_operation(&self, name: &str) -> Option<PublicationOperation> {
        match self.operation(name)? {
            RuntimeOperation::Publication(operation) => Some(operation),
            RuntimeOperation::Thread(_) => None,
        }
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }
}

/// Kernel fixtures exercise the modeled thread operations, without depending
/// on a C target, headers, or a particular frontend's binding identity.
#[cfg(test)]
pub(super) fn test_thread_runtime() -> ThreadRuntimeBinding {
    let mut runtime = ThreadRuntimeBinding::new(
        [
            ("pthread_create", ThreadOperation::Create),
            ("pthread_join", ThreadOperation::Join),
            (
                "pthread_mutex_init",
                ThreadOperation::Mutex(MutexOperation::Init),
            ),
            (
                "pthread_mutex_lock",
                ThreadOperation::Mutex(MutexOperation::Lock),
            ),
            (
                "pthread_mutex_unlock",
                ThreadOperation::Mutex(MutexOperation::Unlock),
            ),
            (
                "pthread_mutex_destroy",
                ThreadOperation::Mutex(MutexOperation::Destroy),
            ),
        ]
        .map(|(name, operation)| (name.to_owned(), RuntimeOperation::Thread(operation))),
        "test-pthread".to_owned(),
    );
    // The kernel-only fixtures step positionally. Named contract fixtures
    // exercise the actual declarations in the surface tests.
    for (name, arity) in [
        ("pthread_mutex_init", 2),
        ("pthread_mutex_lock", 1),
        ("pthread_mutex_unlock", 1),
        ("pthread_mutex_destroy", 1),
        ("pthread_create", 4),
        ("pthread_join", 2),
    ] {
        let parameters = (0..arity)
            .map(|index| super::ProgramParameter::new(format!("p{index}"), ProgramType::Void.ptr()))
            .collect();
        runtime
            .declare(
                name,
                FunctionContractInterface::new(ProgramType::Int32, parameters),
                vec![],
            )
            .unwrap();
    }
    runtime
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn a_binding_resolves_only_the_names_it_binds() {
        let binding = ThreadRuntimeBinding::new(
            [
                (
                    "spawn".to_string(),
                    RuntimeOperation::Thread(ThreadOperation::Create),
                ),
                (
                    "publish".to_string(),
                    RuntimeOperation::Publication(PublicationOperation::Store),
                ),
            ],
            "test".into(),
        );
        assert_eq!(
            binding.thread_operation("spawn"),
            Some(ThreadOperation::Create)
        );
        assert_eq!(binding.thread_operation("publish"), None);
        assert_eq!(
            binding.publication_operation("publish"),
            Some(PublicationOperation::Store)
        );
        assert_eq!(binding.operation("pthread_create"), None);
    }
}
