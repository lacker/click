//! Explicit C thread-runtime assumptions. The modeled binding is a conditional
//! client-verification profile; no native pthread implementation is certified.
//! The kernel models the operations ([`crate::kernel::thread_runtime`]); this
//! module binds the pthread and C11 atomic names to them.

pub use crate::kernel::thread_runtime::{
    MUTEX_STORAGE_ALIGNMENT, MUTEX_STORAGE_BYTES, MutexOperation, PublicationOperation,
    RuntimeOperation, ThreadOperation as PthreadOperation, ThreadRuntimeBinding,
    publication_payload as atomic_init_payload,
};
use sha2::{Digest, Sha256};

pub const INTERFACE_PATH: &str = "library/c/pthread.interface.click";
pub const INTERFACE: &str = include_str!("../../../library/c/pthread.interface.click");

/// Read the same declaration-only header that supplies the client types.
pub fn declarations() -> Result<super::syntax::CTranslationUnit, super::syntax::CSyntaxError> {
    super::syntax::parse_translation_unit_for_target(
        &include_str!("modeled_pthread.h").replace("#pragma once", ""),
        "pthread.h",
        &super::source::ExpandedLineMap::empty(),
        super::target::CTarget::SUPPORTED,
        &Default::default(),
        || Err("a runtime prototype cannot be variadic".into()),
    )
}

/// The C binding owns the spelling of each kernel operation.
pub trait PthreadName {
    fn name(self) -> &'static str;
}

impl PthreadName for MutexOperation {
    fn name(self) -> &'static str {
        match self {
            Self::Init => "pthread_mutex_init",
            Self::Lock => "pthread_mutex_lock",
            Self::Unlock => "pthread_mutex_unlock",
            Self::Destroy => "pthread_mutex_destroy",
        }
    }
}

/// The C11 atomic operations of the one-shot publication subset.
pub const ATOMIC_INIT_NAME: &str = "atomic_init";
pub const ATOMIC_STORE_NAME: &str = "atomic_store_explicit";
pub const ATOMIC_LOAD_NAME: &str = "atomic_load_explicit";

/// The C11 atomic operations of the one-shot publication subset.
pub const PUBLICATION_OPERATIONS: [&str; 3] =
    [ATOMIC_INIT_NAME, ATOMIC_STORE_NAME, ATOMIC_LOAD_NAME];

impl PthreadName for PthreadOperation {
    fn name(self) -> &'static str {
        match self {
            Self::Create => "pthread_create",
            Self::Join => "pthread_join",
            Self::Mutex(op) => op.name(),
        }
    }
}

/// These are the two thread functions whose local shadowing the C
/// frontend tracks before it knows whether this runtime is selected.
pub(crate) fn is_thread_function(name: &str) -> bool {
    name == PthreadOperation::Create.name() || name == PthreadOperation::Join.name()
}

pub fn pthread_operation(name: &str) -> Option<PthreadOperation> {
    PthreadOperation::all().find(|op| op.name() == name)
}

pub fn modeled_pthread_functions() -> impl Iterator<Item = &'static str> {
    PthreadOperation::all().map(PthreadOperation::name)
}

pub fn is_modeled_pthread_function(name: &str) -> bool {
    pthread_operation(name).is_some()
}

pub fn is_publication_operation(name: &str) -> bool {
    publication_operation(name).is_some()
}

fn publication_operation(name: &str) -> Option<PublicationOperation> {
    match name {
        ATOMIC_INIT_NAME => Some(PublicationOperation::Init),
        ATOMIC_STORE_NAME => Some(PublicationOperation::Store),
        ATOMIC_LOAD_NAME => Some(PublicationOperation::Load),
        _ => None,
    }
}

/// Retained identity of the selected pthread declarations and trusted
/// modeled specification. A verifier attaches this only after checking
/// declaration origin and call shapes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModeledPthreadBinding {
    pub target: super::target::CTarget,
    pub specification_version: u32,
    pub header_digest: [u8; 32],
    /// Click's `<stdatomic.h>` projection, which declares the modeled
    /// publication operations.
    pub atomic_header_digest: [u8; 32],
    pub specification_digest: [u8; 32],
    pub interface_digest: [u8; 32],
    pub requires_null_attributes: bool,
    pub requires_direct_worker: bool,
    pub requires_null_join_result: bool,
}

impl ModeledPthreadBinding {
    pub fn builtin() -> Self {
        Self {
            target: super::target::CTarget::X86_64LinuxUserspace,
            specification_version: 12,
            header_digest: Sha256::digest(include_str!("modeled_pthread.h").as_bytes()).into(),
            atomic_header_digest: Sha256::digest(include_str!("modeled_stdatomic.h").as_bytes())
                .into(),
            specification_digest: Sha256::digest(
                include_str!("modeled_pthread_spec.md").as_bytes(),
            )
            .into(),
            interface_digest: Sha256::digest(INTERFACE.as_bytes()).into(),
            requires_null_attributes: true,
            requires_direct_worker: true,
            requires_null_join_result: true,
        }
    }

    /// The kernel's view of this binding: each modeled function's name and
    /// the operation it performs, under this binding's identity.
    pub fn kernel_binding(&self) -> ThreadRuntimeBinding {
        ThreadRuntimeBinding::new(
            PthreadOperation::all()
                .map(|op| (op.name().to_string(), RuntimeOperation::Thread(op)))
                .chain(PUBLICATION_OPERATIONS.into_iter().map(|name| {
                    (
                        name.to_string(),
                        RuntimeOperation::Publication(
                            publication_operation(name).expect("a publication name"),
                        ),
                    )
                })),
            self.identity(),
        )
    }

    pub fn identity(&self) -> String {
        let mut hasher = Sha256::new();
        let mut add = |part: &[u8]| {
            hasher.update((part.len() as u64).to_be_bytes());
            hasher.update(part);
        };
        add(b"click-modeled-pthread-binding-v2");
        add(self.target.name().as_bytes());
        add(&self.specification_version.to_be_bytes());
        add(&self.header_digest);
        add(&self.atomic_header_digest);
        add(&self.specification_digest);
        add(&self.interface_digest);
        for name in modeled_pthread_functions() {
            add(name.as_bytes());
        }
        add(&MUTEX_STORAGE_BYTES.to_be_bytes());
        add(&MUTEX_STORAGE_ALIGNMENT.to_be_bytes());
        add(&[
            self.requires_null_attributes as u8,
            self.requires_direct_worker as u8,
            self.requires_null_join_result as u8,
        ]);
        format!("modeled-pthread:{:x}", hasher.finalize())
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CThreadRuntime {
    #[default]
    None,
    ModeledPthread,
}

impl CThreadRuntime {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "modeled-pthread" => Some(Self::ModeledPthread),
            _ => None,
        }
    }

    pub const fn name(self) -> Option<&'static str> {
        match self {
            Self::None => None,
            Self::ModeledPthread => Some("modeled-pthread"),
        }
    }

    /// Participates in both proof and incremental-session identities. The
    /// actual built-in declarations and specification bytes invalidate a
    /// cached modeled proof when either changes.
    pub fn identity_suffix(self) -> Option<String> {
        match self {
            Self::None => None,
            Self::ModeledPthread => Some(ModeledPthreadBinding::builtin().identity()),
        }
    }

    pub const fn assumption(self) -> Option<&'static str> {
        match self {
            Self::None => None,
            Self::ModeledPthread => Some(
                "modeled-pthread v12: pthread create/join, shared mutex calls, and one-shot atomic publication obey the trusted Click specification including library/c/pthread.interface.click; proofs assume a C library that implements it",
            ),
        }
    }
}

#[cfg(test)]
mod assumption_tests {
    use super::*;

    #[test]
    fn the_runtime_assumption_names_the_builtin_specification_version() {
        let version = ModeledPthreadBinding::builtin().specification_version;
        let assumption = CThreadRuntime::ModeledPthread
            .assumption()
            .expect("the modeled runtime states its assumption");
        assert!(
            assumption.starts_with(&format!("modeled-pthread v{version}:")),
            "{assumption}"
        );
    }
}

#[cfg(test)]
mod binding_tests {
    use super::*;
    use MutexOperation::{Destroy, Init, Lock, Unlock};

    #[test]
    fn changing_either_contracts_or_trusted_effects_invalidates_the_binding() {
        let binding = ModeledPthreadBinding::builtin();
        for interface in [true, false] {
            let mut changed = binding.clone();
            if interface {
                changed.interface_digest[0] ^= 1;
            } else {
                changed.specification_digest[0] ^= 1;
            }
            assert_ne!(
                binding.kernel_binding().identity(),
                changed.kernel_binding().identity()
            );
        }
    }

    #[test]
    fn modeled_binding_resolves_the_six_header_operations() {
        let binding = ModeledPthreadBinding::builtin();
        for (name, op) in [
            ("pthread_create", PthreadOperation::Create),
            ("pthread_join", PthreadOperation::Join),
            ("pthread_mutex_init", PthreadOperation::Mutex(Init)),
            ("pthread_mutex_lock", PthreadOperation::Mutex(Lock)),
            ("pthread_mutex_unlock", PthreadOperation::Mutex(Unlock)),
            ("pthread_mutex_destroy", PthreadOperation::Mutex(Destroy)),
        ] {
            assert_eq!(binding.kernel_binding().thread_operation(name), Some(op));
        }
        assert_eq!(
            binding.kernel_binding().operation("pthread_mutex_trylock"),
            None
        );
        for name in PUBLICATION_OPERATIONS {
            assert!(
                binding
                    .kernel_binding()
                    .publication_operation(name)
                    .is_some()
            );
        }
    }
}
