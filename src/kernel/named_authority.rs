//! Proof names for exact occurrences of memory and synchronization authority.
//!
//! A name is an alias, never a second resource. In particular, a copied name
//! does not keep an authority alive after its owned occurrence is consumed.

use super::AuthorityId;
use super::{ExecutionState, Resource, ResourceFact, ResourceOccurrenceId};
use crate::persistent::PersistentMap;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

#[derive(Clone, Debug)]
struct NamedAuthority {
    fact: ResourceFact,
    occurrence: ResourceOccurrenceId,
}

#[derive(Clone, Debug)]
pub(in crate::kernel) struct NamedAuthorities {
    /// Includes the exact occurrences; state equality must distinguish a
    /// stale alias from one rebound to a live occurrence.
    identity: u64,
    /// Binder-to-fact identity, unchanged by an exact occurrence transfer.
    logical_bindings_identity: u64,
    aliases: PersistentMap<AuthorityId, NamedAuthority>,
    occupied: PersistentMap<ResourceOccurrenceId, AuthorityId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum NamedAuthorityError {
    NotExclusiveAuthority,
    NotUniquelyOwned,
    AlreadyBound,
    AlreadyNamed,
    NotBound,
    MismatchedAuthority,
}

fn fresh_identity() -> u64 {
    static NEXT: AtomicU64 = AtomicU64::new(1);
    NEXT.fetch_add(1, AtomicOrdering::Relaxed)
}

impl NamedAuthorities {
    pub(in crate::kernel) fn new() -> Self {
        let identity = fresh_identity();
        Self {
            identity,
            logical_bindings_identity: identity,
            aliases: PersistentMap::default(),
            occupied: PersistentMap::default(),
        }
    }

    pub(in crate::kernel) fn same_logical_bindings(&self, other: &Self) -> bool {
        self.logical_bindings_identity == other.logical_bindings_identity
    }

    /// Select the exact owned occurrence now, so consuming and reinserting
    /// an equal fact cannot revive a stale alias.
    pub(in crate::kernel) fn bind(
        &self,
        binder: AuthorityId,
        fact: &ResourceFact,
        state: &ExecutionState,
    ) -> Result<Self, NamedAuthorityError> {
        if !matches!(
            fact,
            ResourceFact::Own(
                Resource::Memory(_)
                    | Resource::MutexLive(_)
                    | Resource::MutexUse(_)
                    | Resource::ConditionalMutexGuard(_)
                    | Resource::MutexGuard(_),
                _
            )
        ) || fact
            .owned_quantity_stored()
            .is_none_or(|quantity| quantity.as_const() != Some(1))
        {
            return Err(NamedAuthorityError::NotExclusiveAuthority);
        }
        if self.aliases.contains_key(&binder) {
            return Err(NamedAuthorityError::AlreadyBound);
        }
        let (occurrence, _) = state
            .resources
            .unique_owned_occurrence_for_fact(fact)
            .ok_or(NamedAuthorityError::NotUniquelyOwned)?;
        if self.occupied.contains_key(&occurrence) {
            return Err(NamedAuthorityError::AlreadyNamed);
        }
        let identity = fresh_identity();
        Ok(Self {
            identity,
            logical_bindings_identity: identity,
            aliases: self.aliases.with_inserted(
                binder,
                NamedAuthority {
                    fact: fact.clone(),
                    occurrence,
                },
            ),
            occupied: self.occupied.with_inserted(occurrence, binder),
        })
    }

    /// Resolution checks the occurrence on every use. The map by itself
    /// never proves ownership or licenses a mutex transition.
    pub(in crate::kernel) fn resolve<'a>(
        &'a self,
        binder: AuthorityId,
        state: &ExecutionState,
    ) -> Option<&'a ResourceFact> {
        let alias = self.aliases.get(&binder)?;
        state
            .resources
            .owned_occurrence_matches(alias.occurrence, &alias.fact)
            .then_some(&alias.fact)
    }

    #[cfg(test)]
    pub(in crate::kernel) fn forget(&self, binder: AuthorityId) -> Self {
        let Some(previous) = self.aliases.get(&binder) else {
            return self.clone();
        };
        let identity = fresh_identity();
        Self {
            identity,
            logical_bindings_identity: identity,
            aliases: self.aliases.without_key(&binder),
            occupied: self.occupied.without_key(&previous.occurrence),
        }
    }

    /// Transport one checked name across a resource-context transfer that
    /// inserted a new occurrence for the very same mutex authority atom.
    /// The old occurrence need not survive, but its recorded fact must match
    /// exactly; a guard from a later acquisition cannot inherit this name.
    pub(in crate::kernel) fn rebind_existing_exact(
        &self,
        binder: AuthorityId,
        expected: &ResourceFact,
        state: &ExecutionState,
    ) -> Result<Self, NamedAuthorityError> {
        let previous = self
            .aliases
            .get(&binder)
            .ok_or(NamedAuthorityError::NotBound)?;
        if &previous.fact != expected {
            return Err(NamedAuthorityError::MismatchedAuthority);
        }
        let (occurrence, _) = state
            .resources
            .unique_owned_occurrence_for_fact(expected)
            .ok_or(NamedAuthorityError::NotUniquelyOwned)?;
        if self
            .occupied
            .get(&occurrence)
            .is_some_and(|owner| *owner != binder)
        {
            return Err(NamedAuthorityError::AlreadyNamed);
        }
        Ok(Self {
            identity: fresh_identity(),
            logical_bindings_identity: self.logical_bindings_identity,
            aliases: self.aliases.with_inserted(
                binder,
                NamedAuthority {
                    fact: expected.clone(),
                    occurrence,
                },
            ),
            occupied: self
                .occupied
                .without_key(&previous.occurrence)
                .with_inserted(occurrence, binder),
        })
    }

    /// Follow only the exact occurrence exchanged by the checked borrow adapter.
    /// A stale same-address alias is not selected by this indexed lookup.
    pub(in crate::kernel) fn apply_checked_mutex_updates(
        &self,
        updates: &[super::borrows::mutex_calls::MutexAuthorityUpdate],
        state: &ExecutionState,
    ) -> Result<Self, NamedAuthorityError> {
        let mut next = self.clone();
        for update in updates {
            let Some(binder) = next.occupied.get(&update.source_occurrence).copied() else {
                continue;
            };
            if update.source == update.derived {
                next = next.rebind_existing_exact(binder, &update.source, state)?;
            } else {
                next =
                    next.transport_checked_use(binder, &update.source, &update.derived, state)?;
            }
        }
        Ok(next)
    }

    /// A checked synchronous call may lend a live authority or reborrow a use
    /// share, giving its callee a different use atom under the same proof name.
    /// The caller supplies the checked borrow transition; this map only verifies
    /// the selected source and new uniquely owned occurrence.
    pub(in crate::kernel) fn transport_checked_use(
        &self,
        binder: AuthorityId,
        source: &ResourceFact,
        derived: &ResourceFact,
        state: &ExecutionState,
    ) -> Result<Self, NamedAuthorityError> {
        let previous = self
            .aliases
            .get(&binder)
            .ok_or(NamedAuthorityError::NotBound)?;
        if &previous.fact != source {
            return Err(NamedAuthorityError::MismatchedAuthority);
        }
        let (source_mutex, source_initialization) = match source.resource() {
            Resource::MutexLive(identity) => (&identity.mutex, identity.epoch),
            Resource::MutexUse(identity) => (&identity.mutex, identity.initialization),
            _ => return Err(NamedAuthorityError::NotExclusiveAuthority),
        };
        // A use share may also return to the lifecycle authority it was split
        // from, as when a join recovers a parent's retained share.
        let (target_mutex, target_initialization) = match derived.resource() {
            Resource::MutexUse(target) => (&target.mutex, target.initialization),
            Resource::MutexLive(target) if matches!(source.resource(), Resource::MutexUse(_)) => {
                (&target.mutex, target.epoch)
            }
            _ => return Err(NamedAuthorityError::NotExclusiveAuthority),
        };
        if source_mutex != target_mutex
            || source_initialization.is_none()
            || source_initialization != target_initialization
        {
            return Err(NamedAuthorityError::MismatchedAuthority);
        }
        let (occurrence, _) = state
            .resources
            .unique_owned_occurrence_for_fact(derived)
            .ok_or(NamedAuthorityError::NotUniquelyOwned)?;
        if self
            .occupied
            .get(&occurrence)
            .is_some_and(|owner| *owner != binder)
        {
            return Err(NamedAuthorityError::AlreadyNamed);
        }
        let identity = fresh_identity();
        Ok(Self {
            identity,
            logical_bindings_identity: identity,
            aliases: self.aliases.with_inserted(
                binder,
                NamedAuthority {
                    fact: derived.clone(),
                    occurrence,
                },
            ),
            occupied: self
                .occupied
                .without_key(&previous.occurrence)
                .with_inserted(occurrence, binder),
        })
    }
}

impl PartialEq for NamedAuthorities {
    fn eq(&self, other: &Self) -> bool {
        self.identity == other.identity
    }
}
impl Eq for NamedAuthorities {}
impl PartialOrd for NamedAuthorities {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for NamedAuthorities {
    fn cmp(&self, other: &Self) -> Ordering {
        self.identity.cmp(&other.identity)
    }
}
impl Hash for NamedAuthorities {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.identity.hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::Variable;

    fn name(number: u64) -> AuthorityId {
        AuthorityId::from_variable(Variable(number))
    }
    use crate::kernel::{Address, MutexIdentity, MutexUseIdentity, ResourceContext};

    fn authority(epoch: u64) -> ResourceFact {
        ResourceFact::own(Resource::MutexLive(MutexIdentity {
            epoch: Some(epoch),
            mutex: Address::symbolic(Variable(400)),
        }))
    }

    fn use_authority(epoch: u64, mutex: Variable) -> ResourceFact {
        ResourceFact::own(Resource::MutexUse(MutexUseIdentity {
            protected: None,
            binding: None,
            initialization: Some(epoch),
            mutex: Address::symbolic(mutex),
        }))
    }

    #[test]
    fn checked_use_transport_requires_the_named_source_and_exact_derived_share() {
        let source = authority(1);
        let other = authority(2);
        let derived = use_authority(1, Variable(400));
        let mut state = ExecutionState::new();
        state.resources = ResourceContext::new().unchecked_with_fact(source.clone());
        let named = NamedAuthorities::new()
            .bind(name(1), &source, &state)
            .unwrap();
        state.resources = ResourceContext::new().unchecked_with_fact(derived.clone());
        assert_eq!(
            named.transport_checked_use(name(1), &other, &derived, &state),
            Err(NamedAuthorityError::MismatchedAuthority)
        );
        assert_eq!(
            named
                .transport_checked_use(name(1), &source, &use_authority(2, Variable(400)), &state,),
            Err(NamedAuthorityError::MismatchedAuthority)
        );
        assert_eq!(
            named
                .transport_checked_use(name(1), &source, &use_authority(1, Variable(401)), &state,),
            Err(NamedAuthorityError::MismatchedAuthority)
        );
        let moved = named
            .transport_checked_use(name(1), &source, &derived, &state)
            .unwrap();
        assert_eq!(moved.resolve(name(1), &state), Some(&derived));
        assert_ne!(moved, named);
        assert!(!moved.same_logical_bindings(&named));
        state.resources = ResourceContext::new();
        assert_eq!(moved.resolve(name(1), &state), None);
        assert_eq!(
            named.transport_checked_use(name(1), &source, &derived, &state),
            Err(NamedAuthorityError::NotUniquelyOwned)
        );
    }

    #[test]
    fn aliases_require_exact_unique_live_mutex_authority() {
        let fact = authority(1);
        let mut state = ExecutionState::new();
        let empty = NamedAuthorities::new();
        assert_eq!(
            empty.bind(name(1), &fact, &state),
            Err(NamedAuthorityError::NotUniquelyOwned)
        );
        state.resources = ResourceContext::new().unchecked_with_fact(fact.clone());
        let named = empty.bind(name(1), &fact, &state).unwrap();
        assert_eq!(named.resolve(name(1), &state), Some(&fact));
        assert_eq!(named.resolve(name(2), &state), None);
        assert_eq!(
            named.bind(name(2), &fact, &state),
            Err(NamedAuthorityError::AlreadyNamed)
        );
        assert_eq!(
            named.bind(name(1), &fact, &state),
            Err(NamedAuthorityError::AlreadyBound)
        );
        assert_eq!(
            named.bind(name(2), &authority(2), &state),
            Err(NamedAuthorityError::NotUniquelyOwned)
        );
        let token = ResourceFact::own(Resource::Token {
            name: "other".into(),
            arguments: vec![].into(),
        });
        assert_eq!(
            named.bind(name(2), &token, &state),
            Err(NamedAuthorityError::NotExclusiveAuthority)
        );
        state.resources = ResourceContext::new().unchecked_with_fact(fact.clone());
        assert_eq!(named.resolve(name(1), &state), None);
        assert_eq!(named.forget(name(1)).resolve(name(1), &state), None);
        let rebound = named.rebind_existing_exact(name(1), &fact, &state).unwrap();
        assert_eq!(rebound.resolve(name(1), &state), Some(&fact));
        assert_ne!(named, rebound);
        assert!(named.same_logical_bindings(&rebound));
        let other_guard = authority(2);
        state.resources = ResourceContext::new().unchecked_with_fact(other_guard.clone());
        assert_eq!(
            rebound.rebind_existing_exact(name(1), &other_guard, &state),
            Err(NamedAuthorityError::MismatchedAuthority)
        );
        let different = NamedAuthorities::new()
            .bind(name(1), &other_guard, &state)
            .unwrap();
        assert!(!rebound.same_logical_bindings(&different));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/named_authority/tests.rs");
    }
}
