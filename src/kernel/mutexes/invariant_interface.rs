//! The declaration-level protected assertion, without acquisition observations.

use super::*;
use crate::kernel::{ResourceDescription, ResourceInstance};

/// This description grants no ownership and retains neither an instance binder
/// nor its observed fields. Initialization identity and use authority must be
/// supplied separately before an abstract acquisition can use such an interface.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct MutexInvariantInterface {
    description: ResourceDescription,
    mutex: Address,
}

impl MutexInvariantInterface {
    /// Initialization authenticates the protected assertion from an owned
    /// instance; the initialization itself is the source of the association.
    pub(super) fn check_definition(
        instance: &ResourceInstance,
        mutex: &Address,
        definition: &crate::kernel::CompositeResourceDefinition,
    ) -> Result<Self, &'static str> {
        if definition.name() != instance.name()
            || definition.instance_field_schema() != Some(instance.schema())
            || definition.parameters().len() != instance.arguments().len()
            || definition
                .parameters()
                .iter()
                .zip(instance.arguments())
                .any(|(parameter, argument)| {
                    argument
                        .as_program_value()
                        .map(|value| value.program_type())
                        != Some(parameter.program_type())
                })
        {
            return Err("selected mutex resource does not match its declaration");
        }
        // The mutex outlives the call that lent the memory, so the lender
        // could write or free what a later lock still views.
        if definition.nests_a_view {
            return Err(
                "the resource a mutex protects must own everything it describes: a resource inside it has a `views`, and the mutex would keep that borrow after the call that lent the memory",
            );
        }
        Ok(Self {
            description: ResourceDescription::from_instance(instance),
            mutex: mutex.clone(),
        })
    }

    pub(super) fn description(&self) -> &ResourceDescription {
        &self.description
    }

    pub(super) fn mutex(&self) -> &Address {
        &self.mutex
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        ProgramType, ResourceContext, ResourceFieldSchema, ResourceFieldType, Variable, int32,
    };
    use std::collections::BTreeMap;

    fn instance(identity: u64, value: u32) -> ResourceInstance {
        ResourceInstance::new(
            crate::kernel::InstanceId::from_variable(Variable(identity)),
            "counter_state".into(),
            vec![crate::kernel::test_terms::int32_pointer(Address::symbolic(Variable(70))).into()]
                .into(),
            ResourceFieldSchema::new(vec![(
                "value".into(),
                ResourceFieldType::Program(ProgramType::Int32),
            )])
            .unwrap(),
            vec![int32(value).into()].into(),
        )
        .unwrap()
    }

    fn address() -> Address {
        Address::symbolic(Variable(70)).offset_by_bytes(8)
    }

    fn definitions() -> BTreeMap<String, crate::kernel::CompositeResourceDefinition> {
        let definition = crate::kernel::CompositeResourceDefinition::new(
            "counter_state",
            vec![crate::kernel::ProgramParameter::new(
                "p",
                ProgramType::Int32.ptr(),
            )],
            None,
            false,
            vec![],
            vec![],
        )
        .with_instance_schema(Some(instance(1, 0).schema().clone()));
        BTreeMap::from([("counter_state".into(), definition)])
    }

    #[test]
    fn publication_requires_owned_state_and_preserves_its_type() {
        let assumptions = PureFactContext::new();
        let resource = instance(1, 7);
        let definitions = definitions();
        let context = MutexContext::new(
            ExecutionState::new().with_resource_context(
                ResourceContext::new()
                    .unchecked_with_fact(ResourceFact::own(Resource::Instance(resource.clone()))),
            ),
        );
        let mutex = Address::symbolic(Variable(99));
        let published = context
            .publish_declared(&mutex, resource.identity(), &definitions, &assumptions, 40)
            .unwrap();
        assert_eq!(
            published
                .state
                .mutex_ledger
                .as_ref()
                .unwrap()
                .protected_type(&mutex),
            Some(&ResourceDescription::from_instance(&resource))
        );
        assert!(
            published
                .publish_declared(
                    &address(),
                    resource.identity(),
                    &definitions,
                    &assumptions,
                    40
                )
                .is_err()
        );
        let (held, guard) = published.acquire(&mutex, &assumptions).unwrap();
        let released = held
            .release(
                guard,
                ResourceFact::own(Resource::Instance(resource.clone())),
                &assumptions,
            )
            .unwrap();
        let recovered = released.destroy(&mutex, &assumptions).unwrap();
        assert!(
            recovered
                .state
                .resources
                .owned_instance(resource.identity())
                .is_some()
        );
    }

    #[test]
    fn publication_rejects_unchecked_or_mismatched_schemas() {
        let assumptions = PureFactContext::new();
        let resource = instance(1, 7);
        let context = MutexContext::new(
            ExecutionState::new().with_resource_context(
                ResourceContext::new()
                    .unchecked_with_fact(ResourceFact::own(Resource::Instance(resource.clone()))),
            ),
        );
        assert!(
            context
                .publish_declared(
                    &address(),
                    resource.identity(),
                    &BTreeMap::new(),
                    &assumptions,
                    40
                )
                .is_err()
        );
        let mut definitions = definitions();
        let definition = definitions.remove("counter_state").unwrap();
        let wrong_schema = ResourceFieldSchema::new(vec![(
            "different".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        definitions.insert(
            "counter_state".into(),
            definition.with_instance_schema(Some(wrong_schema)),
        );
        assert!(
            context
                .publish_declared(
                    &address(),
                    resource.identity(),
                    &definitions,
                    &assumptions,
                    40
                )
                .is_err()
        );
    }

    fn check(instance: &ResourceInstance) -> Result<MutexInvariantInterface, &'static str> {
        MutexInvariantInterface::check_definition(
            instance,
            &address(),
            &definitions()["counter_state"],
        )
    }

    #[test]
    fn invariant_interface_retains_parameters_but_not_observed_values_or_binders() {
        let first = check(&instance(1, 10)).unwrap();
        let later = check(&instance(2, 20)).unwrap();
        assert_eq!(first, later);
        assert_eq!(
            first.description(),
            &ResourceDescription::from_instance(&instance(1, 20))
        );
    }

    #[test]
    fn invariant_interface_checks_family_and_parameters() {
        let resource = instance(1, 10);
        let mut malformed = resource.clone();
        malformed.arguments = vec![int32(0).into()].into();
        assert!(check(&malformed).is_err());
        malformed.arguments = vec![].into();
        assert!(check(&malformed).is_err());
        let mut wrong_family = resource;
        wrong_family.name = "other_state".into();
        assert!(check(&wrong_family).is_err());
    }

    #[test]
    fn declared_publication_requires_owned_folded_instance_and_escrows_it() {
        let assumptions = PureFactContext::new();
        let resource = instance(1, 10);
        let empty = MutexContext::new(ExecutionState::new());
        assert!(
            empty
                .publish_declared(
                    &address(),
                    resource.identity(),
                    &definitions(),
                    &assumptions,
                    40
                )
                .is_err()
        );
        let fact = ResourceFact::own(Resource::Instance(resource.clone()));
        let context = MutexContext::new(
            ExecutionState::new()
                .with_resource_context(ResourceContext::new().unchecked_with_fact(fact.clone())),
        );
        let published = context
            .publish_declared(
                &address(),
                resource.identity(),
                &definitions(),
                &assumptions,
                40,
            )
            .unwrap();
        assert!(
            !published
                .state
                .resources
                .contains_exact_representation(&fact)
        );
        let (held, _) = published.acquire(&address(), &assumptions).unwrap();
        assert!(held.state.resources.contains_exact_representation(&fact));
    }
    fn published() -> (MutexContext, ResourceFact) {
        let resource = instance(1, 10);
        let fact = ResourceFact::own(Resource::Instance(resource.clone()));
        let context = MutexContext::new(
            ExecutionState::new()
                .with_resource_context(ResourceContext::new().unchecked_with_fact(fact.clone())),
        );
        (
            context
                .publish_declared(
                    &address(),
                    resource.identity(),
                    &definitions(),
                    &PureFactContext::new(),
                    40,
                )
                .unwrap(),
            fact,
        )
    }

    fn binding(context: &MutexContext) -> Arc<InitializedMutexInterface> {
        context
            .state
            .mutex_ledger
            .as_ref()
            .unwrap()
            .get(&address())
            .unwrap()
            .interface()
            .unwrap()
            .clone()
    }

    #[test]
    fn declared_release_accepts_owned_replacement_with_the_full_description() {
        let assumptions = PureFactContext::new();
        let (published, original) = published();
        let replacement = ResourceFact::own(Resource::Instance(instance(2, 99)));
        let (mut held, guard) = published.acquire(&address(), &assumptions).unwrap();
        held.state.resources = held
            .state
            .resources
            .clone()
            .without_fact(&original, &assumptions)
            .unwrap()
            .try_compose_with_facts_delaying_normalization([replacement.clone()], &assumptions)
            .unwrap();
        let released = held
            .release(guard, replacement.clone(), &assumptions)
            .unwrap();
        assert!(
            !released
                .state
                .resources
                .contains_exact_representation(&replacement)
        );
        assert!(Arc::ptr_eq(&binding(&published), &binding(&released)));
        let (acquired, _) = released.acquire(&address(), &assumptions).unwrap();
        assert!(
            acquired
                .state
                .resources
                .contains_exact_representation(&replacement)
        );
        assert!(
            !acquired
                .state
                .resources
                .contains_exact_representation(&original)
        );
    }

    #[test]
    fn declared_release_requires_evidence_for_equal_description_arguments() {
        let assumptions = PureFactContext::new();
        let (published, original) = published();
        let mut replacement = instance(2, 99);
        let other = Address::symbolic(Variable(71));
        replacement.arguments =
            vec![crate::kernel::test_terms::int32_pointer(other.clone()).into()].into();
        let replacement = ResourceFact::own(Resource::Instance(replacement));
        let (mut held, guard) = published.acquire(&address(), &assumptions).unwrap();
        held.state.resources = held
            .state
            .resources
            .clone()
            .without_fact(&original, &assumptions)
            .unwrap()
            .try_compose_with_facts_delaying_normalization([replacement.clone()], &assumptions)
            .unwrap();
        assert_eq!(
            held.release(
                MutexGuard {
                    mutex: guard.mutex.clone(),
                    initialization: guard.initialization,
                    epoch: guard.epoch,
                },
                replacement.clone(),
                &assumptions
            )
            .err(),
            Some(MutexTransitionError::MismatchedInvariant {
                required: original,
                supplied: replacement.clone(),
            })
        );
        let equality = assumptions.assume_condition(
            crate::kernel::StoredConditionTerm::written_pointer_equal(
                &crate::kernel::Pointer::new(
                    Address::symbolic(Variable(70)),
                    ProgramType::Int32.ptr(),
                ),
                &crate::kernel::Pointer::new(other, ProgramType::Int32.ptr()),
            ),
            true,
        );
        let released = held.release(guard, replacement.clone(), &equality).unwrap();
        let (acquired, _) = released.acquire(&address(), &equality).unwrap();
        assert!(
            acquired
                .state
                .resources
                .contains_exact_representation(&replacement)
        );
    }

    #[test]
    fn declared_release_checks_schema_arguments_family_and_actual_ownership() {
        let assumptions = PureFactContext::new();
        let (published, original) = published();
        // An equal description alone is insufficient: this instance is not owned.
        let absent = ResourceFact::own(Resource::Instance(instance(2, 99)));
        let (held, guard) = published.acquire(&address(), &assumptions).unwrap();
        assert_eq!(
            held.release(guard, absent.clone(), &assumptions).err(),
            Some(MutexTransitionError::MissingInvariant(absent))
        );
        let mut wrong_family = instance(2, 99);
        wrong_family.name = "other_state".into();
        let mut wrong_arguments = instance(2, 99);
        wrong_arguments.arguments =
            vec![crate::kernel::test_terms::int32_pointer(Address::symbolic(Variable(71))).into()]
                .into();
        let mut wrong_schema = instance(2, 99);
        wrong_schema.schema = ResourceFieldSchema::new(vec![(
            "other".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        for candidate in [wrong_family, wrong_arguments, wrong_schema] {
            let (mut held, guard) = published.acquire(&address(), &assumptions).unwrap();
            let candidate = ResourceFact::own(Resource::Instance(candidate));
            held.state.resources = held
                .state
                .resources
                .clone()
                .unchecked_with_fact(candidate.clone());
            assert_eq!(
                held.release(guard, candidate.clone(), &assumptions).err(),
                Some(MutexTransitionError::MismatchedInvariant {
                    required: original.clone(),
                    supplied: candidate,
                })
            );
        }
    }

    #[test]
    fn initialized_interface_survives_exchange_but_not_reinitialization() {
        let assumptions = PureFactContext::new();
        let (published, fact) = published();
        let original = binding(&published);
        let ledger = published.state.mutex_ledger.as_ref().unwrap();
        assert_eq!(
            original.initialization,
            ledger.get(&address()).unwrap().initialization().0
        );
        let (held, guard) = published.acquire(&address(), &assumptions).unwrap();
        assert!(Arc::ptr_eq(&original, &binding(&held)));
        let released = held.release(guard, fact, &assumptions).unwrap();
        assert!(Arc::ptr_eq(&original, &binding(&released)));
        ledger
            .check_protocol_state_since(released.state.mutex_ledger.as_ref().unwrap())
            .unwrap();
        let destroyed = released.destroy(&address(), &assumptions).unwrap();
        assert!(destroyed.state.mutex_ledger.is_none());
        // Both initialization paths must accept the state after the last
        // initialization was destroyed, without rebuilding the context.
        let empty = destroyed.initialize_empty(address(), 40).unwrap();
        assert!(
            empty
                .state
                .mutex_ledger
                .as_ref()
                .unwrap()
                .get(&address())
                .unwrap()
                .interface()
                .is_none()
        );

        let republished = destroyed
            .publish_declared(
                &address(),
                crate::kernel::InstanceId::from_variable(crate::kernel::Variable(1)),
                &definitions(),
                &assumptions,
                40,
            )
            .unwrap();
        let replacement = binding(&republished);
        assert_eq!(original.declaration, replacement.declaration);
        assert_ne!(original.initialization, replacement.initialization);
        assert!(!Arc::ptr_eq(&original, &replacement));
    }

    #[test]
    fn loop_continuity_rejects_replaced_or_removed_interface_binding() {
        let (published, _) = published();
        let before = published.state.mutex_ledger.as_ref().unwrap();
        for replacement in [None, Some(Arc::new((*binding(&published)).clone()))] {
            let mut entry = before.get(&address()).unwrap().clone();
            let MutexEntry::Unlocked { interface, .. } = &mut entry else {
                unreachable!()
            };
            *interface = replacement;
            let next = before.with_inserted(address(), entry);
            assert_eq!(
                before.check_protocol_state_since(&next),
                Err(MutexProtocolMismatch::State)
            );
        }
    }

    #[test]
    fn preserving_use_calls_bind_concrete_interface_through_nested_reborrows() {
        use crate::kernel::borrows::mutex_calls::MutexUseCallTransfer;
        let assumptions = PureFactContext::new();
        let (published, payload) = published();
        let protocols = published.state.mutex_ledger.as_ref().unwrap();
        let owner = protocols.live_resource(&address()).unwrap();
        let borrows = BorrowLedger::new();
        let caller = borrows.fresh_participant().unwrap();
        let helper = borrows.fresh_participant().unwrap();
        let nested = borrows.fresh_participant().unwrap();
        let mut transfer = MutexUseCallTransfer::prepare(
            &borrows,
            caller,
            helper,
            &published.state.resources,
            &owner,
            &assumptions,
        )
        .unwrap();
        transfer.bind_interface(protocols).unwrap();
        transfer.recheck_entry(&borrows).unwrap();
        let usage = transfer
            .ledger
            .mutex_use_resource(transfer.usage, helper)
            .unwrap();
        assert!(binding(&published).matches_use(&usage));
        assert!(
            !transfer
                .callee_resources
                .contains_exact_representation(&payload)
        );
        assert!(
            !transfer
                .callee_resources
                .contains_exact_representation(&owner)
        );
        let mut child = MutexUseCallTransfer::prepare(
            &transfer.ledger,
            helper,
            nested,
            &transfer.callee_resources,
            &usage,
            &assumptions,
        )
        .unwrap();
        child.bind_interface(protocols).unwrap();
        let child_use = child
            .ledger
            .mutex_use_resource(child.usage, nested)
            .unwrap();
        assert!(binding(&published).matches_use(&child_use));
        let returned_child = child
            .finish(
                &child.ledger,
                nested,
                &child.callee_resources,
                &[],
                &assumptions,
            )
            .unwrap();
        let mut evidence = vec![child.entry_transition.clone()];
        evidence.extend(returned_child.exit_transitions);
        let returned = transfer
            .finish(
                &returned_child.ledger,
                helper,
                &returned_child.caller_resources,
                &evidence,
                &assumptions,
            )
            .unwrap();
        assert!(
            returned
                .caller_resources
                .contains_exact_representation(&owner)
        );
        assert!(
            !returned
                .caller_resources
                .contains_exact_representation(&payload)
        );
    }

    #[test]
    fn use_call_interface_rejects_stale_initialization_and_binding_erasure() {
        use crate::kernel::borrows::mutex_calls::MutexUseCallTransfer;
        let assumptions = PureFactContext::new();
        let (first, _) = published();
        let (replacement, _) = published();
        let first_protocols = first.state.mutex_ledger.as_ref().unwrap();
        let owner = first_protocols.live_resource(&address()).unwrap();
        let borrows = BorrowLedger::new();
        let caller = borrows.fresh_participant().unwrap();
        let helper = borrows.fresh_participant().unwrap();
        let mut transfer = MutexUseCallTransfer::prepare(
            &borrows,
            caller,
            helper,
            &first.state.resources,
            &owner,
            &assumptions,
        )
        .unwrap();
        assert!(
            transfer
                .bind_interface(replacement.state.mutex_ledger.as_ref().unwrap())
                .is_err()
        );
        transfer.bind_interface(first_protocols).unwrap();
        transfer.bind_interface(first_protocols).unwrap();
        let empty = MutexContext::new(ExecutionState::new());
        assert!(
            transfer
                .bind_interface(empty.state.mutex_ledger.as_ref().unwrap())
                .is_err()
        );
        // Failed rebinding leaves the original checked call usable.
        transfer
            .finish(
                &transfer.ledger,
                helper,
                &transfer.callee_resources,
                &[],
                &assumptions,
            )
            .unwrap();
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/mutexes/invariant_interface/tests.rs");
    }
}
