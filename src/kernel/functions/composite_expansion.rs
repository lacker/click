//! Expanding composite resources into their member facts and instantiating composite and population propositions at a state.

use super::*;
use crate::kernel::ContractEntryRefusal;

/// Whether a composite fact names the base of `pointer` among its pointer
/// arguments by structure: the same pointer, or one that `pointer` is a
/// constant offset from.
pub(super) fn composite_names_pointer_base(composite: &ResourceFact, pointer: &Address) -> bool {
    let Resource::Composite { arguments, .. } = composite.resource() else {
        return false;
    };
    arguments.iter().any(|argument| {
        let crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(argument)) = argument
        else {
            return false;
        };
        argument.address() == pointer
            || pointer
                .shared_element_index_from_base_with_width(argument.address(), 1)
                .is_some()
    })
}

pub(super) fn expand_composite_resource_context(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Result<(ResourceContext, Vec<ResourceFact>), ContractEntryRefusal> {
    let mut expanded = context.clone();
    let mut composites = Vec::new();
    let roots = context.composite_facts().cloned().collect::<Vec<_>>();
    for root in roots {
        expanded = expand_composite_resource_tree(
            &expanded,
            &root,
            definitions,
            at,
            assumptions,
            &[],
            &mut composites,
        )?;
    }
    Ok((expanded, composites))
}

pub(super) fn expand_composite_resource_tree(
    context: &ResourceContext,
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
    ancestors: &[String],
    composites: &mut Vec<ResourceFact>,
) -> Result<ResourceContext, ContractEntryRefusal> {
    if !context.facts().contains(composite) {
        return Ok(context.clone());
    }
    let Resource::Composite { name, .. } = composite.resource() else {
        return Ok(context.clone());
    };
    let definition = &definitions[definitions
        .binary_search_by(|definition| {
            crate::instrumentation::record_deterministic_work(1);
            definition.name().cmp(name)
        })
        .map_err(|_| {
            ContractEntryRefusal::Internal(format!("missing definition of composite `{name}`"))
        })?];
    if definition.is_recursive() && ancestors.iter().any(|ancestor| ancestor == name) {
        return Ok(context.clone());
    }
    let (mut expanded, children, _) = checked_expand_composite_resource_fact_with_children(
        context,
        composite,
        definitions,
        Some(at),
        assumptions,
    )?;
    if expanded.facts().contains(composite) {
        return Ok(expanded);
    }
    composites.push(composite.clone());
    let mut child_ancestors = ancestors.to_vec();
    child_ancestors.push(name.clone());
    for child in children {
        if matches!(child.resource(), Resource::Composite { .. }) {
            expanded = expand_composite_resource_tree(
                &expanded,
                &child,
                definitions,
                at,
                assumptions,
                &child_ancestors,
                composites,
            )?;
        }
    }
    Ok(expanded)
}

pub(in crate::kernel) fn expand_all_composite_resource_facts_and_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<(ResourceContext, Vec<Proposition>)> {
    checked_expand_all_composite_resource_facts_and_propositions_at_state(
        context,
        definitions,
        state,
        assumptions,
    )
    .ok()
}

pub(in crate::kernel) fn checked_expand_all_composite_resource_facts_and_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<(ResourceContext, Vec<Proposition>), ContractEntryRefusal> {
    expand_composite_body_propositions_at_state(context, definitions, state, assumptions, None)
}

/// The facts a call can publish from folded resources returned to its caller.
pub(super) fn returned_composite_body_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    let mut anonymous_witnesses = Vec::new();
    let (_, propositions) = expand_composite_body_propositions_at_state(
        context,
        definitions,
        state,
        assumptions,
        Some(&mut anonymous_witnesses),
    )
    .ok()?;
    let witnesses = PrivateResourceWitnesses::new(
        anonymous_witnesses,
        context.facts().iter().map(ResourceFact::resource),
    );
    Some(
        propositions
            .into_iter()
            .map(|fact| witnesses.close(fact))
            .collect(),
    )
}

/// A folded resource's witnesses are private unless the resource description
/// already names them among its arguments.
pub(in crate::kernel) struct PrivateResourceWitnesses(Vec<AnonymousResourceWitness>);

impl PrivateResourceWitnesses {
    pub(in crate::kernel) fn new<'a>(
        mut witnesses: Vec<AnonymousResourceWitness>,
        visible_resources: impl IntoIterator<Item = &'a Resource>,
    ) -> Self {
        if !witnesses.is_empty() {
            let mut visible = BTreeSet::new();
            for resource in visible_resources {
                crate::kernel::reasoning::collect_resource_bitvector_variables(
                    resource,
                    &mut visible,
                );
            }
            let mut seen = BTreeSet::new();
            witnesses.retain(|witness| {
                !visible.contains(&witness.variable) && seen.insert(witness.variable)
            });
        }
        Self(witnesses)
    }

    pub(in crate::kernel) fn close(&self, mut fact: Proposition) -> Proposition {
        // Composition backs separation queries for the actual owned cells.
        if self.0.is_empty() || matches!(fact, Proposition::ResourceComposition(_)) {
            return fact;
        }
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::collect_proposition_bitvector_variables(&fact, &mut variables);
        for witness in self.0.iter().rev() {
            if variables.contains(&witness.variable)
                && let Some(closed) = crate::kernel::quantifiers::close_exists(
                    witness.name.clone(),
                    witness.variable,
                    crate::kernel::Sort::ProgramPointer(witness.program_type),
                    &fact,
                )
            {
                fact = closed;
            }
        }
        fact
    }
}

fn expand_composite_body_propositions_at_state(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
    mut anonymous_witnesses: Option<&mut Vec<AnonymousResourceWitness>>,
) -> Result<(ResourceContext, Vec<Proposition>), ContractEntryRefusal> {
    let at = state.program_point();
    let (prepared, mut controls) =
        expand_checked_authority_controls(context, definitions, state, assumptions)?;
    let (expanded, composites) =
        expand_composite_resource_context(&prepared, definitions, &at, assumptions)?;
    controls.extend(composites);
    let mut propositions = Vec::new();
    // `assumptions` extended by `propositions[..extended]`: each composite's
    // facts are evaluated under every proposition before them, and the
    // context grows by the new ones instead of being rebuilt per composite.
    let mut fact_assumptions = assumptions.clone();
    let mut extended = 0;
    for composite in controls {
        let name = match composite.resource() {
            Resource::Composite { name, .. } => name,
            _ => {
                return Err(ContractEntryRefusal::Internal(
                    "expected an opened composite".into(),
                ));
            }
        };
        let internal =
            |detail| ContractEntryRefusal::Internal(format!("composite `{name}`: {detail}"));
        // Preserve the bounds of each declared leaf before adjacent resources
        // normalize into a larger range. The proof can cite either slice.
        let loadable = evaluate_composite_resource_loadable_propositions(
            &composite,
            definitions,
            &at,
            assumptions,
        )
        .ok_or_else(|| internal("could not establish the loadability of its declared members"))?;
        propositions.extend(loadable);
        let relations = if let Resource::Composite { name, .. } = composite.resource()
            && let Some(definition) = definitions
                .iter()
                .find(|definition| definition.name() == name)
            && definition
                .contains()
                .iter()
                .any(|child| matches!(child.term(), ResourceTerm::PopulationAuthority { .. }))
        {
            let (children, _) = state
                .checked_authority_wrapper_body(&composite, definition, assumptions)
                .map_err(|reason| {
                    ContractEntryRefusal::Internal(format!(
                        "could not read the authority carried by composite `{name}`: {reason}",
                    ))
                })?;
            let child_context = ResourceContext::new_with_equalities(assumptions)
                .install_established_partition(
                    coalesce_written_resource_descriptions(children.clone(), assumptions),
                    assumptions,
                )
                .map_err(|_| internal("could not compose the checked authority members"))?
                .0;
            let mut relations = vec![Proposition::ResourceComposition(child_context)];
            for child in children {
                if let Some(owned) = child.owned_resource() {
                    relations.push(Proposition::ResourceContains {
                        parent: Box::new(composite.resource().clone()),
                        child: Box::new(owned.clone()),
                    });
                }
            }
            relations
        } else {
            composite_resource_relation_propositions(
                &composite,
                definitions,
                &at,
                assumptions,
                anonymous_witnesses.as_deref_mut(),
            )
            .ok_or_else(|| internal("could not establish its declared member relationships"))?
        };
        propositions.extend(relations);
        fact_assumptions =
            assumptions_with_propositions(&fact_assumptions, &propositions[extended..]);
        extended = propositions.len();
        // Evaluate declared facts at the same point as the expanded body.
        let instantiated = instantiate_composite_resource_facts_in_state(
            &composite,
            definitions,
            state.clone(),
            &expanded,
            &fact_assumptions,
            anonymous_witnesses.as_deref_mut(),
        )
        .ok_or_else(|| internal("could not evaluate a declared fact over its checked body"))?;
        propositions.extend(instantiated.propositions);
    }
    Ok((expanded, propositions))
}

pub(in crate::kernel) fn evaluate_resource_population_fact_propositions(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    checked_evaluate_resource_population_fact_propositions(context, definitions, state, assumptions)
        .ok()
}

pub(in crate::kernel) fn checked_evaluate_resource_population_fact_propositions(
    context: &ResourceContext,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<Proposition>, ContractEntryRefusal> {
    let mut populations = BTreeSet::<(String, ResourceArguments)>::new();
    for fact in context.facts() {
        let (name, arguments) = match fact.resource() {
            Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp | Resource::Star(_) => {
                continue;
            }
            Resource::Composite { name, arguments } | Resource::Token { name, arguments } => {
                (name, arguments)
            }
            Resource::Memory(_)
            | Resource::PopulationAuthority(_)
            | Resource::Instance(_)
            | Resource::ConditionalMutexGuard(_)
            | Resource::MutexGuard(_)
            | Resource::MutexLive(_)
            | Resource::MutexUse(_)
            | Resource::Publication(_)
            | Resource::Iterated(_) => continue,
        };
        if fact.is_own() {
            populations.insert((name.clone(), arguments.clone()));
        }
    }
    let mut propositions = Vec::<Proposition>::new();
    for (name, arguments) in populations {
        let Some(definition) = definitions
            .iter()
            .find(|definition| definition.name() == name)
        else {
            continue;
        };
        let internal =
            |detail| ContractEntryRefusal::Internal(format!("population of `{name}`: {detail}"));
        if definition.parameters().len() != arguments.len() {
            return Err(internal(
                "the number of arguments differs from the definition",
            ));
        }
        // Resource expansion checks ownership relations, but a composite's
        // declared pure facts must also be checked from the kernel-side body
        // state. A body with no facts has no additional proposition to
        // validate here.
        if definition.facts().is_empty() {
            continue;
        }
        let body_active = {
            let mut population_state = state.clone();
            for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
                let argument = argument
                    .as_program_value()
                    .ok_or_else(|| internal("an argument is not a program value"))?;
                if parameter.program_type() != argument.program_type() {
                    return Err(internal("an argument has the wrong type"));
                }
                population_state.locals.set_typed(
                    parameter.binding_name().clone(),
                    argument.clone(),
                    parameter.program_type(),
                );
            }
            bind_composite_witnesses(
                definition,
                &arguments.native_values(),
                &mut population_state,
                assumptions,
            )
            .ok_or_else(|| internal("could not bind the resource witnesses"))?;
            let mut budget = ExecutionBudget::beside_live_state();
            let evaluation_assumptions = assumptions
                .clone()
                .allow_symbolic_contract_loads()
                .prefer_symbolic_external_loads()
                // Opening a held composite assumes the body its fold established.
                .assume_entry_clause_spans()
                .assume_held_resource_domains();
            match evaluate_composite_resource_body_condition(
                definition,
                &population_state,
                &evaluation_assumptions,
                &mut budget,
            ) {
                Some(active) => active,
                None => continue,
            }
        };
        let mut population_state = state.clone();
        for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
            let argument = argument
                .as_program_value()
                .ok_or_else(|| internal("an argument is not a program value"))?;
            if parameter.program_type() != argument.program_type() {
                return Err(internal("an argument has the wrong type"));
            }
            population_state.locals.set_typed(
                parameter.binding_name().clone(),
                argument.clone(),
                parameter.program_type(),
            );
        }
        bind_composite_witnesses(
            definition,
            &arguments.native_values(),
            &mut population_state,
            assumptions,
        )
        .ok_or_else(|| internal("could not bind the resource witnesses"))?;
        let mut budget = ExecutionBudget::beside_live_state();
        let evaluation_assumptions = assumptions
            .clone()
            .allow_symbolic_contract_loads()
            .prefer_symbolic_external_loads()
            // Opening a held composite assumes the body its fold established.
            .assume_entry_clause_spans()
            .assume_held_resource_domains();
        if !body_active {
            continue;
        }
        // Definition facts are justified by the population body, even while
        // that body is opaque in the surface proof context. Expose the body
        // only in this kernel-local state so heap-dependent invariants can
        // discharge their own loadability obligations.
        if definition
            .contains()
            .iter()
            .any(|child| matches!(child.term(), ResourceTerm::PopulationAuthority { .. }))
        {
            let head = ResourceFact::own(Resource::Composite {
                name: name.clone(),
                arguments: arguments.clone(),
            });
            let (projected, _) = population_state
                .checked_authority_wrapper_projection(&head, definition, &evaluation_assumptions)
                .map_err(|reason| {
                    ContractEntryRefusal::Internal(format!(
                        "could not project the population of `{name}`: {reason}",
                    ))
                })?;
            population_state.resources = projected;
        } else {
            for (index, contained) in definition.contains().iter().enumerate() {
                let body_resource = evaluate_function_resource_spec(
                    &population_state,
                    contained,
                    &evaluation_assumptions,
                    &mut budget,
                )
                .map_err(|limit| {
                    ContractEntryRefusal::from_limit(
                        &format!(
                            "could not lower member {} of population `{name}`",
                            index + 1
                        ),
                        limit,
                    )
                })?
                .map_err(|error| {
                    ContractEntryRefusal::from_resource_error(
                        &format!(
                            "could not evaluate member {} of population `{name}`",
                            index + 1
                        ),
                        &error,
                    )
                })?;
                if !population_state
                    .resources
                    .satisfies_fact(&body_resource, &evaluation_assumptions)
                {
                    population_state.resources = population_state
                        .resources
                        .install_established_partition([body_resource], &evaluation_assumptions)
                        .map_err(|_| internal("could not compose a checked population member"))?
                        .0;
                }
            }
        }
        let mut fact_assumptions = assumptions.clone();
        let mut pending = definition.facts().iter().enumerate().collect::<Vec<_>>();
        while !pending.is_empty() {
            let mut next_pending = Vec::new();
            let mut made_progress = false;
            for (fact_index, population_fact) in pending {
                let evaluation_assumptions = fact_assumptions
                    .clone()
                    .allow_symbolic_contract_loads()
                    .prefer_symbolic_external_loads()
                    // Opening a held composite assumes the body its fold established.
                    .assume_entry_clause_spans()
                    .assume_held_resource_domains();
                // Resource-definition loadability facts are symbolic summaries;
                // their owning range supplies the concrete validity check when
                // the resource is used. Do not turn an unconstrained summary
                // endpoint into a failed definition during population setup.
                let paths = lower_spec_proposition_at_state_without_range_guards(
                    &population_state,
                    population_fact,
                    None,
                    &evaluation_assumptions,
                    &mut budget,
                )
                .map_err(|limit| {
                    ContractEntryRefusal::from_limit(
                        &format!(
                            "could not lower fact {} of population `{name}`",
                            fact_index + 1
                        ),
                        limit,
                    )
                })?;
                let [path] = paths.as_slice() else {
                    next_pending.push((fact_index, population_fact));
                    continue;
                };
                if !path.obligations.iter().all(|obligation| {
                    if required_obligation_is_exactly_discharged(
                        &fact_assumptions,
                        obligation.proposition(),
                    ) {
                        return true;
                    }
                    let Proposition::MemoryLoadable {
                        memory: obligation_memory,
                        base,
                        bytes,
                        wide: false,
                        ..
                    } = obligation.proposition()
                    else {
                        return false;
                    };
                    memory_states_proven_equal_at_pointer(
                        obligation_memory,
                        population_state.memory(),
                        base,
                        &fact_assumptions,
                    ) && bytes.as_const().is_some_and(|bytes| {
                        resource_context_has_read(
                            population_state.resources(),
                            base,
                            bytes,
                            &fact_assumptions,
                        )
                    })
                }) {
                    next_pending.push((fact_index, population_fact));
                    continue;
                }
                for obligation in &path.obligations {
                    fact_assumptions =
                        fact_assumptions.assume_proposition(obligation.proposition().clone());
                }
                for path_fact in &path.facts {
                    let proposition = path_fact.proposition().clone();
                    if !propositions.contains(&proposition) {
                        propositions.push(proposition.clone());
                    }
                    fact_assumptions = fact_assumptions.assume_proposition(proposition);
                }
                if !propositions.contains(&path.proposition) {
                    propositions.push(path.proposition.clone());
                }
                fact_assumptions = fact_assumptions.assume_proposition(path.proposition.clone());
                made_progress = true;
            }
            if !made_progress {
                return Err(internal(
                    "could not evaluate its declared facts over the checked body",
                ));
            }
            pending = next_pending;
        }
    }
    Ok(propositions)
}

pub(in crate::kernel) fn evaluate_composite_resource_relation_propositions(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    composite_resource_relation_propositions(composite, definitions, at, assumptions, None)
}

fn composite_resource_relation_propositions(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
    anonymous_witnesses: Option<&mut Vec<AnonymousResourceWitness>>,
) -> Option<Vec<Proposition>> {
    let Resource::Composite { name, arguments } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    if definition.parameters().len() != arguments.len() {
        return None;
    }
    let mut state = ExecutionState::at_point(at);
    for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
        let argument = argument.as_program_value()?;
        if parameter.program_type() != argument.program_type() {
            return None;
        }
        state.locals.set_typed(
            parameter.binding_name().clone(),
            argument.clone(),
            parameter.program_type(),
        );
    }
    let held = state.resources().clone();
    bind_composite_witness_values(
        definition,
        &(arguments).native_values(),
        &mut state,
        Some(&held),
        assumptions,
        None,
        anonymous_witnesses,
    )?;
    let mut budget = ExecutionBudget::beside_live_state();
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // Opening a held composite assumes the body its fold established.
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    let mut child_facts = Vec::new();
    let mut children = Vec::new();
    let body_active = evaluate_composite_resource_body_condition(
        definition,
        &state,
        &evaluation_assumptions,
        &mut budget,
    )?;
    for contained in if body_active {
        definition.contains()
    } else {
        &[]
    } {
        let child_result = evaluate_function_resource_spec(
            &state,
            contained,
            &evaluation_assumptions,
            &mut budget,
        );
        let Ok(Ok(child)) = child_result else {
            return None;
        };
        state.resources = state.resources.clone().unchecked_with_fact(child.clone());
        if composite.is_own()
            && let Some(owned_child) = child.owned_resource()
        {
            children.push(owned_child.clone());
        }
        child_facts.push(child);
    }
    let mut propositions = Vec::new();
    if composite.is_own() {
        // The child context is the compact authority for ownership-derived
        // separation. Publishing one carrier lets certification answer
        // member-pair queries on demand instead of materializing O(N^2)
        // `ResourceSeparate` propositions.
        let child_context = ResourceContext::new_with_equalities(assumptions)
            .install_established_partition(
                coalesce_written_resource_descriptions(child_facts, assumptions),
                assumptions,
            )
            .ok()?
            .0;
        propositions.push(Proposition::ResourceComposition(child_context));
    }
    for child in &children {
        propositions.push(Proposition::ResourceContains {
            parent: Box::new(composite.resource().clone()),
            child: Box::new(child.clone()),
        });
    }
    Some(propositions)
}

/// The held body's exact ranges, including their pointer provenances and
/// selected bounds. Later clauses may read the cells declared before them
/// in a scratch view context; the caller's composite remains folded.
pub(in crate::kernel) fn evaluate_composite_resource_memory_ranges(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Vec<MemoryRange>> {
    let Resource::Composite { name, arguments } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    if definition.parameters().len() != arguments.len() {
        return None;
    }
    let mut state = ExecutionState::at_point(at);
    for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
        let argument = argument.as_program_value()?;
        if parameter.program_type() != argument.program_type() {
            return None;
        }
        state.locals.set_typed(
            parameter.binding_name().clone(),
            argument.clone(),
            parameter.program_type(),
        );
    }
    bind_composite_witnesses(
        definition,
        &(arguments).native_values(),
        &mut state,
        assumptions,
    )?;
    let mut budget = ExecutionBudget::beside_live_state();
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // Opening a held composite assumes the body its fold established.
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    if !evaluate_composite_resource_body_condition(
        definition,
        &state,
        &evaluation_assumptions,
        &mut budget,
    )? {
        return Some(Vec::new());
    }

    let mut ranges = Vec::new();
    let mut clauses = definition
        .contains()
        .iter()
        .filter(|resource| resource.memory_segment().is_some())
        .peekable();
    while let Some(resource) = clauses.next() {
        let outcome =
            evaluate_function_resource_spec(&state, resource, &evaluation_assumptions, &mut budget);
        let evaluated = match outcome.ok()? {
            Ok(resource) => resource,
            Err(_) => return None,
        };
        let range = evaluated.memory_range()?;
        ranges.push(range.clone());
        // Later body cells may be addressed through this one. The held
        // composite already supplies its declared cell; expose only a view
        // in this scratch evaluation, leaving the actual head folded.
        if clauses.peek().is_some() {
            state.resources = state
                .resources
                .clone()
                .unchecked_with_fact(ResourceFact::view_memory(range.clone()));
        }
    }
    Some(ranges)
}

pub(in crate::kernel) fn evaluate_composite_resource_loadable_propositions(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    let ranges =
        evaluate_composite_resource_memory_ranges(composite, definitions, at, assumptions)?;
    let mut propositions = Vec::new();
    for range in ranges {
        propositions.extend(crate::kernel::admitted_memory_range_span_facts(&range));
        propositions.push(range.loadable_fact(at.seen_memory().memory(), at.path_link().clone()));
    }
    Some(propositions)
}

/// What `composite`'s body states about its arguments alone, instantiated at
/// no state. A body that reads state, through its condition, a witness or a
/// fact, cannot be instantiated without one.
pub(in crate::kernel) fn evaluate_composite_resource_fact_propositions_at_no_state(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<Vec<Proposition>> {
    let Resource::Composite { name, .. } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    let reads_no_state = definition.witnesses().is_empty()
        && definition
            .condition()
            .is_none_or(spec_proposition_is_state_independent)
        && definition
            .facts()
            .iter()
            .all(spec_proposition_is_state_independent);
    if !reads_no_state {
        return None;
    }
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        ExecutionState::stateless(),
        resources,
        assumptions,
        None,
    )
    .map(|instantiated| instantiated.propositions)
}

/// One state-specific instantiation of the resource's already-lowered
/// definition. The indexed declared facts retain source correspondence for
/// presentation, without lowering the Click source a second time.
#[derive(Default)]
pub(crate) struct InstantiatedCompositeResourceFacts {
    pub(crate) propositions: Vec<Proposition>,
    pub(crate) declared: Vec<(usize, Proposition)>,
}

#[cfg(test)]
pub(crate) fn instantiate_composite_resource_facts(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    memory: &SymbolicMemory,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    instantiate_composite_resource_facts_at(
        composite,
        definitions,
        &ProgramPoint::starting_at(memory),
        resources,
        assumptions,
    )
}

/// Instantiate the definition in a frame at the selected observation point.
pub(crate) fn instantiate_composite_resource_facts_at(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    at: &ProgramPoint,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        ExecutionState::at_point(at),
        resources,
        assumptions,
        None,
    )
}

/// Instantiate the definition in `state`, which keeps its populations: a
/// fact that counts members reads them there.
pub(crate) fn instantiate_composite_resource_facts_in(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        state.clone(),
        resources,
        assumptions,
        None,
    )
}

/// The compiled definition of `composite` and `state` with the definition's
/// parameters bound to the instance's arguments.
fn bind_composite_resource_parameters<'d>(
    composite: &Resource,
    definitions: &'d [CompositeResourceDefinition],
    state: &ExecutionState,
) -> Result<(&'d CompositeResourceDefinition, ExecutionState), String> {
    let Resource::Composite { name, arguments } = composite else {
        return Err("expected a composite resource".to_owned());
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)
        .ok_or_else(|| format!("resource `{name}` has no compiled definition"))?;
    if definition.parameters().len() != arguments.len() {
        return Err(format!(
            "resource `{name}` expects {} argument(s), got {}",
            definition.parameters().len(),
            arguments.len()
        ));
    }
    let mut state = state.clone();
    for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
        let argument = argument
            .as_program_value()
            .ok_or_else(|| format!("resource `{name}` argument is not a program value"))?;
        if parameter.program_type() != argument.program_type() {
            return Err(format!(
                "resource `{name}` argument for `{}` has the wrong type",
                parameter.name()
            ));
        }
        state.locals.set_typed(
            parameter.binding_name().clone(),
            argument.clone(),
            parameter.program_type(),
        );
    }
    Ok((definition, state))
}

/// A guarded composite's body condition, lowered at `state` from the
/// compiled definition at the instance's arguments; `None` for an
/// unguarded body. The condition reads only the definition's parameters.
pub(crate) fn lower_composite_resource_condition(
    composite: &Resource,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Option<Proposition>, String> {
    let (definition, state) = bind_composite_resource_parameters(composite, definitions, state)?;
    let Some(condition) = definition.condition() else {
        return Ok(None);
    };
    crate::kernel::program_lower_spec_proposition_with_checked_obligations(
        &state,
        condition,
        Some(&state),
        assumptions,
        assumptions,
    )
    .map(|(proposition, ..)| Some(proposition))
    .map_err(|refusal| refusal.message)
}

/// The body facts a `fold` of `composite` must establish, lowered at `state`
/// from the compiled definition, each with its source fact's index. The
/// facts are requirements: they are not assumed, and a fact whose lowering
/// is refused names the refusal. A source fact that names a predicate
/// compiles to the named fact followed by its unfolded definition; the
/// named fact is the requirement, and the definition follows from it.
pub(crate) fn lower_composite_resource_required_facts(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Result<Vec<(usize, Proposition)>, String> {
    let (definition, mut state) =
        bind_composite_resource_parameters(composite.resource(), definitions, state)?;
    let (name, arguments) = match composite.resource() {
        Resource::Composite { name, arguments } => (name, arguments),
        _ => unreachable!("the parameters were bound for a composite"),
    };
    let held = state.resources().clone();
    bind_composite_witness_values(
        definition,
        &arguments.native_values(),
        &mut state,
        Some(&held),
        assumptions,
        None,
        None,
    )
    .ok_or_else(|| format!("could not bind resource `{name}` witnesses"))?;
    let mut previous_source = None;
    definition
        .facts()
        .iter()
        .enumerate()
        .filter_map(|(index, fact)| {
            let source = definition.fact_source_index(index);
            let companion = source.is_some() && source == previous_source;
            previous_source = source;
            (!companion).then_some((index, source, fact))
        })
        .map(|(index, source, fact)| {
            let source =
                source.ok_or_else(|| format!("resource `{name}` fact {index} has no source"))?;
            let (proposition, ..) =
                crate::kernel::program_lower_spec_proposition_with_checked_obligations(
                    &state,
                    fact,
                    Some(&state),
                    assumptions,
                    assumptions,
                )
                .map_err(|refusal| refusal.message)?;
            Ok((source, proposition))
        })
        .collect()
}

/// Private member invariants may read only their own body, even when the
/// ambient proof owns other memory. Otherwise opening one member after an
/// unrelated write could publish a false current invariant.
pub(crate) fn instantiate_private_member_body_facts(
    composite: &ResourceFact,
    definition: &CompositeResourceDefinition,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<InstantiatedCompositeResourceFacts> {
    let definitions = std::slice::from_ref(definition);
    let singleton = ResourceContext::new().unchecked_with_fact(composite.clone());
    let body = expand_composite_resource_fact(
        &singleton,
        composite,
        definitions,
        &state.program_point(),
        assumptions,
    )?;
    // Keep the caller's observation point and population state. Bind only this
    // definition's parameters and use only the private body as read authority.
    let mut fact_state = state.clone();
    fact_state.locals = LocalEnvironment::new();
    instantiate_composite_resource_facts_in_state(
        composite,
        definitions,
        fact_state,
        &body,
        &assumptions.clone().require_owned_expression_loads(),
        None,
    )
}

fn instantiate_composite_resource_facts_in_state(
    composite: &ResourceFact,
    definitions: &[CompositeResourceDefinition],
    state: ExecutionState,
    resources: &ResourceContext,
    assumptions: &PureFactContext,
    anonymous_witnesses: Option<&mut Vec<AnonymousResourceWitness>>,
) -> Option<InstantiatedCompositeResourceFacts> {
    let Resource::Composite { name, arguments } = composite.resource() else {
        return None;
    };
    let definition = definitions
        .iter()
        .find(|definition| definition.name() == name)?;
    if definition.parameters().len() != arguments.len() {
        return None;
    }
    let mut state = state.with_resource_context(resources.clone());
    for (parameter, argument) in definition.parameters().iter().zip(arguments.iter()) {
        let argument = argument.as_program_value()?;
        if parameter.program_type() != argument.program_type() {
            return None;
        }
        state.locals.set_typed(
            parameter.binding_name().clone(),
            argument.clone(),
            parameter.program_type(),
        );
    }
    bind_composite_witness_values(
        definition,
        &(arguments).native_values(),
        &mut state,
        Some(resources),
        assumptions,
        None,
        anonymous_witnesses,
    )?;
    let mut result = Vec::new();
    let mut declared = Vec::new();
    let mut budget = ExecutionBudget::beside_live_state();
    let mut fact_assumptions = assumptions.clone();
    let evaluation_assumptions = assumptions
        .clone()
        .allow_symbolic_contract_loads()
        .prefer_symbolic_external_loads()
        // Opening a held composite assumes the body its fold established.
        .assume_entry_clause_spans()
        .assume_held_resource_domains();
    if !evaluate_composite_resource_body_condition(
        definition,
        &state,
        &evaluation_assumptions,
        &mut budget,
    )? {
        return Some(InstantiatedCompositeResourceFacts {
            propositions: result,
            declared,
        });
    }
    let mut pending = definition.facts().iter().enumerate().collect::<Vec<_>>();
    while !pending.is_empty() {
        let mut next_pending = Vec::new();
        let mut made_progress = false;
        for (index, fact) in pending {
            let evaluation_assumptions = fact_assumptions
                .clone()
                .allow_symbolic_contract_loads()
                .prefer_symbolic_external_loads()
                // Opening a held composite assumes the body its fold established.
                .assume_entry_clause_spans()
                .assume_held_resource_domains();
            // Resource-definition loadability facts are symbolic summaries;
            // their owning range supplies the concrete validity check when
            // the resource is used. Do not turn an unconstrained summary
            // endpoint into a failed definition during population setup.
            let Ok(paths) = lower_spec_proposition_at_state_without_range_guards(
                &state,
                fact,
                None,
                &evaluation_assumptions,
                &mut budget,
            ) else {
                return None;
            };
            let [path] = paths.as_slice() else {
                next_pending.push((index, fact));
                continue;
            };
            if !path.obligations.iter().all(|obligation| {
                if required_obligation_is_exactly_discharged(
                    &fact_assumptions,
                    obligation.proposition(),
                ) {
                    return true;
                }
                let Proposition::MemoryLoadable {
                    memory: obligation_memory,
                    base,
                    bytes,
                    wide: false,
                    ..
                } = obligation.proposition()
                else {
                    return false;
                };
                memory_states_proven_equal_at_pointer(
                    obligation_memory,
                    state.memory(),
                    base,
                    &fact_assumptions,
                ) && bytes.as_const().is_some_and(|bytes| {
                    resource_context_has_read(resources, base, bytes, &fact_assumptions)
                })
            }) {
                next_pending.push((index, fact));
                continue;
            }
            for obligation in &path.obligations {
                fact_assumptions =
                    fact_assumptions.assume_proposition(obligation.proposition().clone());
            }
            for path_fact in &path.facts {
                let proposition = path_fact.proposition().clone();
                if !result.contains(&proposition) {
                    result.push(proposition.clone());
                }
                fact_assumptions = fact_assumptions.assume_proposition(proposition);
            }
            if !result.contains(&path.proposition) {
                result.push(path.proposition.clone());
            }
            declared.push((
                definition.fact_source_index(index)?,
                path.proposition.clone(),
            ));
            fact_assumptions = fact_assumptions.assume_proposition(path.proposition.clone());
            made_progress = true;
        }
        if !made_progress {
            return None;
        }
        pending = next_pending;
    }
    Some(InstantiatedCompositeResourceFacts {
        propositions: result,
        declared,
    })
}
