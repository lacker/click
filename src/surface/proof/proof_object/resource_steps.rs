//! Predicate and resource unfold/fold/observation steps.

use super::*;
use crate::kernel::StoredResourceField;
use crate::kernel::proof::{InstanceUnfoldError, ReturnCompositeRewrite};

impl<'a> Proof<'a> {
    /// Whether `resource` names a declared family that is not an
    /// `authorized resource`. Population accounting covers only authorized
    /// families; every other family folds, unfolds and rewrites by its
    /// ordinary definition law.
    fn names_unauthorized_family(&self, resource: &ResourceClause) -> bool {
        match resource {
            ResourceClause::Quantified { resource, .. }
            | ResourceClause::Conditional { resource, .. } => {
                self.names_unauthorized_family(resource)
            }
            ResourceClause::Declared { name, .. } => {
                let ProofContext::Execution(context) = self.context.as_ref() else {
                    return false;
                };
                context
                    .resource_environment
                    .get(name)
                    .is_some_and(|definition| !definition.is_authorized())
            }
            _ => false,
        }
    }

    /// Whether folding `resource` can touch a population, by the kernel's
    /// propagated reach of its registered definition. An unregistered family
    /// is treated as reaching one.
    fn family_reaches_population(&self, resource: &ResourceClause) -> bool {
        match resource {
            ResourceClause::Quantified { resource, .. }
            | ResourceClause::Conditional { resource, .. } => {
                self.family_reaches_population(resource)
            }
            ResourceClause::Declared { name, .. } => {
                let ProofContext::Execution(context) = self.context.as_ref() else {
                    return true;
                };
                context
                    .function
                    .composite_resource_definition(name)
                    .is_none_or(|definition| definition.reaches_population())
            }
            _ => true,
        }
    }

    fn member_body(&self, resource: &ResourceClause, opening: bool) -> Result<bool, ClickError> {
        let change = if opening { "destroy" } else { "create" };
        if matches!(resource, ResourceClause::Declared { name, .. } if name == "authority") {
            return Err(self.step_error(format!(
                "an authority has no body; use `{change}(authority(...))`"
            )));
        }
        if self.names_unauthorized_family(resource) {
            return Ok(false);
        }
        let ResourceClause::Declared { name, .. } = resource else {
            return Err(self.step_error(format!("use `{change}(...)` to change a member quantity")));
        };
        let Some(context) = self.execution_context() else {
            return Ok(false);
        };
        let Some(definition) = context.resource_environment.get(name) else {
            return Ok(false);
        };
        if definition
            .composite_body()
            .is_none_or(|body| body.contains.is_empty() && body.facts.is_empty())
        {
            return Err(self.step_error(format!(
                "member `{name}` has no body to expose; use `{change}(...)` to change membership"
            )));
        }
        Ok(true)
    }

    pub(super) fn apply_lifecycle(
        &self,
        resource: &ResourceClause,
        source: &ResourceClause,
        create: bool,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let Some(context) = self.execution_context() else {
            return Err(
                self.step_error("resource creation and destruction require an execution proof")
            );
        };
        if let ResourceClause::Declared { name, .. } = resource {
            if context
                .function
                .contract_interface()
                .is_ordinary_abstract_family(name)
            {
                if !create {
                    return Err(
                        self.step_error("an ordinary abstract token has no destroy operation")
                    );
                }
                return self.apply_outcome_resource_construction(resource);
            }
            if name == "authority" {
                return self.apply_execution_population_authority_exchange(resource, create);
            }
        }
        if let ResourceClause::Named { binding, .. } = resource {
            if create != binding.fold_fields.is_some() {
                return Err(self.step_error(
                    "create supplies the member fields; destroy takes a held member name",
                ));
            }
            return self.apply_instance_rewrite(binding, resource, !create, None, &[], true);
        }
        if self.focused_outcome_data().is_some() {
            return Err(self.step_error("population changes must precede function exit"));
        }
        if self.names_unauthorized_family(resource) {
            return Err(self.step_error("an ordinary resource uses fold and unfold; create and destroy require an authorized member"));
        }
        self.apply_execution_population_member_exchange(resource, source, create)
    }

    /// Ordinary wrappers transfer existing children; they do not create or
    /// destroy a member by exposing its private memory body.
    fn is_authority_transfer_wrapper(&self, resource: &ResourceClause) -> bool {
        let ResourceClause::Declared { name, .. } = resource else {
            return false;
        };
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return false;
        };
        let Some(execution) = self.execution() else {
            return false;
        };
        let (state, result) = match self.focused_obligation() {
            Some(Obligation::FunctionOutcome(goal)) => {
                (&*goal.data.core.state, Some(&goal.data.core.result))
            }
            _ => (&*execution.core.state, None),
        };
        let selected = if let Some(result) = result {
            lower_resource_clause_at_state_with_result(
                resource,
                context.parameter_binding(),
                state,
                result,
            )
        } else {
            lower_resource_clause_at_state(resource, context.parameter_binding(), state)
        };
        if selected.is_ok_and(|selected| state.tracks_authority_member(&selected)) {
            return false;
        }
        let Some(definition) = context.resource_environment.get(name) else {
            return false;
        };
        let Some(body) = definition.composite_body() else {
            return false;
        };
        definition.resource_parameters().is_empty()
            && definition.fields().is_empty()
            && body.children.is_empty()
            && body.matched.is_none()
            && body.condition.is_none()
            && body.facts.is_empty()
            && body.witnesses.is_empty()
            && !body.contains.is_empty()
            && body.contains.iter().all(|child| {
                matches!(child, ResourceClause::Declared { name, .. } if name != "authority")
            })
    }

    fn apply_execution_population_member_exchange(
        &self,
        resource: &ResourceClause,
        source_resource: &ResourceClause,
        produce: bool,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let declared = match resource {
            ResourceClause::Declared { name, .. } => name,
            ResourceClause::Quantified { resource, .. } => match resource.as_ref() {
                ResourceClause::Declared { name, .. } => name,
                _ => {
                    return Err(self.step_error("member changes require a declared resource"));
                }
            },
            _ => {
                return Err(self.step_error("member changes require a declared resource"));
            }
        };
        let name = declared;
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("population member change requires a C execution proof"));
        };
        let definition = context
            .resource_environment
            .get(name)
            .ok_or_else(|| self.step_error(format!("unknown resource `{name}`")))?;
        let Some(body) = definition.composite_body() else {
            return Err(self.step_error(format!(
                "`{name}` is abstract; its members require an ordinary producing contract"
            )));
        };
        let contains_nonprivate_resource = body.contains.iter().any(|clause| {
            !matches!(clause, ResourceClause::OwnMemory(_))
                && !matches!(clause, ResourceClause::Declared { name, .. } if name != "authority")
        });
        if !definition.resource_parameters().is_empty()
            || !definition.fields().is_empty()
            || !body.children.is_empty()
            || body.matched.is_some()
            || body.condition.is_some()
            || contains_nonprivate_resource
            || !body.witnesses.is_empty()
        {
            return Err(self.step_error(format!(
                "member create/destroy of `{name}` requires a private body of owned memory or declared resources"
            )));
        }
        self.require_execution_frontier("population member change")?;
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("population member change lost its C state"))?;
        if execution.core.frontier.is_at_function_exit() {
            return Err(self.step_error("population member change must precede function exit"));
        }
        let before_facts = self.facts().clone();
        let selected = lower_resource_clause_at_state(
            resource,
            context.parameter_binding(),
            &execution.core.state,
        )?;
        let compiled_definition = context
            .function
            .composite_resource_definition(name)
            .ok_or_else(|| self.step_error(format!("unknown compiled resource `{name}`")))?;
        let (after_state, witness) = execution
            .core
            .state
            .checked_population_member_exchange(
                &selected,
                produce,
                compiled_definition,
                before_facts.assumptions(),
            )
            .map_err(|message| {
                if let Some(index) = message
                    .strip_prefix("Requires member body fact #")
                    .and_then(|index| index.parse::<usize>().ok())
                    && let Some(fact) = body.facts.get(index)
                {
                    let fact = resource_argument_substitutions(
                        definition,
                        source_resource,
                        context.claim_label.printed(),
                        context.tactic_index,
                    )
                    .ok()
                    .and_then(|substitutions| {
                        substitute_click_proposition(fact, &substitutions).ok()
                    });
                    if let Some(fact) = fact {
                        return self
                            .step_error(format!("Requires {}", describe_click_proposition(&fact)));
                    }
                }

                if produce && message.contains("Requires the private body") {
                    let missing = resource_argument_substitutions(
                        definition,
                        resource,
                        context.claim_label.printed(),
                        context.tactic_index,
                    )
                    .ok()
                    .and_then(|substitutions| {
                        body.contains.iter().find_map(|clause| {
                            let clause =
                                instantiate_resource_clause(clause, &substitutions).ok()?;
                            let fact = lower_resource_clause_at_state(
                                &clause,
                                context.parameter_binding(),
                                &execution.core.state,
                            )
                            .ok()?;
                            (!execution
                                .core
                                .state
                                .resources()
                                .satisfies_fact(&fact, before_facts.assumptions()))
                            .then(|| describe_resource_clause(&clause))
                        })
                    });
                    if let Some(missing) = missing {
                        return self
                            .step_error(format!("{message}; missing resource fact `{missing}`"));
                    }
                }
                self.step_error(message)
            })?;
        let added_facts = if !produce && !compiled_definition.facts().is_empty() {
            let instantiated = crate::kernel::instantiate_private_member_body_facts(
                &selected,
                compiled_definition,
                &execution.core.state,
                before_facts.assumptions(),
            )
            .ok_or_else(|| {
                self.step_error("Requires ownership of every cell read by member body facts")
            })?;
            // Keep the written arguments with the facts this operation
            // introduces. Resolved pointer values are checking operands, not
            // source spellings for a later quantified instantiation.
            let substitutions = resource_argument_substitutions(
                definition,
                source_resource,
                context.claim_label.printed(),
                context.tactic_index,
            )?;
            for (index, kernel) in &instantiated.declared {
                let surface = substitute_click_proposition(&body.facts[*index], &substitutions)
                    .map_err(|message| self.step_error(message))?;
                execution
                    .presentation
                    .surface_propositions
                    .record_lowering(&surface, kernel)?;
            }
            instantiated.propositions
        } else {
            Vec::new()
        };
        let mut after_facts = before_facts.clone();
        for fact in &added_facts {
            after_facts = after_facts.with_kernel_checked_fact(fact.clone());
        }
        let entry_successor = execution
            .core
            .record_population_member_rewrite(
                context.function,
                context.arguments,
                &before_facts,
                &selected,
                produce,
                &witness,
                &after_state,
                &after_facts,
            )
            .map_err(|message| {
                self.step_error(format!(
                    "kernel rejected checked population member change: {message}"
                ))
            })?;
        execution.core.state = entry_successor.unwrap_or(after_state).into();
        let branch = self
            .focused_branch()
            .expect("population member change requires an open goal")
            .with_state(BranchState {
                facts: after_facts,
                execution: Some(Arc::new(execution)),
            });
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(branch),
            added_facts: added_facts.clone(),
            checked_facts: added_facts,
        })
    }

    pub(super) fn apply_release_view(
        &self,
        resource: &ResourceClause,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("release_view requires an execution proof"));
        };
        let ResourceClause::ViewMemory(segment) = resource else {
            return Err(self.step_error("release_view requires one memory view"));
        };
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("release_view requires an execution state"))?;
        let original = self
            .focused_branch()
            .ok_or_else(|| self.step_error("release_view requires an open goal"))?;
        let facts = self.facts();
        let refuse = |error| {
            self.step_error(format!(
                "cannot release `{}`. {error}",
                crate::surface::validation::describe_resource_clause(resource)
            ))
        };
        let obligation = if let Obligation::FunctionOutcome(goal) = &original.obligation {
            let result = (!goal.data.core.is_exceptional)
                .then_some(FixedStateResult::Retained(&goal.data.core.result));
            let view = crate::surface::lowering::lower_resource_clause_at_state_with_assumptions(
                resource,
                context.parameter_binding(),
                &goal.data.core.state,
                result,
                facts.assumptions(),
            )?;
            let after = execution
                .core
                .record_outcome_view_release(goal.path_index, &goal.data.core, facts, &view)
                .map_err(refuse)?;
            let mut goal = goal.clone();
            Arc::make_mut(&mut goal.data).core.state = after.into();
            Obligation::FunctionOutcome(goal)
        } else {
            self.require_execution_frontier("release_view")?;
            let mut segment = segment.clone();
            if let ProgramExpression::Variable(name) = &mut segment.base {
                *name = execution
                    .core
                    .reached_state()
                    .locals()
                    .resolve_binding(name);
            }
            let element_width = crate::surface::lowering::segment_cell_width(&segment)
                .map_err(|error| refuse(error.message))?;
            let selected =
                crate::kernel::MemorySegment::new(segment.base, segment.start, segment.end)
                    .with_element_width(element_width);
            execution.core.state = execution
                .core
                .record_view_release(&selected, facts.assumptions())
                .map_err(refuse)?
                .into();
            original.obligation.clone()
        };
        let branch = OpenBranch::new(
            obligation,
            BranchState {
                facts: facts.clone(),
                execution: Some(Arc::new(execution)),
            },
        );
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(branch),
            added_facts: Vec::new(),
            checked_facts: Vec::new(),
        })
    }

    fn apply_execution_population_authority_exchange(
        &self,
        resource: &ResourceClause,
        establish: bool,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let operation = if establish { "create" } else { "destroy" };
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error(format!(
                "population authority `{operation}` requires a C execution proof"
            )));
        };
        self.require_execution_frontier("population authority exchange")?;
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("population authority exchange lost its C state"))?;
        if execution.core.frontier.is_at_function_exit() {
            return Err(self.step_error(format!(
                "population authority `{operation}` must run before function exit"
            )));
        }
        let before_facts = self.facts().clone();
        let selected = lower_resource_clause_at_state(
            resource,
            context.parameter_binding(),
            execution.core.reached_state(),
        )?;
        let after_state = execution
            .core
            .record_population_authority_rewrite(&before_facts, &selected, establish)
            .map_err(|message| self.step_error(message))?;
        execution.core.state = after_state.into();
        let branch = self
            .focused_branch()
            .expect("population authority exchange requires an open goal")
            .with_state(BranchState {
                facts: before_facts,
                execution: Some(Arc::new(execution)),
            });
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(branch),
            added_facts: Vec::new(),
            checked_facts: Vec::new(),
        })
    }

    pub(super) fn apply_instance_rewrite(
        &self,
        binding: &ResourceInstanceBinding,
        resource: &ResourceClause,
        unfold: bool,
        saved_instance: Option<&crate::kernel::ResourceInstance>,
        witness_names: &[(String, String)],
        lifecycle: bool,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let operation = match (lifecycle, unfold) {
            (true, true) => "destroy",
            (true, false) => "create",
            (false, true) => "unfold",
            (false, false) => "fold",
        };
        if let ResourceClause::Named { resource, .. } = resource
            && let ResourceClause::Declared { name, .. } = resource.as_ref()
            && matches!(name.as_str(), "mutex_live" | "mutex_guard" | "mutex_use")
        {
            return Err(self.step_error(format!("`{name}` has no resource body to {operation}")));
        }
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error(format!("{operation} requires a C execution proof")));
        };
        if let ResourceClause::Named { resource, .. } = resource
            && let ResourceClause::Declared { name, .. } = resource.as_ref()
            && context
                .resource_environment
                .get(name)
                .is_some_and(ResourceDefinition::is_sealed)
        {
            return Err(self.step_error(format!(
                "`{name}` is an abstract resource: it has no body, so no proof can {operation} \
                 it; only contracts produce and consume its instances"
            )));
        }
        let branch = self
            .focused_branch()
            .ok_or_else(|| self.step_error("instance rewrite requires an open goal"))?;
        let mut execution = branch
            .state
            .execution
            .as_deref()
            .cloned()
            .ok_or_else(|| self.step_error("instance rewrite has no execution state"))?;
        let outcome = match self.focused_obligation() {
            Some(Obligation::FunctionOutcome(goal)) => Some(goal),
            _ => {
                self.require_execution_frontier(operation)?;
                None
            }
        };
        let before: &ExecutionState =
            outcome.map_or(&*execution.core.state, |goal| &*goal.data.core.state);
        let pre_state = context.old_reference_state(&execution.core.frontier, before);
        if !lifecycle
            && !unfold
            && binding.fold_fields.is_some()
            && let ResourceClause::Named { resource, .. } = resource
            && !self.names_unauthorized_family(resource)
        {
            return Err(self
                .step_error("use `create(...)` for a new member; fold restores an opened member"));
        }
        let constructed;
        let instance = if let Some(instance) = saved_instance {
            instance
        } else if let Some(fields) = &binding.fold_fields {
            if unfold || !binding.children.is_empty() {
                return Err(self.step_error("explicit fields require a resource construction"));
            }
            let ResourceClause::Named { resource, .. } = resource else {
                unreachable!()
            };
            // A proof `match` arm's bindings are proof locals, not C locals:
            // the fields below substitute them, and so do the resource's own
            // arguments, so `fold(cell_at(id), ...)` names the pointer a
            // `have` goal raising `id` does.
            let resource = &self.substitute_fixed_state_locals_in_resource_arguments(resource)?;
            let lowered = lower_resource_clause_at_current_locals_with_entry_and_assumptions(
                resource,
                context.parameter_binding(),
                pre_state,
                before,
                outcome.map(|goal| FixedStateResult::Retained(&goal.data.core.result)),
                self.facts().assumptions(),
            )?;
            let ResourceFact::Own(Resource::Composite { name, arguments }, _) = lowered else {
                return Err(self.step_error(format!(
                    "{operation} construction requires an owned resource"
                )));
            };
            let definition = context
                .function
                .composite_resource_definition(&name)
                .ok_or_else(|| {
                    self.step_error(format!("{operation} resource has no checked definition"))
                })?;
            let schema = definition
                .instance_field_schema()
                .ok_or_else(|| self.step_error(format!("{operation} resource has no fields")))?;
            let mut supplied = BTreeMap::new();
            for (name, value) in fields {
                if supplied.insert(name.as_str(), value).is_some() {
                    return Err(self.step_error(format!("duplicate {operation} field `{name}`")));
                }
            }
            if supplied.len() != schema.fields().len() {
                return Err(self.step_error(format!(
                    "{operation} must explicitly supply every resource field"
                )));
            }
            let values = parameter_values(context.parameter_binding())?;
            let array_refs = array_refs_for_parameters(
                context.parsed_function.parameters(),
                &values,
                &before.program_point(),
            );
            let (values, array_refs) = contract_environment_at_state(&values, &array_refs, before);
            let mut proposed = Vec::new();
            for (name, ty) in schema.fields() {
                let expression = supplied.get(name.as_str()).ok_or_else(|| {
                    self.step_error(format!("missing {operation} field `{name}`"))
                })?;
                let expression = self.substitute_fixed_state_locals_in_expression(expression)?;
                let (value, obligations) = capture_resource_field_initializer(
                    &expression,
                    ty,
                    self.facts().assumptions(),
                    ContractEnvironment::new(&values, &array_refs)
                        .with_parameters(context.parameter_binding()),
                    pre_state,
                    before,
                    None,
                    &execution.presentation.recorded_states,
                    context.spec_definitions,
                )
                .map_err(|message| {
                    // The kernel can only say the identity is absent. Here the
                    // reader's own initializer is in hand, so the one renderer
                    // names the field, the instance and the repair instead.
                    let message =
                        crate::surface::diagnostics::describe_unheld_model_field_initializer(
                            &expression,
                            before,
                            pre_state,
                            context.parameter_binding(),
                            execution.presentation.recorded_states.scope_names(),
                        )
                        .unwrap_or(message);
                    self.step_error(format!("{operation} field `{name}`: {message}"))
                })?;
                for obligation in obligations {
                    crate::surface::proof::execution_planning::refuse_or_record_open_obligation(
                        self.step_error(format!(
                            "{operation} field `{name}` has an unproved evaluation obligation"
                        ))
                        .with_unresolved_requirement(&obligation),
                    )?;
                }
                proposed.push(value);
            }
            let identity = pre_state
                .owned_resource_instance(binding.instance()?)
                .map_or(binding.instance()?, |instance| instance.identity());
            constructed = crate::kernel::ResourceInstance::new_with_resource_arguments(
                identity,
                name,
                arguments,
                schema.clone(),
                crate::kernel::ResourceFieldValues::from_stored(proposed),
                crate::surface::lowering::lower_resource_reference_arguments(resource, before)?,
            )
            .ok_or_else(|| self.step_error(format!("invalid {operation} fields")))?;
            &constructed
        } else {
            before
                .resource_instance_at_path(binding.instance()?, &binding.children)
                .or_else(|| {
                    if !unfold {
                        before
                            .opened_resource_at_path(
                                binding.identity.instance()?,
                                &binding.children,
                            )
                            .or_else(|| {
                                binding
                                    .children
                                    .is_empty()
                                    .then(|| {
                                        pre_state
                                            .owned_resource_instance(binding.identity.instance()?)
                                    })
                                    .flatten()
                            })
                    } else {
                        None
                    }
                })
                .ok_or_else(|| {
                    self.step_error(if unfold {
                        "resource instance is not owned here"
                    } else {
                        "resource instance is not owned here or has no retained fold template"
                    })
                })?
        };
        let definition = context
            .function
            .composite_resource_definition(instance.name())
            .ok_or_else(|| self.step_error("resource instance has no registered body"))?;
        // `let { field: name } = unfold(instance)` names the folded value of a
        // scalar field, as a matched constructor payload names its value. The
        // instance is consumed by this unfold, so the binder is the only
        // spelling of that value for the rest of the proof.
        let mut locals = if unfold {
            self.bind_unfolded_instance_fields(binding, instance, &execution)?
        } else {
            self.state().locals().clone()
        };
        let selected_children = (unfold || binding.fold_fields.is_some())
            .then_some(binding.child_bindings.as_ref())
            .flatten()
            .map(|children| {
                children
                    .iter()
                    .filter(|(slot, _, _)| {
                        !unfold
                            || !instance
                                .schema()
                                .fields()
                                .iter()
                                .any(|(field, _)| field == slot)
                    })
                    .map(|(slot, name, identity)| {
                        let identity = if unfold {
                            *identity
                        } else {
                            let path = name
                                .split('.')
                                .skip(1)
                                .map(str::to_owned)
                                .collect::<Vec<_>>();
                            before
                                .resource_instance_at_path(*identity, &path)
                                .ok_or_else(|| {
                                    self.step_error(format!(
                                        "child `{name}` is not owned in folded form"
                                    ))
                                })?
                                .identity()
                        };
                        Ok((slot.clone(), identity))
                    })
                    .collect::<Result<Arc<[(String, InstanceId)]>, ClickError>>()
            })
            .transpose()?;
        let instance_value = instance.clone();
        let instance = &instance_value;
        let collecting =
            !unfold && crate::surface::proof::execution_planning::collecting_step_requirements();
        let assumptions = if collecting {
            self.facts()
                .assumptions()
                .clone()
                .retaining_required_obligations()
        } else {
            self.facts().assumptions().clone()
        };
        let (rewrite, facts) = if let Some(goal) = outcome {
            execution
                .core
                .rewrite_return_resource_instance_with_children_under(
                    context.function,
                    goal.path_index,
                    self.facts(),
                    instance,
                    unfold,
                    selected_children.clone(),
                    &assumptions,
                    lifecycle,
                )
                .map_err(InstanceUnfoldError::Construction)
        } else if !unfold {
            execution
                .core
                .fold_resource_instance_with_children_under(
                    context.function,
                    context.arguments,
                    self.facts(),
                    instance,
                    selected_children.clone(),
                    &assumptions,
                    lifecycle,
                )
                .map_err(InstanceUnfoldError::Construction)
        } else {
            execution.core.unfold_resource_instance_with_children(
                context.function,
                context.arguments,
                self.facts(),
                instance,
                selected_children.clone(),
                execution.presentation.refuting_exit_match_arm,
                lifecycle,
            )
        }
        .map_err(|error| {
            let refusal = match error {
                InstanceUnfoldError::Construction(refusal) => refusal,
                InstanceUnfoldError::Recording(error) => {
                    return self.step_error_resource_rewrite(error);
                }
            };
            let comparison = if crate::surface::proof_trace::enabled_for(self.claim_label()) {
                crate::surface::proof_trace::ChildArgumentTrace::from_refusal(
                    &refusal,
                    self.facts().assumptions(),
                )
                .map(|mut comparison| {
                    comparison.name_values(|left, right| self.trace_pointer_pair(left, right));
                    comparison
                })
            } else {
                None
            };
            let declaration = match &refusal {
                // The kernel names the fact as its declaration spells it, in
                // the kernel's own fact order; the surface body's list can
                // hold the facts in another order.
                crate::kernel::ResourceRewriteRefusal::BodyFactNotEstablished {
                    spelling: Some(spelling),
                    ..
                } => Some(spelling.clone()),
                crate::kernel::ResourceRewriteRefusal::BodyFactNotEstablished {
                    arm,
                    index,
                    ..
                }
                | crate::kernel::ResourceRewriteRefusal::BodyFactPrerequisiteNotEstablished {
                    arm,
                    index,
                    ..
                } => context
                    .resource_environment
                    .get(instance.name())
                    .and_then(|definition| {
                        let source = match arm {
                            None => definition.composite_body()?.facts().get(*index).cloned(),
                            Some(variant) => crate::surface::validation::resource_match_arm_scopes(
                                definition,
                                |name| {
                                    context
                                        .spec_definitions
                                        .functions
                                        .algebraic_type_definitions
                                        .get(name)
                                },
                                |name| context.resource_environment.get(name),
                            )
                            .ok()?
                            .into_iter()
                            .find(|(name, _, _)| name == variant)
                            .and_then(|(_, _, arm)| {
                                arm.composite_body()?.facts().get(*index).cloned()
                            }),
                        }?;
                        Some(crate::surface::printing::authored_click_proposition(
                            &source,
                        ))
                    }),
                _ => None,
            };
            // The kernel spells only an unmatched body's facts; an arm's fact
            // is named here as its declaration writes it, so the summary says
            // which fact failed rather than only its position.
            let mut summary = refusal.describe_for(operation);
            if let (
                crate::kernel::ResourceRewriteRefusal::BodyFactNotEstablished {
                    spelling: None,
                    ..
                },
                Some(declaration),
            ) = (&refusal, &declaration)
            {
                summary.push_str(&format!(": `{declaration}`"));
            }
            // The instantiated fact the fold could not establish is the
            // refused step's goal, reported on the standard `goal:` line.
            let requirement = match &refusal {
                crate::kernel::ResourceRewriteRefusal::ChildArgumentNotEstablished {
                    actual,
                    required,
                    ..
                } => {
                    let term = |value: &AlgebraicValue| match value {
                        AlgebraicValue::Program(value) => Term::ProgramValue(value.clone().into()),
                        AlgebraicValue::Integer(value) => Term::Integer(value.clone().into()),
                        AlgebraicValue::Algebraic(value) => Term::Algebraic(value.clone().into()),
                    };
                    Some((
                        "goal",
                        Box::new(Proposition::Equal(term(actual), term(required))),
                        None,
                    ))
                }
                crate::kernel::ResourceRewriteRefusal::BodyFactNotEstablished {
                    proposition,
                    ..
                }
                | crate::kernel::ResourceRewriteRefusal::BodyFactPrerequisiteNotEstablished {
                    proposition,
                    ..
                } => Some(("goal", proposition.clone(), declaration)),
                _ => None,
            };
            // A fold of a resource that declares no field proposes the
            // hidden record its body facts read; the refusal shows it.
            let proposed = (!unfold
                && instance
                    .schema()
                    .fields()
                    .iter()
                    .all(|(name, _)| name.contains('.')))
            .then(|| Arc::new(instance.clone()));
            let error =
                self.step_error_with_proposed_record(summary, comparison, requirement, proposed);
            match &refusal {
                crate::kernel::ResourceRewriteRefusal::BodyResourceMissing(resource) => {
                    error.with_missing_resource(resource)
                }
                _ => error,
            }
        })?;
        if collecting {
            // Explicit constructors already provide the source of their
            // arguments and fields. Pair body clauses by the producer's
            // ordinal, rather than reconstructing those values from state.
            let mut written = BTreeMap::new();
            let source_body = if let (Some(fields), ResourceClause::Named { resource, .. }) =
                (&binding.fold_fields, resource)
                && let ResourceClause::Declared {
                    name, arguments, ..
                } = resource.as_ref()
                && let Some(source_definition) = context.resource_environment.get(name)
                && let Some(body) = source_definition.composite_body()
            {
                written.extend(source_definition.parameters().iter().zip(arguments).map(
                    |(parameter, argument)| {
                        // The application gives its argument a machine
                        // type. Keep it when the body fact moves the
                        // argument into an Integer arithmetic context.
                        let argument = if crate::surface::parser::has_arithmetic_spine(argument)
                            && crate::surface::lowering::pure_function_parameter_scalar_type(
                                parameter,
                            )
                            .is_some()
                        {
                            crate::surface::lowering::pure_function_parameter_argument(
                                parameter, argument,
                            )
                        } else {
                            argument.clone()
                        };
                        (parameter.name().to_owned(), argument)
                    },
                ));
                written.extend(fields.iter().cloned());
                // A field supplies the type of a contextual literal.
                // Preserve that type when the initializer is substituted
                // into an independently written obligation.
                for field in source_definition.fields() {
                    if *field.click_type() == ClickType::Integer
                        && let Some(value) = written.get_mut(field.name())
                    {
                        *value = SyntaxTerm::IntegerContext(Box::new(value.clone()));
                    } else if let Some(value) = written.get_mut(field.name()) {
                        // The kernel evaluates the initializer at the field's
                        // declared type. Keep that same conversion in the
                        // independently printed prerequisite: n + 1 for an
                        // int32 field must not become Integer arithmetic.
                        *value = crate::surface::lowering::pure_function_parameter_argument(
                            &FunctionParameter {
                                name: field.name().to_owned(),
                                click_type: field.click_type().clone(),
                                struct_name: None,
                                function_pointer_signature: None,
                                constant: false,
                                pointee_constant: false,
                                reference: false,
                            },
                            value,
                        );
                    }
                }
                match &body.matched {
                    None => Some(context.resource_environment.fold_source(name)?.body.clone()),
                    Some(matched) => match written.get(&matched.field) {
                        Some(SyntaxTerm::AlgebraicConstructor {
                            variant, arguments, ..
                        }) => {
                            let (bindings, arm) = context
                                .resource_environment
                                .fold_source(name)?
                                .arms
                                .get(variant)
                                .ok_or_else(|| {
                                    self.step_error(format!(
                                        "{operation} constructor has no source arm"
                                    ))
                                })?;
                            let arguments = arguments.clone();
                            // Constructor fields have their declared types,
                            // including the implicit object-pointer coercion
                            // of a void* field. Preserve that conversion in
                            // the source obligation just as constructor
                            // lowering does in the kernel term.
                            written.extend(bindings.iter().cloned().zip(arguments).map(
                                |((name, click_type), argument)| {
                                    let value = if click_type == ClickType::Integer {
                                        SyntaxTerm::IntegerContext(Box::new(argument))
                                    } else {
                                        crate::surface::lowering::pure_function_parameter_argument(
                                            &FunctionParameter {
                                                name: name.clone(),
                                                click_type,
                                                struct_name: None,
                                                function_pointer_signature: None,
                                                constant: false,
                                                pointee_constant: false,
                                                reference: false,
                                            },
                                            &argument,
                                        )
                                    };
                                    (name, value)
                                },
                            ));
                            Some(arm.clone())
                        }
                        _ => None,
                    },
                }
            } else {
                None
            };
            let selected_by_name = selected_children
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .cloned()
                .collect::<BTreeMap<_, _>>();
            let mut child_renames = BTreeMap::new();
            if let Some(body) = source_body.as_ref() {
                let children = body
                    .children
                    .iter()
                    .map(|child| (&child.name, child.identity))
                    .chain(body.contains().iter().filter_map(|clause| {
                        if let ResourceClause::Named { binding, .. } = clause {
                            Some((&binding.name, binding.identity.instance()?))
                        } else {
                            None
                        }
                    }));
                for (child_name, child_identity) in children {
                    let actual = selected_by_name.get(child_name).ok_or_else(|| {
                        self.step_error(format!("{operation} body child has no selected instance"))
                    })?;
                    // The child is spelled as this step's source names it.
                    let name = binding
                        .child_bindings
                        .as_deref()
                        .unwrap_or(&[])
                        .iter()
                        .find_map(|(slot, name, _)| (slot == child_name).then_some(name))
                        .ok_or_else(|| {
                            self.step_error(format!("{operation} body child has no source name"))
                        })?;
                    child_renames.insert(
                        child_name.clone(),
                        crate::surface::lowering::InstanceRename {
                            name: name.to_string(),
                            identity: child_identity.into(),
                            target_identity: Some(*actual),
                        },
                    );
                }
            }
            for clause in &rewrite.body_clauses {
                let declared = context.resource_environment.fold_source(instance.name())?;
                let body = match &clause.arm {
                    None => &declared.body,
                    Some(arm) => {
                        &declared
                            .arms
                            .get(arm)
                            .ok_or_else(|| {
                                self.step_error(format!(
                                    "{operation} body clause lost its source arm"
                                ))
                            })?
                            .1
                    }
                };
                let ordinal = if clause.arm.is_none() {
                    definition
                        .fact_source_index(clause.ordinal)
                        .ok_or_else(|| {
                            self.step_error(format!(
                                "{operation} body clause lost its source index"
                            ))
                        })?
                } else {
                    clause.ordinal
                };
                let declared_fact = body.facts().get(ordinal).ok_or_else(|| {
                    self.step_error(format!("{operation} body clause lost its source ordinal"))
                })?;
                let summary = crate::kernel::ResourceRewriteRefusal::BodyFactNotEstablished {
                    arm: clause.arm.clone(),
                    index: ordinal,
                    count: body.facts().len(),
                    spelling: Some(crate::surface::printing::authored_click_proposition(
                        declared_fact,
                    )),
                    proposition: Box::new(clause.proposition.clone()),
                }
                .describe_for(operation);
                let mut refusal =
                    ClickError::new(summary).with_unresolved_requirement(&clause.obligation());
                if let Some(body) = source_body.as_ref() {
                    let source_ordinal = if clause.arm.is_none() {
                        definition
                            .fact_source_index(clause.ordinal)
                            .ok_or_else(|| {
                                self.step_error(format!(
                                    "{operation} body clause lost its source index"
                                ))
                            })?
                    } else {
                        clause.ordinal
                    };
                    let source = body.facts().get(source_ordinal).ok_or_else(|| {
                        self.step_error(format!("{operation} body clause lost its source ordinal"))
                    })?;
                    let source = crate::surface::lowering::substitute_click_proposition_in(
                        source,
                        &crate::surface::lowering::ContractSubstitutions::for_fold_body(
                            &written,
                            &child_renames,
                        ),
                    )
                    .map_err(ClickError::new)?;
                    std::sync::Arc::make_mut(
                        refusal
                            .unresolved_requirement
                            .as_mut()
                            .expect("just attached"),
                    )
                    .surface = Some(source);
                }
                crate::surface::proof::execution_planning::refuse_or_record_open_obligation(
                    refusal,
                )?;
            }
        }
        if !witness_names.is_empty() {
            self.bind_unfold_witness_outputs(
                &mut locals,
                outcome.map_or(&*execution.core.state, |goal| &*goal.data.core.state),
                witness_names,
                definition
                    .witnesses()
                    .iter()
                    .map(|witness| witness.name())
                    .zip(&rewrite.witness_values),
            )?;
        }
        let mut opened_child_paths = Vec::new();
        if unfold
            && let Some(crate::kernel::InstanceConsumption::Opened { children, .. }) = rewrite
                .state
                .resources()
                .instance_consumption(instance.identity())
        {
            let parent = crate::surface::printing::format_resource_call(resource);
            let aliases = selected_children
                .as_deref()
                .unwrap_or(&[])
                .iter()
                .map(|(slot, _)| slot.as_str())
                .collect::<BTreeSet<_>>();
            for (slot, identity) in children.iter() {
                crate::instrumentation::record_deterministic_work(1);
                if !aliases.contains(slot.as_str()) {
                    let path = format!("{parent}.{slot}");
                    opened_child_paths.push((path, *identity));
                }
            }
        }
        let clause_presentations = if unfold {
            let source_bindings = rewrite.body_clauses.first().and_then(|clause| {
                let variant = clause.arm.as_deref()?;
                context
                    .resource_environment
                    .get(instance.name())?
                    .composite_body()?
                    .matched
                    .as_ref()?
                    .arms
                    .iter()
                    .find(|arm| arm.variant == variant)
                    .map(|arm| arm.bindings.as_slice())
            });
            let in_scope = source_bindings.filter(|names| {
                names.iter().all(|name| {
                    self.state().locals().values.contains_key(name)
                        || self.state().locals().integer_values.contains_key(name)
                })
            });
            crate::surface::proof::resources::pair_instance_body_clause_presentations(
                context.resource_environment,
                context.spec_definitions.functions,
                instance,
                Some(&binding.name),
                &rewrite.body_clauses,
                &parameter_values(context.parameter_binding())?,
                in_scope,
            )?
        } else {
            Vec::new()
        };
        let mut after = rewrite.state;
        if !unfold {
            // A fold that builds the instance from an earlier instance's field
            // value is where that value is introduced into this one: the path
            // records it here, so it raises as this binder's field once the
            // instance it came from is consumed. One lookup per field.
            for (field_index, ((field, _), value)) in instance
                .schema()
                .fields()
                .iter()
                .zip(instance.fields())
                .enumerate()
            {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(variable) = crate::kernel::model_fields::algebraic_value_variable(value)
                {
                    after.record_moved_model_field(
                        variable,
                        crate::kernel::model_fields::ModelFieldHolder {
                            identity: instance.identity(),
                            field: std::sync::Arc::from(field.as_str()),
                            field_index,
                            owner: Some(std::sync::Arc::from(binding.name.as_str())),
                        },
                    );
                }
                after.record_held_algebraic_field(instance, field_index, field);
            }
        }
        let added = rewrite.semantic_facts;
        // The kernel producer pairs these checked clauses with the facts it
        // introduced. Consume that result directly; comparing the freshly
        // produced facts again would reject equivalent retained carriers.
        for clause in clause_presentations {
            // Keep the producer's paired declaration spelling in the exact
            // source index as well as its binder metadata. A later fold can
            // state this obligation without recovering proof-local names.
            execution
                .presentation
                .surface_propositions
                .record_lowering(&clause.source, &clause.checked.proposition)?;
            execution.presentation.resource_body_clauses.push(clause);
        }
        // The names this step binds enter the path's proof scope: the
        // instance it folds or unfolds, and on unfold each child: a named
        // child by its name, an unnamed one by its path such as
        // `r.child.item`, the spelling the opening gives it.
        // The state records the same names on the instances, so a kernel
        // refusal about them can spell them.
        let scope = &mut execution.presentation.recorded_states;
        scope.bind_scope_name(&binding.name, instance.identity(), instance.name());
        after = after.with_instance_source_name(instance.identity(), &binding.name);
        if unfold && let Some(children) = binding.child_bindings.as_ref() {
            for (_, name, identity) in children.iter() {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(child) = after.resource_instance_at_path(*identity, &[]).cloned() {
                    scope.bind_scope_name(name, *identity, child.name());
                    after = after.with_instance_source_name(*identity, name);
                    for (field_index, (field, ty)) in child.schema().fields().iter().enumerate() {
                        crate::instrumentation::record_deterministic_work(1);
                        if matches!(ty, crate::kernel::ResourceFieldType::Algebraic(_))
                            && child.fields().get(field_index).is_some_and(|value| {
                                crate::kernel::model_fields::algebraic_value_variable(value)
                                    .is_some()
                            })
                        {
                            after.record_held_algebraic_field(&child, field_index, field);
                        }
                    }
                }
            }
        }
        for (path, identity) in opened_child_paths {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(child) = after.resource_instance_at_path(identity, &[]) {
                scope.bind_scope_name(&path, identity, child.name());
                after = after.with_instance_source_name(identity, &path);
            }
        }
        let updated_branch = if let Some(goal) = outcome {
            execution.core.state = after.clone().into();
            let mut updated = goal.clone();
            let mut data = (*goal.data).clone();
            data.core.state = after.into();
            // An outcome records its points in its own presentation, so the
            // names this step bound take effect there too.
            data.presentation
                .recorded_states
                .restore_scope_names(execution.presentation.recorded_states.scope_names().clone());
            updated.data = Arc::new(data);
            OpenBranch::function_outcome(
                updated,
                BranchState {
                    facts,
                    execution: Some(Arc::new(execution)),
                },
            )
        } else {
            execution.core.state = after.into();
            branch.with_state(BranchState {
                facts,
                execution: Some(Arc::new(execution)),
            })
        };
        Ok(CheckedFocusedTransition {
            locals,
            branch: Some(updated_branch),
            added_facts: added.clone(),
            checked_facts: added,
        })
    }

    /// Select and open the exact written instance, retaining the template
    /// needed to restore its identity and fields at scope exit.
    pub(super) fn open_named_instance(
        &self,
        resource: &ResourceClause,
        state: &ExecutionState,
    ) -> Result<(CheckedFocusedTransition, OpenResourceRestoration), ClickError> {
        let ResourceClause::Named { binding, .. } = resource else {
            return Err(self.step_error("`with` after function exit requires a named resource"));
        };
        let instance = state
            .resource_instance_at_path(binding.instance()?, &binding.children)
            .ok_or_else(|| {
                self.step_error(format!(
                    "`with` requires a held instance `{}`",
                    binding.name
                ))
            })?;
        let transition =
            self.apply_instance_rewrite(binding, resource, true, Some(instance), &[], false)?;
        Ok((
            transition,
            OpenResourceRestoration::Named(Arc::new(instance.clone())),
        ))
    }

    pub(in crate::surface::proof) fn open_outcome_resource_scope(
        &self,
        resource: &OpenTarget,
    ) -> Result<(Self, OpenResourceRestoration), ClickError> {
        let outcome = self.focused_outcome_data().ok_or_else(|| {
            self.step_error("`with` after function exit requires a returned outcome")
        })?;
        let (transition, restoration) = match resource {
            OpenTarget::Iterated(target) => self.open_iterated_scope(target)?,
            OpenTarget::Composite(resource @ ResourceClause::Named { .. }) => {
                self.open_named_instance(resource, &outcome.core.state)?
            }
            OpenTarget::Composite(resource) => {
                let (transition, preserve_exposed_body) =
                    self.open_outcome_composite(resource, resource, &[], ResourceBodyAccess::Open)?;
                (
                    transition,
                    OpenResourceRestoration::Declared {
                        preserve_exposed_body,
                    },
                )
            }
        };
        let opened = Self {
            state: self.publish_checked_transition(transition)?,
            ..self.clone()
        };
        Ok((opened, restoration))
    }

    /// Close an ordinary named scope using the instance selected at its entry.
    pub(in crate::surface::proof) fn restore_open_instance(
        &self,
        resource: &ResourceClause,
        instance: &crate::kernel::ResourceInstance,
    ) -> Result<Self, ClickError> {
        let ResourceClause::Named { binding, .. } = resource else {
            unreachable!("a named scope retains its written resource binding")
        };
        let transition =
            self.apply_instance_rewrite(binding, resource, false, Some(instance), &[], false)?;
        Ok(Self {
            state: self.publish_checked_transition(transition)?,
            ..self.clone()
        })
    }

    pub(in crate::surface::proof) fn holds_open_instance(
        &self,
        instance: &crate::kernel::ResourceInstance,
    ) -> Result<bool, ClickError> {
        let state = if let Some(outcome) = self.focused_outcome_data() {
            &outcome.core.state
        } else {
            let execution = self
                .branch_execution()
                .ok_or_else(|| self.step_error("with block lost its execution state"))?;
            &execution.core.state
        };
        Ok(state.resources().owned_instance(instance.identity()) == Some(instance))
    }

    /// Retain the explicit fold written at a returning scope arm's close.
    pub(in crate::surface::proof) fn apply_explicit_open_instance_fold(
        &self,
        resource: &ResourceClause,
        instance: &crate::kernel::ResourceInstance,
    ) -> Result<Self, ClickError> {
        let restored = self.restore_open_instance(resource, instance)?;
        Ok(Self {
            node: ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(ProofStep::FoldResource(resource.clone())),
            ),
            ..restored
        })
    }

    /// The proof locals after `let { field: name, ... } = unfold(instance)`
    /// binds each named C-typed field of `instance` to its folded C value,
    /// which lowers exactly as a matched constructor payload does.
    fn bind_unfolded_instance_fields(
        &self,
        binding: &ResourceInstanceBinding,
        instance: &crate::kernel::ResourceInstance,
        execution: &ExecutionProofState,
    ) -> Result<ProofLocals, ClickError> {
        let mut locals = self.state().locals().clone();
        let Some(children) = binding.child_bindings.as_ref() else {
            return Ok(locals);
        };
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Ok(locals);
        };
        for (slot, name, _) in children.iter() {
            let Some(index) = instance
                .schema()
                .fields()
                .iter()
                .position(|(field, _)| field == slot)
            else {
                continue;
            };
            if name == "result"
                || locals.values.contains_key(name)
                || locals.integer_values.contains_key(name)
                || execution.core.state.locals().contains_name(name)
                || context
                    .parsed_function
                    .parameters()
                    .iter()
                    .any(|parameter| parameter.name() == name)
            {
                return Err(
                    self.step_error(format!("unfold field binding `{name}` is already in scope"))
                );
            }
            match instance.fields().get(index).expect("checked field index") {
                crate::kernel::ResourceFieldValue::Program(value) => {
                    locals.set_values(locals.values.with_inserted(
                        name.clone(),
                        SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone())),
                    ));
                }
                // Declaration expansion admits only C-typed field binders.
                crate::kernel::ResourceFieldValue::Integer(_)
                | crate::kernel::ResourceFieldValue::Algebraic(_) => {
                    return Err(self.step_error(format!(
                        "field `{slot}` of `{}` is not C-typed; an unfold pattern binds only C scalar and pointer fields",
                        instance.name()
                    )));
                }
            }
        }
        Ok(locals)
    }

    pub(in crate::surface::proof) fn named_range_fold_candidates(
        &self,
        application: &ClickFunctionApplication,
    ) -> Vec<TheoremApplication> {
        let definitions = match self.context.as_ref() {
            ProofContext::Pure(context) => context.spec_definitions,
            ProofContext::FixedState(context) => context.spec_definitions,
            ProofContext::Execution(context) => context.spec_definitions,
        };
        let Some(definition) = definitions.functions.get(&application.name) else {
            return Vec::new();
        };
        let make = |law: &str, arguments: Vec<SyntaxTerm>| TheoremApplication {
            name: format!("integer_range_fold_{law}"),
            arguments: vec![SyntaxTerm::Call {
                name: application.name.clone(),
                arguments,
            }],
        };
        let mut candidates = vec![make("empty", application.arguments.clone())];
        if let Ok(position) = self.function_range_fold_endpoint_position(definition)
            && position < application.arguments.len()
        {
            let mut arguments = application.arguments.clone();
            let one = SyntaxTerm::IntegerLiteral("1".into());
            let int32_one = crate::kernel::program_expression::int32_literal(1);
            let uint64_one = crate::kernel::program_expression::uint64_literal(1);
            let signed_one = SyntaxTerm::ProgramExpression(int32_one.clone());
            let unsigned_one = SyntaxTerm::ProgramExpression(uint64_one.clone());
            // Match the kernel's predecessor normalization so the written
            // `integer_range_fold_append` argument and the recorded surface
            // spelling agree with the normalized predecessor fact on cold replay.
            arguments[position] = match &arguments[position] {
                SyntaxTerm::Add(original, offset)
                    if **offset == one || **offset == signed_one || **offset == unsigned_one =>
                {
                    original.as_ref().clone()
                }
                SyntaxTerm::ProgramExpression(ProgramExpression::Add(original, offset))
                    if **offset == int32_one || **offset == uint64_one =>
                {
                    SyntaxTerm::ProgramExpression(original.as_ref().clone())
                }
                endpoint => SyntaxTerm::Subtract(Box::new(endpoint.clone()), Box::new(one)),
            };
            candidates.push(make("append", arguments));
        }
        candidates
    }

    pub(in crate::surface::proof) fn named_range_fold_steps(
        &self,
        application: &TheoremApplication,
    ) -> Result<Option<Vec<ProofStep>>, ClickError> {
        let append = match application.name.as_str() {
            "integer_range_fold_empty" => false,
            "integer_range_fold_append" => true,
            _ => return Ok(None),
        };
        let [SyntaxTerm::Call { name, arguments }] = application.arguments.as_slice() else {
            return Ok(None);
        };
        let definitions = match self.context.as_ref() {
            ProofContext::Pure(context) => context.spec_definitions,
            ProofContext::FixedState(context) => context.spec_definitions,
            ProofContext::Execution(context) => context.spec_definitions,
        };
        let Some(definition) = definitions.functions.get(name) else {
            return Ok(None);
        };
        if arguments.len() != definition.parameters().len() {
            return Err(self.step_error(format!(
                "function `{name}` expects {} argument(s), got {}",
                definition.parameters().len(),
                arguments.len()
            )));
        }
        let body = definition.body().ok_or_else(|| {
            self.step_error(format!("range-fold laws require a definition for `{name}`"))
        })?;
        let substitutions = definition
            .parameters()
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| {
                (
                    parameter.binding_name(),
                    crate::surface::lowering::pure_function_parameter_argument(parameter, argument),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let fold = substitute_contract_expression(body, &substitutions)
            .and_then(|body| lambdas::reduce_head_fully(&body).map(|body| body.into_owned()))
            .map_err(|error| self.step_error(error))?;
        if !matches!(fold, SyntaxTerm::RangeFold { .. }) {
            return Err(self.step_error(format!(
                "range-fold laws require an Integer range-fold definition for `{name}`"
            )));
        }

        let mut whole_arguments = arguments.clone();
        if append {
            let position = self.function_range_fold_endpoint_position(definition)?;
            let endpoint = &mut whole_arguments[position];
            let one = SyntaxTerm::IntegerLiteral("1".to_string());
            let unsigned_one =
                SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint64_literal(1));
            *endpoint = match &*endpoint {
                SyntaxTerm::Subtract(original, offset)
                    if **offset == one || **offset == unsigned_one =>
                {
                    original.as_ref().clone()
                }
                endpoint => SyntaxTerm::Add(Box::new(endpoint.clone()), Box::new(one)),
            };
        }
        let reveal = |arguments| {
            ProofStep::Reveal(SyntaxProposition::PredicateCall {
                name: name.clone(),
                arguments,
            })
        };
        let mut steps = vec![reveal(arguments.clone())];
        if append {
            steps.push(reveal(whole_arguments.clone()));
        }
        steps.push(ProofStep::ApplyTheorem(TheoremApplication {
            name: application.name.clone(),
            arguments: vec![crate::surface::lowering::pure_function_result_value(
                definition, fold,
            )],
        }));
        let conclusion = self
            .named_range_fold_equation_surface(
                &ClickFunctionApplication {
                    name: name.clone(),
                    arguments: whole_arguments,
                },
                &ClickFunctionApplication {
                    name: name.clone(),
                    arguments: arguments.clone(),
                },
                definition,
                append,
            )?
            .ok_or_else(|| self.step_error("range-fold law has no source equation"))?;
        steps.push(ProofStep::Have {
            proposition: conclusion,
            proof: Box::new(ProofCertificate::from_steps(vec![ProofStep::CloseByFact])?),
        });
        Ok(Some(steps))
    }

    /// `reveal(f(args))`, or with `selector` `reveal(at(selector, f(args)))`:
    /// the defining equation of the application at that program point,
    /// `at(selector, f(args)) == at(selector, body)`.
    pub(super) fn apply_function_definition_at(
        &self,
        application: &ClickFunctionApplication,
        selector: Option<&ProgramPointSelector>,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let mut referenced = crate::surface::binders::BinderSet::new();
        for argument in &application.arguments {
            collect_contract_expression_referenced_binders(argument, &mut referenced);
        }
        let referenced_names = referenced.into_iter().collect::<Vec<_>>();
        let local_algebraic_values = |inherited: PersistentBinderMap<SpecAlgebraicExpression>| {
            referenced_names
                .iter()
                .filter_map(|name| {
                    self.known_algebraic_value(name)
                        .or_else(|| inherited.get(name))
                        .cloned()
                        .map(|value| (name.clone(), value))
                })
                .collect::<PersistentBinderMap<_>>()
        };
        match self.context.as_ref() {
            ProofContext::Pure(context) => {
                // Select only named locals, with lexical binders taking
                // precedence over a same-named theorem parameter.
                let mut integer_values = context.theorem_context.integer_values.clone();
                for name in &referenced_names {
                    if let Some(value) = self.local_integer_values().get(name) {
                        integer_values = integer_values.with_inserted(name.clone(), value.clone());
                    }
                }
                let state = ExecutionState::at_point(&context.theorem_context.point);
                self.apply_function_definition_in_state(
                    application,
                    context.theorem_context.values.clone(),
                    context.theorem_context.array_refs.clone(),
                    local_algebraic_values(
                        self.structural_induction_setup()
                            .map(|setup| setup.algebraic_values.clone())
                            .unwrap_or_default(),
                    ),
                    &integer_values,
                    FixedStateFrame::new(&state, &state, None, &RecordedStates::new()),
                    context.spec_definitions,
                    ParameterBinding::default(),
                    Some(&context.theorem_context.native_parameter_types),
                    selector,
                )
            }
            ProofContext::FixedState(context) => {
                let values = parameter_values(context.parameter_binding)?;
                let array_refs = array_refs_for_parameters(
                    context.parameter_binding.parameters,
                    &values,
                    &context.fixed_state.state.program_point(),
                );
                let (values, array_refs) =
                    contract_environment_at_state(&values, &array_refs, context.fixed_state.state);
                self.apply_function_definition_in_state(
                    application,
                    values,
                    array_refs,
                    local_algebraic_values(Default::default()),
                    &self.local_integer_values(),
                    context.fixed_state,
                    context.spec_definitions,
                    context.parameter_binding,
                    None,
                    selector,
                )
            }
            ProofContext::Execution(_) if self.focused_outcome_data().is_some() => {
                let view = self
                    .outcome_fixed_state_view()
                    .expect("a focused outcome judgment resolves its fixed-state view");
                let values = parameter_values(view.parameter_binding)?;
                let array_refs = array_refs_for_parameters(
                    view.parameter_binding.parameters,
                    &values,
                    &view.fixed_state.state.program_point(),
                );
                let (values, array_refs) =
                    contract_environment_at_state(&values, &array_refs, view.fixed_state.state);
                self.apply_function_definition_in_state(
                    application,
                    values,
                    array_refs,
                    local_algebraic_values(Default::default()),
                    &self.local_integer_values(),
                    view.fixed_state,
                    view.spec_definitions,
                    view.parameter_binding,
                    None,
                    selector,
                )
            }
            ProofContext::Execution(context) => {
                let execution = self
                    .execution()
                    .ok_or_else(|| self.step_error("reveal lost its semantic execution state"))?;
                let values = parameter_values(context.parameter_binding())?;
                let array_refs = array_refs_for_parameters(
                    context.parsed_function.parameters(),
                    &values,
                    &execution.core.state.program_point(),
                );
                let (values, array_refs) =
                    contract_environment_at_state(&values, &array_refs, &execution.core.state);
                let pre_state =
                    context.old_reference_state(&execution.core.frontier, &execution.core.state);
                self.apply_function_definition_in_state(
                    application,
                    values,
                    array_refs,
                    local_algebraic_values(Default::default()),
                    &self.local_integer_values(),
                    FixedStateFrame::new(
                        pre_state,
                        &execution.core.state,
                        None,
                        &execution.presentation.recorded_states,
                    ),
                    context.spec_definitions,
                    context.parameter_binding(),
                    None,
                    selector,
                )
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_function_definition_in_state(
        &self,
        application: &ClickFunctionApplication,
        values: ProgramValueBindings,
        array_refs: ClickArrayRefs,
        algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
        integer_values: &PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
        fixed_state: FixedStateFrame<'_>,
        spec_definitions: SpecDefinitions<'_>,
        parameters: ParameterBinding<'_>,
        click_parameter_types: Option<&BTreeMap<String, ClickType>>,
        selector: Option<&ProgramPointSelector>,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        // The parameters the unfolded arguments name, which the lowering
        // declares them as: their widths and the structs they point to.
        let parameter_pointer_element_widths =
            crate::surface::lowering::parameter_pointer_element_widths(parameters.parameters);
        // The environment the unfolded equations are lowered in: the
        // values, as the parameters and a theorem's native parameters they
        // bind declare them.
        let environment = |values, array_refs| {
            let environment =
                ContractEnvironment::new(values, array_refs).with_parameters(parameters);
            match click_parameter_types {
                Some(types) => environment.with_click_parameter_types(types),
                None => environment,
            }
        };
        // Both sides of an equation at a program point are read there.
        let at_point = |expression: SyntaxTerm| match selector {
            Some(selector) => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(expression),
            },
            None => expression,
        };
        let tactic = "reveal";
        let definition = spec_definitions
            .functions
            .get(&application.name)
            .ok_or_else(|| {
                self.step_error(format!(
                    "unknown pure function `{}` in `{tactic}`",
                    application.name
                ))
            })?;
        let checked_arguments = application
            .arguments
            .iter()
            .map(|argument| self.substitute_fixed_state_locals_in_expression(argument))
            .collect::<Result<Vec<_>, _>>()?;
        let variable_types = generics::concrete_variable_types(&values, &algebraic_values);
        let argument_type = |argument: &SyntaxTerm| {
            generics::syntactic_expression_type(argument, &variable_types).or_else(|| {
                let SyntaxTerm::Call { name, .. } = argument else {
                    return None;
                };
                let called = spec_definitions.functions.get(name)?;
                called
                    .type_parameters()
                    .is_empty()
                    .then(|| called.return_type().clone())
            })
        };
        let definition = generics::instantiate_function_for_surface_call_with_variables(
            definition,
            &checked_arguments,
            &variable_types,
        )
        .map_err(|message| self.step_error(message))?;
        let Some(definition_body) = definition.body() else {
            return Err(self.step_error(format!(
                "`{tactic}` cannot open `{}`: it is a library primitive operation with no definition; cite its axioms instead",
                application.name
            )));
        };
        if application.arguments.len() != definition.parameters().len() {
            return Err(self.step_error(format!(
                "function `{}` expects {} argument(s), got {}",
                definition.name(),
                definition.parameters().len(),
                application.arguments.len()
            )));
        }

        // The defining equation binds each argument to the parameter it is
        // passed for, rather than writing it into the body: the body is
        // lowered once with its parameters bound to the arguments' values.
        let arguments = definition
            .parameters()
            .iter()
            .zip(&checked_arguments)
            .map(|(parameter, argument)| {
                (
                    parameter,
                    crate::surface::lowering::pure_function_parameter_argument_of_type(
                        parameter,
                        argument,
                        argument_type(argument).as_ref(),
                    ),
                )
            })
            .collect::<Vec<_>>();
        let select_arms = match definition.return_type() {
            ClickType::Algebraic(_) => true,
            ClickType::Program(ty) => ty.to_kernel_type() == ProgramType::Int32,
            _ => false,
        };
        let checked_body = bound_function_body(
            definition_body,
            definition.return_type(),
            &arguments,
            select_arms,
            spec_definitions.functions,
        )
        .map_err(|message| {
            self.step_error(format!(
                "could not instantiate function `{}` for `{tactic}`: {message}",
                application.name
            ))
        })?;
        let checked_body =
            crate::surface::lowering::pure_function_result_value(&definition, checked_body);
        let checked_equality = SyntaxProposition::Comparison {
            left: at_point(SyntaxTerm::Call {
                name: application.name.clone(),
                arguments: checked_arguments.clone(),
            }),
            operator: ComparisonOperator::Equal,
            right: at_point(checked_body),
        };
        let equality = lower_fixed_state_proposition_through_kernel_with(
            &checked_equality,
            self.facts().assumptions(),
            environment(&values, &array_refs),
            fixed_state,
            spec_definitions,
            FixedStateLoweringOptions {
                algebraic_values: Some(&algebraic_values),
                integer_values: Some(integer_values),
                opaque_click_functions: Some(&BTreeSet::from([application.name.clone()])),
                pointer_element_widths: parameter_pointer_element_widths.clone(),
                ..Default::default()
            },
        )
        .map_err(|message| {
            self.step_error(format!(
                "could not lower defining equation for `{}`: {message}",
                application.name
            ))
        })?;

        let mut locals = self.state().locals().clone();
        let surface_substitutions = definition
            .parameters()
            .iter()
            .zip(application.arguments.iter().zip(&checked_arguments))
            .map(|(parameter, (written_argument, checked_argument))| {
                (
                    parameter.binding_name(),
                    crate::surface::lowering::pure_function_parameter_argument_of_type(
                        parameter,
                        written_argument,
                        argument_type(checked_argument).as_ref(),
                    ),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let surface_body = substitute_contract_expression(
            definition_body,
            crate::surface::lowering::ContractSubstitutions::for_reveal(
                &surface_substitutions,
                definition.parameters().iter(),
            ),
        )
        .map_err(|message| {
            self.step_error(format!(
                "could not instantiate function `{}` for `{tactic}`: {message}",
                application.name
            ))
        })?;
        let surface_body =
            select_known_unfold_body(&surface_body).map_err(|message| self.step_error(message))?;
        let surface_body =
            crate::surface::lowering::pure_function_result_value(&definition, surface_body);
        let surface_equality = SyntaxProposition::Comparison {
            left: at_point(SyntaxTerm::Call {
                name: application.name.clone(),
                arguments: application.arguments.clone(),
            }),
            operator: ComparisonOperator::Equal,
            right: at_point(surface_body),
        };
        locals
            .checked_lowerings
            .record_lowering(&surface_equality, &equality)?;
        let mut facts = self.facts().clone();
        let added_facts = (!facts.contains_top_level(&equality))
            .then(|| equality.clone())
            .into_iter()
            .collect::<Vec<_>>();
        facts = facts.with_kernel_checked_fact(equality.clone());
        let checked_facts = vec![equality.clone()];

        // Reveal constructed this equation under the pre-step facts. Retain
        // that completed judgment on its return path, so a later `have` or
        // resource fold does not treat the equation as an ambient assumption.
        // No checker runs again over the equation produced above.
        if let Some(Obligation::FunctionOutcome(goal)) = self.focused_obligation() {
            let branch_state = &self.focused_branch().expect("focused branch exists").state;
            let root = KernelProofObject::root(
                self.state().locals().clone(),
                OpenBranch::surface_proposition_at_outcome(
                    branch_state.clone(),
                    goal.data.clone(),
                    equality,
                    checked_equality,
                ),
            );
            let completion = root
                .publish_checked_result(self.state().locals().clone(), None, Vec::new(), Vec::new())
                .map_err(|_| self.step_error("checked reveal lost its proposition judgment"))?
                .completed_proposition()
                .ok_or_else(|| self.step_error("checked reveal did not close its proposition"))?;
            let mut execution = branch_state
                .execution
                .as_ref()
                .ok_or_else(|| self.step_error("return reveal lost its execution evidence"))?
                .as_ref()
                .clone();
            execution
                .core
                .record_return_proposition(goal.path_index, completion, self.facts())
                .map_err(|message| self.step_error(message))?;
            let mut state = self.refined_branch_state(facts);
            state.execution = Some(Arc::new(execution));
            return Ok(CheckedFocusedTransition::replacing(
                locals,
                Some(OpenBranch::function_outcome(goal.clone(), state)),
                added_facts,
                checked_facts,
            ));
        }

        let branch = self
            .focused_branch()
            .ok_or_else(|| self.step_error("reveal requires an open goal"))?
            .with_state(self.refined_branch_state(facts));
        Ok(CheckedFocusedTransition {
            locals,
            branch: Some(branch),
            added_facts,
            checked_facts,
        })
    }

    fn function_range_fold_endpoint_position(
        &self,
        definition: &ClickFunctionDefinition,
    ) -> Result<usize, ClickError> {
        let name = definition.name();
        let fold_body = definition
            .body()
            .map(lambdas::reduce_head_fully)
            .transpose()
            .map_err(|message| self.step_error(message))?;
        let Some(SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        }) = fold_body.as_deref()
        else {
            return Err(self.step_error(format!(
                "the append law requires the body of `{name}` to be a range fold"
            )));
        };
        let Some(end_parameter) = fold_end_parameter_binding(end) else {
            return Err(self.step_error(format!(
                "the append law requires the fold end to be a parameter of `{name}`"
            )));
        };
        for (part, what) in [
            (start.as_ref(), "start"),
            (initial.as_ref(), "initial value"),
            (body.as_ref(), "body"),
        ] {
            if contract_expression_reads_binding(part, &end_parameter) {
                return Err(self.step_error(format!(
                    "the fold's {what} also reads endpoint parameter `{end_parameter}` in `{name}`"
                )));
            }
        }
        definition
            .parameters()
            .iter()
            .position(|parameter| parameter.binding_name() == end_parameter)
            .ok_or_else(|| {
                self.step_error(format!(
                    "the fold end `{end_parameter}` is not a parameter of `{name}`"
                ))
            })
    }

    /// Name the law's conclusion using the written prefix and the bound
    /// variables of the definition that supplied the checked fold.
    fn named_range_fold_equation_surface(
        &self,
        whole: &ClickFunctionApplication,
        written: &ClickFunctionApplication,
        definition: &ClickFunctionDefinition,
        append: bool,
    ) -> Result<Option<SyntaxProposition>, ClickError> {
        let body = definition
            .body()
            .expect("checked fold definition has a body");
        let body = lambdas::reduce_head_fully(body).map_err(|error| self.step_error(error))?;
        let SyntaxTerm::RangeFold {
            initial,
            accumulator,
            item,
            body,
            ..
        } = body.as_ref()
        else {
            return Ok(None);
        };
        let call = |application: &ClickFunctionApplication| SyntaxTerm::Call {
            name: application.name.clone(),
            arguments: application.arguments.clone(),
        };
        let mut substitutions = definition
            .parameters()
            .iter()
            .zip(&written.arguments)
            .map(|(parameter, argument)| {
                (
                    parameter.binding_name(),
                    crate::surface::lowering::pure_function_parameter_argument(parameter, argument),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let replacement = if append {
            let position = self.function_range_fold_endpoint_position(definition)?;
            let item_value = crate::surface::lowering::pure_function_parameter_argument(
                &definition.parameters()[position],
                &written.arguments[position],
            );
            substitutions.insert(accumulator.clone().into(), call(written));
            substitutions.insert(item.clone().into(), item_value);
            body
        } else {
            initial
        };
        let mut replacement = replacement.as_ref().clone();
        // The checked item substitution coalesces equal arms. Spell the
        // resulting step the same way so the generated have closes directly.
        // The original conditional still occurs in the raw fold we check.
        if append {
            let mut equal_arms = Vec::new();
            crate::surface::proof::fixed_state_proofs::conversion_conditions::walk_written_expressions(
                &replacement,
                &mut |expression| {
                    if let SyntaxTerm::If { then_branch, else_branch, .. } = expression
                        && then_branch == else_branch
                    {
                        equal_arms.push(SyntaxProposition::Comparison {
                            left: expression.clone(),
                            operator: ComparisonOperator::Equal,
                            right: then_branch.as_ref().clone(),
                        });
                    }
                },
            );
            for equality in equal_arms {
                if let Some(rewritten) = crate::surface::lowering::rewrite_term_by_surface_equality(
                    &replacement,
                    &equality,
                ) {
                    replacement = rewritten;
                }
            }
        }
        let replacement = substitute_contract_expression(&replacement, &substitutions)
            .map_err(|error| self.step_error(error))?;
        Ok(Some(SyntaxProposition::Comparison {
            left: call(whole),
            operator: ComparisonOperator::Equal,
            right: crate::surface::lowering::pure_function_result_value(definition, replacement),
        }))
    }

    /// Unfolds `names` in the selected proposition. A signed character
    /// parameter passed to a predicate's `uint8` bytes first takes its
    /// explicit byte view, as contract lowering and call steps give it: the
    /// kernel instance already reads those bytes as `uint8`, and a
    /// textual substitution would read them through the parameter's signed
    /// type.
    pub(super) fn unfold_predicate_surface(
        &self,
        predicates: &PredicateEnvironment,
        surface: &SyntaxProposition,
        names: &[String],
    ) -> Result<SyntaxProposition, String> {
        let parameters = match self.context.as_ref() {
            ProofContext::FixedState(context) => Some(context.parameter_binding.parameters),
            ProofContext::Execution(context) => Some(context.parameter_binding().parameters),
            ProofContext::Pure(_) => None,
        };
        let elaborated = parameters.and_then(|parameters| {
            crate::surface::lowering::elaborate_character_byte_views(surface, predicates, &|name| {
                parameters
                    .iter()
                    .find(|parameter| parameter.name() == name)
                    .map(crate::languages::interface::ImportedParameter::interface_type)
            })
        });
        unfold_surface_predicates(predicates, elaborated.as_ref().unwrap_or(surface), names)
    }

    /// Read the explicit operands at the selected state, then let the
    /// kernel perform and retain the ownership exchange.
    pub(super) fn apply_iterated_step(
        &self,
        tactic: &IteratedTactic,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let step = self.resolve_iterated_step(tactic)?;
        self.apply_selected_iterated_step(step, || {
            crate::surface::printing::describe_iterated_tactic(tactic)
        })
    }

    fn resolve_iterated_step(
        &self,
        tactic: &IteratedTactic,
    ) -> Result<crate::kernel::IteratedStep, ClickError> {
        let name = tactic.name();
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error(format!("`{name}` requires a resource proof")));
        };
        let outcome = match self.focused_obligation() {
            Some(Obligation::FunctionOutcome(goal)) => Some(goal),
            _ => {
                self.require_execution_frontier(&format!("`{name}`"))?;
                None
            }
        };
        let view = if outcome.is_some() {
            self.outcome_fixed_state_view()
        } else {
            self.execution_frontier_fixed_state_view()
        }
        .ok_or_else(|| self.step_error("iterated ownership lost its proof state"))?;
        let frame = view.fixed_state;
        let state = frame.state;
        let evaluate = |expression: &SyntaxTerm| {
            let expression = self.substitute_fixed_state_locals_in_expression(expression)?;
            let names = contract_expression_referenced_names(&expression);
            let (values, array_refs) =
                contract_environment_for_names(context.parameter_binding(), &names, state)?;
            evaluate_fixed_state_program_value(
                &expression,
                self.facts().assumptions(),
                ContractEnvironment::new(&values, &array_refs)
                    .with_parameters(context.parameter_binding()),
                Default::default(),
                frame,
                context.spec_definitions,
                &BTreeSet::new(),
            )
            .map_err(|message| self.step_error(format!("`{name}` operand: {message}")))
        };
        let (target, unfold) = match tactic {
            IteratedTactic::Unfold(target) => (target, true),
            IteratedTactic::Fold(target) => (target, false),
        };
        let template = if let ResourceClause::Named { binding, .. } = &target.resource {
            state
                .opened_iterated_clause_at_path(binding.instance()?, &binding.children)
                .ok_or_else(|| {
                    self.step_error(format!(
                        "`{}` has no open iterated ownership clause",
                        binding.name
                    ))
                })?
                .clone()
        } else {
            let (selected, result) = match &target.point {
                Some(point) => (
                    selected_program_state(point, frame.pre_state, frame.recorded_states)
                        .map_err(|message| self.step_error(message))?,
                    None,
                ),
                None => (state, frame.result),
            };
            let resource =
                self.substitute_fixed_state_locals_in_resource_arguments(&target.resource)?;
            iterated_template_for_resource(
                context.resource_environment,
                &resource,
                name,
                context.parameter_binding(),
                selected,
                result,
                context.claim_label.printed(),
                context.tactic_index,
                self.facts().assumptions(),
            )?
        };
        Ok(if let Some(index) = &target.index {
            let value = evaluate(index)?;
            let Some((MachineIntegerType::Int32, word)) = value.written_machine() else {
                return Err(self.step_error(format!("`{name}` slot index must be int32")));
            };
            let index = word.written_predicate_operand().into_owned();
            if unfold {
                crate::kernel::IteratedStep::UnfoldSlot { template, index }
            } else {
                crate::kernel::IteratedStep::FoldSlot { template, index }
            }
        } else if unfold {
            crate::kernel::IteratedStep::UnfoldClause { template }
        } else {
            crate::kernel::IteratedStep::FoldClause { template }
        })
    }

    pub(super) fn open_iterated_scope(
        &self,
        target: &IteratedTarget,
    ) -> Result<(CheckedFocusedTransition, OpenResourceRestoration), ClickError> {
        use crate::kernel::IteratedStep;
        let written = IteratedTactic::Unfold(Box::new(target.clone()));
        let step = self.resolve_iterated_step(&written)?;
        let restoration = match &step {
            IteratedStep::UnfoldSlot { template, index } => IteratedStep::FoldSlot {
                template: template.clone(),
                index: index.clone(),
            },
            IteratedStep::UnfoldClause { template } => IteratedStep::FoldClause {
                template: template.clone(),
            },
            _ => unreachable!("an iterated scope opens with unfold"),
        };
        let transition = self.apply_selected_iterated_step(step, || {
            crate::surface::printing::describe_iterated_tactic(&written)
        })?;
        Ok((
            transition,
            OpenResourceRestoration::Iterated(Arc::new(restoration)),
        ))
    }

    pub(super) fn restore_iterated_scope(
        &self,
        step: &crate::kernel::IteratedStep,
    ) -> Result<Self, ClickError> {
        let state = match self.focused_obligation() {
            Some(Obligation::FunctionOutcome(goal)) => Some(&*goal.data.core.state),
            _ => self
                .execution()
                .map(|execution| execution.core.reached_state()),
        };
        if state.is_some_and(|state| {
            crate::kernel::iterated_scope_is_restored(state, step, self.facts().assumptions())
        }) {
            return Ok(self.clone());
        }
        let transition =
            self.apply_selected_iterated_step(step.clone(), || "closing indexed with".into())?;
        Ok(Self {
            state: self.publish_checked_transition(transition)?,
            ..self.clone()
        })
    }

    fn apply_selected_iterated_step(
        &self,
        step: crate::kernel::IteratedStep,
        describe: impl Fn() -> String,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("iterated ownership lost its execution state"))?;
        let refuse = |message| self.step_error(format!("`{}` refused: {message}", describe()));
        let original = self
            .focused_branch()
            .expect("iterated ownership has an open goal");
        let obligation = if let Obligation::FunctionOutcome(goal) = &original.obligation {
            let after = execution
                .core
                .record_return_iterated_step(goal.path_index, &goal.data.core, self.facts(), &step)
                .map_err(refuse)?;
            let mut goal = goal.clone();
            Arc::make_mut(&mut goal.data).core.state = after.into();
            Obligation::FunctionOutcome(goal)
        } else {
            execution.core.state = execution
                .core
                .record_iterated_step(self.facts(), step)
                .map_err(refuse)?
                .into();
            original.obligation.clone()
        };
        let branch = OpenBranch::new(
            obligation,
            BranchState {
                facts: self.facts().clone(),
                execution: Some(Arc::new(execution)),
            },
        );
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(branch),
            added_facts: Vec::new(),
            checked_facts: Vec::new(),
        })
    }

    pub(super) fn apply_resource_subject_observation(
        &self,
        resource: &ResourceSubject,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        #[cfg(test)]
        let _operation = crate::kernel::search::FastOperationScope::enter("observe_memory");
        let view = self.premise_fixed_state_view().ok_or_else(|| {
            self.step_error("memory observation requires a concrete program state")
        })?;
        // Capture the descriptor just as a Resource theorem argument does.
        // The evidence is for current access even when the operands are saved.
        let descriptor = SyntaxProposition::Contains {
            parent: resource.clone(),
            child: ResourceSubject::Emp,
        };
        let Proposition::ResourceContains { parent, .. } =
            self.lower_surface_proposition_direct(&descriptor, "observation operand")?
        else {
            return Err(self.step_error("observation operand has unresolved span requirements"));
        };
        match parent.as_ref() {
            crate::kernel::Resource::Memory(range) => self.record_memory_observation(
                view.fixed_state.state,
                range,
                SyntaxProposition::ResourceViewable {
                    resource: resource.clone(),
                },
            ),
            crate::kernel::Resource::Instance(instance) => self.apply_named_observation(instance),
            _ => Err(self.step_error("observe requires one memory range or named instance")),
        }
    }

    fn apply_memory_observation(
        &self,
        resource: &ResourceClause,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        #[cfg(test)]
        let _operation = crate::kernel::search::FastOperationScope::enter("observe_memory");
        let resource = self.resolve_proof_resource_arguments(resource)?;
        let view = self.premise_fixed_state_view().ok_or_else(|| {
            self.step_error("memory observation requires a concrete program state")
        })?;
        let required = lower_resource_clause_at_current_locals_with_entry_and_assumptions(
            &resource,
            view.parameter_binding,
            view.fixed_state.pre_state,
            view.fixed_state.state,
            view.fixed_state.result,
            self.facts().assumptions(),
        )?;
        let range = required
            .memory_range()
            .ok_or_else(|| self.step_error("memory observation requires one memory range"))?;
        let (ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment)) = resource
        else {
            unreachable!()
        };
        let surface = SyntaxProposition::Loadable { segment };
        self.record_memory_observation(view.fixed_state.state, range, surface)
    }

    fn record_memory_observation(
        &self,
        state: &ExecutionState,
        range: &crate::kernel::MemoryRange,
        surface: SyntaxProposition,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let theorem = crate::kernel::observe_memory_view(state, range).ok_or_else(|| {
            self.step_error(
                "observe requires the exact memory range to be held as a unit owner or view",
            )
        })?;
        let proposition = theorem.proposition().clone();
        let mut locals = self.state().locals().clone();
        locals
            .surface_facts
            .record_lowering(&surface, &proposition)?;
        let added = (!self.facts().contains_top_level(&proposition))
            .then(|| proposition.clone())
            .into_iter()
            .collect();
        let facts = self.facts().with_kernel_checked_fact(proposition.clone());
        Ok(self.checked_fact_transition(locals, facts, false, added, vec![proposition]))
    }

    fn composite_observation_environment(
        &self,
    ) -> Result<(&ProgramFunction, &ResourceEnvironment), ClickError> {
        match self.context.as_ref() {
            ProofContext::Execution(context) => {
                Some((context.function, context.resource_environment))
            }
            ProofContext::FixedState(context) => context.observation_environment,
            ProofContext::Pure(_) => None,
        }
        .ok_or_else(|| {
            self.step_error("`observe` requires a concrete program state with resource definitions")
        })
    }

    fn observation_execution(&self) -> Option<ExecutionProofState> {
        let mut execution = self.execution()?.clone();
        if let Some(outcome) = self.focused_outcome_data() {
            execution.core.state = outcome.core.state.clone();
            execution.presentation.surface_propositions = outcome.surface_propositions.clone();
        }
        Some(execution)
    }

    fn publish_resource_observation(
        &self,
        execution: Option<ExecutionProofState>,
        mut locals: ProofLocals,
        observation: crate::kernel::proof::CheckedResourceObservation,
        facts: PureFactStore,
        added_facts: Vec<Proposition>,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let Some(mut execution) = execution else {
            locals.observed_fixed_state = Some(Arc::new(observation.into_observed_state()));
            return Ok(self.checked_fact_transition(
                locals,
                facts,
                false,
                added_facts.clone(),
                added_facts,
            ));
        };
        let mut obligation = self
            .focused_obligation()
            .expect("resource observation requires an open goal")
            .clone();
        if let Obligation::FunctionOutcome(goal) = &obligation {
            execution
                .core
                .retain_return_resource_observation(
                    goal.path_index,
                    &goal.data.core,
                    &observation,
                    &facts,
                )
                .map_err(|message| self.step_error(message))?;
        }
        execution.core.state = observation.into_observed_state().into();
        let outcome = match &mut obligation {
            Obligation::FunctionOutcome(goal) => Some(&mut goal.data),
            Obligation::Proposition(goal) => goal.outcome.as_mut(),
            Obligation::Frontier(_) => None,
        };
        if let Some(outcome) = outcome {
            let data = Arc::make_mut(outcome);
            data.core.state = execution.core.state.clone();
            data.surface_propositions = execution.presentation.surface_propositions.clone();
        }
        let branch = OpenBranch::new(
            obligation,
            BranchState {
                facts,
                execution: Some(Arc::new(execution)),
            },
        );
        Ok(CheckedFocusedTransition::replacing(
            locals,
            Some(branch),
            added_facts.clone(),
            added_facts,
        ))
    }

    fn apply_named_observation(
        &self,
        instance: &crate::kernel::ResourceInstance,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let (function, resources) = self.composite_observation_environment()?;
        let view = self
            .premise_fixed_state_view()
            .ok_or_else(|| self.step_error("`observe` requires a concrete program state"))?;
        let mut execution = self.observation_execution();
        let (result, observation) = match (self.focused_obligation(), execution.as_mut()) {
            (Some(Obligation::Frontier(_)), Some(execution)) => {
                execution.core.record_named_resource_observation(
                    function,
                    view.parameter_binding.arguments,
                    self.facts(),
                    instance,
                )
            }
            _ => crate::kernel::proof::ExecutionProofCore::project_named_resource(
                function,
                view.fixed_state.state,
                self.facts(),
                instance,
            ),
        }
        .map_err(|message| self.step_error(format!("`observe` refused: {message}")))?;
        let presentations =
            crate::surface::proof::resources::pair_instance_body_clause_presentations(
                resources,
                view.spec_definitions.functions,
                instance,
                self.scope_name_of(instance.identity()).as_deref(),
                &result.body_clauses,
                &ProgramValueBindings::new(),
                None,
            )?;
        let mut locals = self.state().locals().clone();
        for clause in presentations {
            if let Some(execution) = &mut execution {
                execution
                    .presentation
                    .surface_propositions
                    .record_lowering(&clause.source, &clause.checked.proposition)?;
                execution.presentation.resource_body_clauses.push(clause);
            } else {
                locals
                    .surface_facts
                    .record_lowering(&clause.source, &clause.checked.proposition)?;
            }
        }
        let facts = result
            .semantic_facts
            .iter()
            .fold(self.facts().clone(), |facts, fact| {
                facts.with_kernel_checked_fact(fact.clone())
            });
        self.publish_resource_observation(
            execution,
            locals,
            observation,
            facts,
            result.semantic_facts,
        )
    }

    pub(super) fn apply_execution_resource_observation(
        &self,
        resource: &ResourceClause,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if matches!(
            resource,
            ResourceClause::ViewMemory(_) | ResourceClause::OwnMemory(_)
        ) {
            return self.apply_memory_observation(resource);
        }
        let (function, resources) = self.composite_observation_environment()?;
        let view = self
            .premise_fixed_state_view()
            .ok_or_else(|| self.step_error("`observe` requires a concrete program state"))?;
        if let ResourceClause::Named { binding, .. } = resource {
            let instance = view
                .fixed_state
                .state
                .resource_instance_at_path(binding.instance()?, &binding.children)
                .ok_or_else(|| {
                    self.step_error("`observe` requires a held folded resource instance")
                })?;
            return self.apply_named_observation(instance);
        }

        let mut execution = self.observation_execution();
        let at_frontier = matches!(self.focused_obligation(), Some(Obligation::Frontier(_)));
        // The fixed state's `result` is bound in lowering, not written into
        // the clause.
        let resource = self.substitute_fixed_state_locals_in_resource_arguments(resource)?;
        let mut locals = self.state().locals().clone();
        let mut fixed_state_derivations = Default::default();
        let (before, source, events, spellings, derivations) = match &mut execution {
            Some(execution) => {
                if at_frontier {
                    execution.core.materialize_original_entry();
                }
                (
                    &*execution.core.state,
                    if at_frontier {
                        execution.core.reached_state().clone()
                    } else {
                        view.fixed_state.state.clone()
                    },
                    execution.core.checked_call_events(),
                    &mut execution.presentation.surface_propositions,
                    &mut execution.core.function_entry_derivations,
                )
            }
            None => (
                view.fixed_state.state,
                view.fixed_state.state.clone(),
                Default::default(),
                &mut locals.surface_facts,
                &mut fixed_state_derivations,
            ),
        };
        let checked = observe_composite_resource_for_proof(
            function,
            resources,
            &resource,
            view.parameter_binding,
            before.clone(),
            view.fixed_state.result,
            self.facts().clone(),
            &source,
            &events,
            spellings,
            derivations,
            view.spec_definitions,
            view.claim_label,
            view.tactic_index,
        )?;
        let observation = checked.event;
        if at_frontier && let Some(execution) = &mut execution {
            execution
                .core
                .record_checked_resource_observation(
                    function,
                    view.parameter_binding.arguments,
                    observation.clone(),
                )
                .map_err(|message| {
                    self.step_error(format!("kernel rejected checked `observe`: {message}"))
                })?;
        }
        self.publish_resource_observation(
            execution,
            locals,
            observation,
            checked.facts,
            checked.added_facts,
        )
    }

    fn bind_unfold_witness_outputs<'w, V: Clone + Into<crate::kernel::StoredProgramValue> + 'w>(
        &self,
        locals: &mut ProofLocals,
        state: &ExecutionState,
        names: &[(String, String)],
        witnesses: impl IntoIterator<Item = (&'w str, &'w V)>,
    ) -> Result<(), ClickError> {
        if names.is_empty() {
            return Ok(());
        }
        let witnesses = witnesses.into_iter().collect::<BTreeMap<_, _>>();
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("resource witnesses require an execution proof");
        };
        for (slot, name) in names {
            let Some(&value) = witnesses.get(slot.as_str()) else {
                let known = witnesses
                    .keys()
                    .map(|witness| format!("`{witness}`"))
                    .collect::<Vec<_>>();
                return Err(self.step_error(format!(
                    "`{slot}` is not a witness of this resource's body{}",
                    if known.is_empty() {
                        ", which exposes none here".to_string()
                    } else {
                        format!("; its witnesses are {}", known.join(", "))
                    }
                )));
            };
            if name == "result"
                || locals.values.contains_key(name)
                || locals.integer_values.contains_key(name)
                || state.locals().contains_name(name)
                || context
                    .parsed_function
                    .parameters()
                    .iter()
                    .any(|parameter| parameter.name() == name)
            {
                return Err(self.step_error(format!(
                    "unfold witness binding `{name}` is already in scope"
                )));
            }
            locals.set_values(locals.values.with_inserted(
                name.clone(),
                SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone())),
            ));
        }
        Ok(())
    }

    fn bind_composite_unfold_projections(
        &self,
        locals: &mut ProofLocals,
        resource: &ResourceClause,
        names: &[(String, String)],
        witnesses: &[(String, crate::kernel::StoredProgramValue)],
    ) {
        let ResourceClause::Declared {
            resource_type_arguments,
            resource_arguments,
            ..
        } = resource
        else {
            return;
        };
        if !names.is_empty()
            || witnesses.is_empty()
            || !resource_type_arguments.is_empty()
            || !resource_arguments.is_empty()
        {
            return;
        }
        let owner = crate::surface::printing::format_resource_call(resource);
        let mut values = locals.values.clone();
        for (slot, value) in witnesses {
            let name = format!("{owner}.{slot}");
            values = values.with_inserted(
                name,
                SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone())),
            );
        }
        locals.set_values(values);
    }

    /// An application may select an existing instance, but the actual
    /// rewrite always uses that instance's identity.
    pub(super) fn try_unfold_instance_by_arguments(
        &self,
        resource: &ResourceClause,
        source_resource: &ResourceClause,
        witness_names: &[(String, String)],
    ) -> Result<Option<CheckedFocusedTransition>, ClickError> {
        let ResourceClause::Declared {
            name, arguments, ..
        } = resource
        else {
            return Ok(None);
        };
        let Some(context) = self.execution_context() else {
            return Ok(None);
        };
        let Some(view) = self.premise_fixed_state_view() else {
            return Ok(None);
        };
        let requires_instance = context
            .resource_environment
            .get(name)
            .is_some_and(|definition| !definition.is_fieldless());
        let state = view.fixed_state.state;
        let candidates = state
            .resources()
            .owned_instances_of_shape(name, arguments.len());
        let missing_instance = || {
            self.step_error(format!(
                "no owned instance matches `{}`",
                crate::surface::printing::format_resource_call(source_resource),
            ))
        };
        if candidates.is_empty() {
            return if requires_instance {
                Err(missing_instance())
            } else {
                Ok(None)
            };
        }

        let assumptions = self.facts().assumptions();
        let requested = lower_resource_clause_at_current_locals_with_entry_and_assumptions(
            resource,
            view.parameter_binding,
            view.fixed_state.pre_state,
            state,
            view.fixed_state.result,
            assumptions,
        )?;
        let Resource::Composite { arguments, .. } = requested.resource() else {
            return Ok(None);
        };
        let references =
            crate::surface::lowering::lower_resource_reference_arguments(resource, state)?;
        let mut matching = candidates.into_iter().filter(|instance| {
            crate::instrumentation::record_deterministic_work(1);
            instance.resource_arguments() == references
                && instance
                    .arguments()
                    .iter()
                    .zip(arguments.iter())
                    .all(|(held, asked)| {
                        crate::kernel::resource_field_values_proven_equal(held, asked, assumptions)
                    })
        });
        let Some(instance) = matching.next() else {
            return if requires_instance {
                Err(missing_instance())
            } else {
                Ok(None)
            };
        };
        if matching.next().is_some()
            || state
                .resources()
                .directly_supporting_fact(&requested, assumptions)
                .is_some()
            || state
                .resources()
                .directly_supporting_fact(
                    &ResourceFact::View(requested.resource().clone()),
                    assumptions,
                )
                .is_some()
        {
            return Err(self.step_error(format!(
                "`unfold({})` matches more than one held resource; use the intended instance name",
                crate::surface::printing::format_resource_call(source_resource),
            )));
        }

        let name = self
            .scope_name_of(instance.identity())
            .or_else(|| instance.source_name().map(str::to_owned));
        let binding = ResourceInstanceBinding {
            unnamed: name.is_none(),
            name: name
                .unwrap_or_else(|| crate::surface::printing::format_resource_call(source_resource)),
            identity: crate::kernel::ResourceBinder::Instance(instance.identity()),
            children: Vec::new(),
            schema: None,
            fields: None,
            fold_fields: None,
            child_bindings: None,
            from_call: false,
        };
        let named = ResourceClause::Named {
            binding: binding.clone(),
            resource: Box::new(source_resource.clone()),
        };
        self.apply_instance_rewrite(&binding, &named, true, Some(instance), witness_names, false)
            .map(Some)
    }

    pub(super) fn apply_execution_resource_unfold(
        &self,
        resource: &ResourceClause,
        source_resource: &ResourceClause,
        names: &[(String, String)],
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if let ResourceClause::Named { binding, .. } = resource {
            return self.apply_instance_rewrite(binding, resource, true, None, names, false);
        }
        let member = self.member_body(resource, true)?;
        if member && !names.is_empty() {
            return Err(self.step_error("a population member unfold exposes no witnesses"));
        }
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("resource `unfold` requires an execution-frontier proof"));
        };
        self.require_execution_frontier("resource `unfold`")?;
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("execution-frontier proof lost its semantic state"))?;
        if execution.core.frontier.is_at_function_exit() {
            return Err(self
                .step_error("resource `unfold` must run before execution reaches function exit"));
        }
        let before_facts = self.facts().clone();
        // An argument only the function's entry holds, `old(self.slot)`, is
        // its entry value: the unfold lowers its clause at the current state.
        let resource = &self.with_entry_arguments_resolved(resource, context, &execution)?;
        let checked = if member {
            open_composite_resource_for_proof(
                context.resource_environment,
                Some((context.function, execution.core.reached_state())),
                resource,
                source_resource,
                context.parameter_binding(),
                (*execution.core.state).clone(),
                self.facts().clone(),
                &mut execution.presentation.surface_propositions,
                context.spec_definitions,
                context.claim_label.printed(),
                context.tactic_index,
            )
        } else {
            unfold_composite_resource_for_proof(
                context.resource_environment,
                Some((context.function, execution.core.reached_state())),
                resource,
                source_resource,
                context.parameter_binding(),
                (*execution.core.state).clone(),
                self.facts().clone(),
                &mut execution.presentation.surface_propositions,
                context.spec_definitions,
                context.claim_label.printed(),
                context.tactic_index,
                names,
                true,
            )
        }?;
        let mut locals = self.state().locals().clone();
        self.bind_composite_unfold_projections(
            &mut locals,
            source_resource,
            names,
            &checked.witnesses,
        );
        self.bind_unfold_witness_outputs(
            &mut locals,
            &execution.core.state,
            names,
            checked
                .witnesses
                .iter()
                .map(|(slot, value)| (slot.as_str(), value)),
        )?;
        let successor = if let Some(opening) = &checked.opening {
            execution.core.record_resource_opening(
                context.function,
                context.arguments,
                &before_facts,
                opening,
                checked.state.resources(),
                &checked.facts,
            )
        } else {
            execution.core.record_resource_rewrite(
                context.function,
                context.arguments,
                &before_facts,
                &checked.selected,
                &checked.state,
                &checked.facts,
            )
        }
        .map_err(|message| {
            self.step_error(format!(
                "kernel rejected checked resource `unfold`: {message}"
            ))
        })?;
        execution.presentation.resource_unfolded = true;
        execution.core.state = successor.into();
        let branch = self
            .focused_branch()
            .expect("resource unfold requires an open goal")
            .with_state(BranchState {
                facts: checked.facts,
                execution: Some(Arc::new(execution)),
            });
        Ok(CheckedFocusedTransition {
            locals,
            branch: Some(branch),
            added_facts: checked.added_facts.clone(),
            checked_facts: checked.added_facts,
        })
    }

    /// `resource` with each `old(...)` argument replaced by its value at the
    /// function's entry, lowered once with the entry state so a later
    /// lowering at the current state reads the same value.
    fn with_entry_arguments_resolved(
        &self,
        resource: &ResourceClause,
        context: &ExecutionProofContext<'_>,
        execution: &ExecutionProofState,
    ) -> Result<ResourceClause, ClickError> {
        let ResourceClause::Declared { arguments, .. } = resource else {
            return Ok(resource.clone());
        };
        if !arguments
            .iter()
            .any(|argument| matches!(argument, SyntaxTerm::Old(_)))
        {
            return Ok(resource.clone());
        }
        let Some(entry) = context.constants.function_entry_state.as_ref() else {
            return Ok(resource.clone());
        };
        let lowered =
            crate::surface::lowering::lower_resource_clause_at_current_locals_with_entry_and_assumptions(
                resource,
                context.parameter_binding(),
                entry,
                &execution.core.state,
                None,
                self.facts().assumptions(),
            )?;
        let Resource::Composite {
            arguments: values, ..
        } = lowered.resource()
        else {
            return Ok(resource.clone());
        };
        let mut resolved = resource.clone();
        if let ResourceClause::Declared { arguments, .. } = &mut resolved {
            for (index, argument) in arguments.iter_mut().enumerate() {
                if !matches!(argument, SyntaxTerm::Old(_)) {
                    continue;
                }
                let captured = match values.stored_field(index) {
                    Some(StoredResourceField::Program(value)) => ProgramExpression::value(value),
                    Some(StoredResourceField::Input(AlgebraicValue::Program(value))) => {
                        ProgramExpression::value(value)
                    }
                    _ => continue,
                };
                *argument = SyntaxTerm::ProgramExpression(captured);
            }
        }
        Ok(resolved)
    }

    /// Construct the fold successor; the driver owns its obligation proofs.
    pub(super) fn apply_primitive_fold(
        &self,
        step: &ProofStep,
        resource: &ResourceClause,
    ) -> Result<Self, ClickError> {
        let _timing = crate::instrumentation::OperationTiming::new(
            self.claim_label().as_str(),
            "resource fold",
            "resource fold: apply selected fold",
        );
        let at_outcome = self.focused_outcome_data().is_some();
        let transition = if matches!(step, ProofStep::CreateResource(_)) {
            let resolved = self.resolve_proof_resource_arguments(resource)?;
            self.apply_lifecycle(&resolved, resource, true)?
        } else {
            if let ResourceClause::Declared { name, .. } = resource
                && self.execution_context().is_some_and(|context| {
                    context
                        .function
                        .contract_interface()
                        .is_ordinary_abstract_family(name)
                })
            {
                return Err(self.step_error("an abstract token has no body; use `create(...)` at an outcome with a matching `constructs` clause"));
            }
            // Resolve proof bindings before either the execution or
            // outcome path interprets ordinary resource arguments.
            let source_resource = resource;
            let resource = &self.resolve_proof_resource_arguments(resource)?;
            // A body fact over a witness an unfold named is spelled with
            // that name.
            let named_values = self
                .state()
                .locals()
                .values
                .iter()
                .filter_map(|(name, value)| match value {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                        Some((value.clone(), name.clone()))
                    }
                    _ => None,
                })
                .collect();
            let mut transition =
                crate::surface::proof::surface_synthesis::with_proof_local_value_names(
                    named_values,
                    || {
                        if at_outcome {
                            self.apply_outcome_resource_fold(resource)
                        } else {
                            self.apply_execution_resource_fold(resource, source_resource)
                        }
                    },
                )?;
            transition.clear_existential_projection();
            transition
        };
        let state = self.publish_checked_transition(transition)?;
        Ok(Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::step_child(
                &self.node,
                self.focused_branch_id(),
                Arc::new(step.clone()),
            ),
        })
    }

    pub(super) fn apply_execution_resource_fold(
        &self,
        resource: &ResourceClause,
        source_resource: &ResourceClause,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if let ResourceClause::Named { binding, .. } = resource {
            return self.apply_instance_rewrite(binding, resource, false, None, &[], false);
        }
        let member = self.member_body(resource, false)?;
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("resource `fold` requires an execution-frontier proof"));
        };
        self.require_execution_frontier("resource `fold`")?;
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("execution-frontier proof lost its semantic state"))?;
        if execution.core.frontier.is_at_function_exit() {
            return Err(
                self.step_error("resource `fold` must run before execution reaches function exit")
            );
        }
        let before_facts = self.facts().clone();
        let pre_state = context
            .old_reference_state(&execution.core.frontier, &execution.core.state)
            .clone();
        let family_reaches_population = self.family_reaches_population(resource);
        let checked = if member {
            close_open_resource_for_proof(
                context.resource_environment,
                resource,
                context.claim_label.printed(),
                context.tactic_index,
                self.facts().clone(),
                context.parameter_binding(),
                &pre_state,
                (*execution.core.state).clone(),
                context.spec_definitions,
                false,
            )
        } else {
            fold_composite_resource_for_proof(
                context.resource_environment,
                resource,
                source_resource,
                context.claim_label.printed(),
                context.tactic_index,
                self.facts().clone(),
                context.parameter_binding(),
                &pre_state,
                (*execution.core.state).clone(),
                context.spec_definitions,
                family_reaches_population,
            )
        }?;
        let selected = &checked.selected;
        execution
            .core
            .record_resource_rewrite_with_borrow_holds(
                context.function,
                context.arguments,
                &before_facts,
                selected,
                &checked.state,
                &checked.facts,
                None,
                &checked.borrow_holds,
                crate::surface::proof::execution_planning::collecting_step_requirements(),
            )
            .map_err(|error| {
                self.step_error(format!(
                    "kernel rejected checked resource `fold`: {}",
                    error.message
                ))
            })?;
        execution.core.state = checked.state.into();
        let branch = self
            .focused_branch()
            .expect("resource fold requires an open goal")
            .with_state(BranchState {
                facts: checked.facts,
                execution: Some(Arc::new(execution)),
            });
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(branch),
            added_facts: Vec::new(),
            checked_facts: Vec::new(),
        })
    }

    /// Exposes one selected composite on a completed call's focused outcome.
    /// Reuse the ordinary checked definition law, binding the result only in
    /// the explicit resource operand; retain the original surface step.
    pub(super) fn apply_outcome_resource_unfold(
        &self,
        resource: &ResourceClause,
        source_resource: &ResourceClause,
        names: &[(String, String)],
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if let ResourceClause::Named { binding, .. } = resource {
            return self.apply_instance_rewrite(binding, resource, true, None, names, false);
        }
        let member = self.member_body(resource, true)?;
        self.open_outcome_composite(
            resource,
            source_resource,
            names,
            if member {
                ResourceBodyAccess::Open
            } else {
                ResourceBodyAccess::Finalize
            },
        )
        .map(|(transition, _)| transition)
    }

    fn open_outcome_composite(
        &self,
        resource: &ResourceClause,
        source_resource: &ResourceClause,
        names: &[(String, String)],
        access: ResourceBodyAccess,
    ) -> Result<(CheckedFocusedTransition, bool), ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("outcome resource `unfold` requires an execution proof"));
        };
        let Some(Obligation::FunctionOutcome(goal)) = self.focused_obligation() else {
            return Err(
                self.step_error("outcome resource `unfold` requires a focused outcome goal")
            );
        };
        // The outcome's `result` is bound in lowering, not written into the
        // clause.
        let branch_state = &self.focused_branch().expect("focused branch exists").state;
        let mut execution =
            branch_state.execution.as_deref().cloned().ok_or_else(|| {
                self.step_error("outcome resource unfold lost its execution state")
            })?;
        let mut data = (*goal.data).clone();
        let before = data.core.state.clone();
        let checked = unfold_composite_resource_for_proof_with_access(
            context.resource_environment,
            Some((context.function, &before)),
            &resource,
            source_resource,
            context.parameter_binding(),
            (*before).clone(),
            Some(FixedStateResult::Retained(&goal.data.core.result)),
            self.facts().clone(),
            &mut data.surface_propositions,
            context.spec_definitions,
            context.claim_label.printed(),
            context.tactic_index,
            access,
            names,
            access == ResourceBodyAccess::Open,
        )?;
        let mut locals = self.state().locals().clone();
        if access == ResourceBodyAccess::Finalize {
            self.bind_composite_unfold_projections(
                &mut locals,
                source_resource,
                names,
                &checked.witnesses,
            );
        }
        self.bind_unfold_witness_outputs(
            &mut locals,
            &before,
            names,
            checked
                .witnesses
                .iter()
                .map(|(slot, value)| (slot.as_str(), value)),
        )?;
        let proposal = match &checked.opening {
            Some(opening) => ReturnCompositeRewrite::Opening(opening, checked.state.resources()),
            None => ReturnCompositeRewrite::Rewrite(&checked.state),
        };
        let successor = execution
            .core
            .record_return_composite_resource_rewrite(
                context.function,
                goal.path_index,
                self.facts(),
                &checked.selected,
                &goal.data.core,
                proposal,
                &checked.facts,
                &checked.published_facts,
                false,
            )
            .map_err(|message| self.step_error(message))?;
        data.core.state = successor.into();
        let mut updated = goal.clone();
        updated.data = Arc::new(data);
        Ok((
            CheckedFocusedTransition {
                locals,
                branch: Some(OpenBranch::function_outcome(
                    updated,
                    BranchState {
                        facts: checked.facts,
                        execution: Some(Arc::new(execution)),
                    },
                )),
                added_facts: checked.added_facts.clone(),
                checked_facts: checked.added_facts,
            },
            checked.body_was_already_exposed,
        ))
    }

    /// Applies one source-ordered composite fold to the focused branch's typed outcome.
    /// The result/state state and persistent fact root advance together in
    /// the returned Proof successor; no caller-owned outcome is mutated.
    pub(super) fn apply_outcome_resource_fold(
        &self,
        resource: &ResourceClause,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        if let ResourceClause::Named { binding, .. } = resource {
            return self.apply_instance_rewrite(binding, resource, false, None, &[], false);
        }
        let member = self.member_body(resource, false)?;
        self.apply_outcome_resource_fold_with_closure(
            resource,
            if member {
                ResourceBodyClosure::CloseOpen {
                    preserve_exposed_body: false,
                }
            } else {
                ResourceBodyClosure::Initialize
            },
            true,
            false,
        )
    }

    /// Closing an already open scope is checked by the same resource law as
    /// an explicit fold, with the scope's ownership-preservation policy.
    pub(in crate::surface::proof) fn close_outcome_resource_scope(
        &self,
        resource: &OpenTarget,
        restoration: &OpenResourceRestoration,
        contract_resources_established: bool,
        opened_at_return: bool,
    ) -> Result<Self, ClickError> {
        let (resource, preserve_exposed_body) = match (resource, restoration) {
            (_, OpenResourceRestoration::Iterated(step)) => {
                return self.restore_iterated_scope(step);
            }
            (OpenTarget::Composite(resource), OpenResourceRestoration::Named(instance)) => {
                return self.restore_open_instance(resource, instance);
            }
            (
                OpenTarget::Composite(resource),
                OpenResourceRestoration::Declared {
                    preserve_exposed_body,
                },
            ) => (resource, preserve_exposed_body),
            _ => unreachable!("resource scope keeps its selected restoration"),
        };
        let transition = self.apply_outcome_resource_fold_with_closure(
            resource,
            ResourceBodyClosure::CloseOpen {
                preserve_exposed_body: *preserve_exposed_body,
            },
            !contract_resources_established,
            opened_at_return,
        )?;
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state: self.publish_checked_transition(transition)?,
            node: self.node.clone(),
        };
        Ok(successor)
    }

    fn apply_outcome_resource_fold_with_closure(
        &self,
        resource: &ResourceClause,
        closure: ResourceBodyClosure,
        retain_return_exchange: bool,
        restore_return_exchange: bool,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("outcome resource `fold` requires an execution proof"));
        };
        let Some(Obligation::FunctionOutcome(goal)) = self.focused_obligation() else {
            return Err(self.step_error("outcome resource `fold` requires a focused outcome goal"));
        };
        let branch_state = &self.focused_branch().expect("focused branch exists").state;
        let mut execution =
            branch_state.execution.as_deref().cloned().ok_or_else(|| {
                self.step_error("outcome resource `fold` lost its execution state")
            })?;
        let pre_state = execution
            .core
            .frontier
            .execution_start_state(&execution.core.state);
        let outcome = FunctionOutcome::Return {
            value: goal.data.core.result.clone(),
            state: Box::new((*goal.data.core.state).clone()),
        };
        let family_reaches_population = self.family_reaches_population(resource);
        let checked = fold_composite_resource_on_outcome_for_proof(
            context.resource_environment,
            resource,
            context.claim_label.printed(),
            goal.path_index,
            &*goal.data.core.effect_facts,
            self.facts().clone(),
            context.parameter_binding(),
            pre_state,
            outcome,
            context.spec_definitions,
            closure,
            family_reaches_population,
        )?;
        let FunctionOutcome::Return { value, state } = checked.outcome else {
            unreachable!("folding a return outcome preserves its outcome kind")
        };
        // Ordinary macro folds keep their final contract-definition law.
        // Authority wrappers and guarded ownership need an execution exchange.
        // Named outputs also require the exact published frontier after an
        // ordinary refold, including a static wrapper with no guarded body.
        // Contracts with only ordinary outputs retain their definition law.
        let operational_exchange = match checked.selected.resource() {
            Resource::Composite { name, .. } => context
                .function
                .composite_resource_definition(name)
                .is_some_and(|definition| {
                    definition.contains().iter().any(|spec| {
                        matches!(
                            spec.term(),
                            crate::kernel::ResourceTerm::PopulationAuthority { .. }
                                | crate::kernel::ResourceTerm::Iterated(_)
                        )
                    })
                }),
            _ => false,
        };
        // The checked contract transition has its own resource evidence and
        // may bind outputs to their interface identities. A later scope close
        // still checks its body law, but does not exchange that final contract
        // presentation against the earlier C-body publication.
        if retain_return_exchange
            && *state != *goal.data.core.state
            && (restore_return_exchange
                || operational_exchange
                || context
                    .function
                    .resource_ensures()
                    .iter()
                    .any(|spec| spec.is_instance())
                || (self.is_authority_transfer_wrapper(resource) && family_reaches_population))
        {
            let viewed = ResourceFact::View(checked.selected.resource().clone());
            let selected = if state
                .resources()
                .directly_supporting_fact(&checked.selected, self.facts().assumptions())
                .is_none()
                && goal
                    .data
                    .core
                    .state
                    .resources()
                    .directly_supporting_fact(&checked.selected, self.facts().assumptions())
                    .is_none()
            {
                &viewed
            } else {
                &checked.selected
            };
            execution
                .core
                .record_return_composite_resource_rewrite(
                    context.function,
                    goal.path_index,
                    self.facts(),
                    selected,
                    &goal.data.core,
                    ReturnCompositeRewrite::Rewrite(&state),
                    &checked.facts,
                    &[],
                    crate::surface::proof::execution_planning::collecting_step_requirements(),
                )
                .map_err(|message| self.step_error(message))?;
        }
        if crate::surface::proof::execution_planning::collecting_step_requirements() {
            execution.core.prepare_return_definition_fold(
                goal.path_index,
                self.facts(),
                &checked.facts,
            );
        }
        let mut data = (*goal.data).clone();
        data.core.result = value;
        data.core.state = (*state).into();
        let mut updated = goal.clone();
        updated.data = Arc::new(data);
        let state = BranchState {
            facts: checked.facts,
            execution: Some(Arc::new(execution)),
        };
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(OpenBranch::function_outcome(updated, state)),
            added_facts: Vec::new(),
            checked_facts: Vec::new(),
        })
    }

    /// Applies one kernel-checked, zero-source construction to the focused
    /// function outcome. The retained `ProofStep` is the certificate event;
    /// the kernel checks its authorization and exact one-token delta.
    fn apply_outcome_resource_construction(
        &self,
        resource: &ResourceClause,
    ) -> Result<CheckedFocusedTransition, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("abstract token `create` requires an execution proof"));
        };
        let Some(Obligation::FunctionOutcome(goal)) = self.focused_obligation() else {
            return Err(self.step_error("abstract token `create` requires a focused outcome goal"));
        };
        let branch_state = &self.focused_branch().expect("focused branch exists").state;
        let execution = branch_state
            .execution
            .as_deref()
            .ok_or_else(|| self.step_error("abstract token `create` lost its execution state"))?;
        let value = &goal.data.core.result;
        let state = (*goal.data.core.state).clone();
        let fact = lower_resource_clause_at_state_with_result(
            resource,
            context.parameter_binding(),
            &state,
            value,
        )?;
        let assumptions = self.facts().assumptions();
        let state = crate::kernel::construct_program_function_resource(
            &state,
            context.function,
            context.arguments,
            value,
            &fact,
            assumptions,
        )
        .map_err(|message| {
            self.step_error(format!(
                "kernel rejected checked resource `create`: {message}"
            ))
        })?;
        let mut data = (*goal.data).clone();
        data.core.state = state.into();
        let mut updated = goal.clone();
        updated.data = Arc::new(data);
        let state = BranchState {
            facts: self.facts().clone(),
            execution: Some(Arc::new(execution.clone())),
        };
        Ok(CheckedFocusedTransition {
            locals: self.state().locals().clone(),
            branch: Some(OpenBranch::function_outcome(updated, state)),
            added_facts: Vec::new(),
            checked_facts: Vec::new(),
        })
    }
}

/// Whether substituting this binding changes the expression. The parts of a
/// range fold other than its end must not read the parameter that supplies
/// that end, or the shorter fold would not be the same function applied at a
/// smaller endpoint. A substitution failure counts as an occurrence: the
/// check refuses rather than guesses.
fn contract_expression_reads_binding(
    expression: &SyntaxTerm,
    binding: &crate::kernel::BindingName,
) -> bool {
    let substitutions =
        BTreeMap::from([(binding.clone(), SyntaxTerm::IntegerLiteral("0".to_string()))]);
    substitute_contract_expression(expression, &substitutions)
        .map(|substituted| &substituted != expression)
        .unwrap_or(true)
}

/// The parameter a range fold uses directly as its end. The append law
/// restates the shorter fold as the same application at the predecessor.
fn fold_end_parameter_binding(end: &SyntaxTerm) -> Option<crate::kernel::BindingName> {
    match end {
        SyntaxTerm::Binding(binding) | SyntaxTerm::ProgramBinding(binding) => Some(binding.into()),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binding))
            if binding.named().is_some() =>
        {
            Some(binding.clone())
        }
        _ => None,
    }
}

mod search;

/// A pure function's body at `arguments`, each bound to a generated name
/// by a `let` at its parameter's type, around the body with its parameters
/// renamed to those names. An array parameter's argument is written in its
/// place instead, since an array is read at the state its argument names. With `select_arms`, a `match` whose scrutinee
/// is a known constructor, written or bound, takes its arm, and that arm's
/// fields are bound the same way at the variant's field types. Generated
/// names cannot capture a name an argument reads.
fn bound_function_body(
    body: &SyntaxTerm,
    return_type: &ClickType,
    arguments: &[(&FunctionParameter, SyntaxTerm)],
    select_arms: bool,
    functions: &ClickFunctionEnvironment,
) -> Result<SyntaxTerm, String> {
    let mut lets = Vec::with_capacity(arguments.len());
    let mut renames = BTreeMap::new();
    for (parameter, argument) in arguments {
        // An array parameter is the array at the call's state, which a
        // `let` cannot bind: a `let` binds the pointer, read where the name
        // is read. The argument is written in its place, as the call reads
        // it: `old(a)` keeps reading the entry array.
        if crate::surface::parameter_is_click_array_ref(parameter) {
            renames.insert(parameter.binding_name(), argument.clone());
            continue;
        }
        let fresh = SurfaceBinder::fresh();
        renames.insert(parameter.binding_name(), fresh.reference());
        lets.push((
            fresh,
            Some(parameter.click_type().clone()),
            argument.clone(),
        ));
    }
    let mut selected = substitute_contract_expression(
        body,
        crate::surface::lowering::ContractSubstitutions::for_reveal(
            &renames,
            arguments.iter().map(|(parameter, _)| *parameter),
        ),
    )?;
    while select_arms {
        let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = &selected else {
            break;
        };
        crate::instrumentation::record_deterministic_work(1);
        let known = lets
            .iter()
            .find(|(name, _, _)| name.reference() == **scrutinee)
            .map_or(scrutinee.as_ref(), |(_, _, value)| value);
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments: fields,
        } = known
        else {
            break;
        };
        let Some(arm) = arms.iter().find(|arm| {
            arm.type_name == algebraic_type.name
                && arm.variant == *variant
                && arm.bindings.len() == fields.len()
        }) else {
            break;
        };
        let field_types =
            crate::surface::lowering::algebraic_kernel_type(functions, algebraic_type)?
                .variants
                .iter()
                .find(|candidate| candidate.name == *variant)
                .map(|candidate| {
                    candidate
                        .fields
                        .iter()
                        .map(generics::click_type_from_algebraic_value_type)
                        .collect::<Vec<_>>()
                })
                .ok_or_else(|| format!("unknown variant `{variant}`"))?;
        let mut arm_renames = BTreeMap::new();
        let mut arm_lets = Vec::with_capacity(fields.len());
        for ((binding, field), field_type) in arm.bindings.iter().zip(fields).zip(field_types) {
            let fresh = SurfaceBinder::fresh();
            arm_renames.insert(binding.clone(), fresh.reference());
            // A literal `0` for a pointer field is that pointer type's null.
            let value = match field_type.interface_type() {
                Some(ty)
                    if crate::surface::lowering::argument_is_null_pointer_constant(field, ty) =>
                {
                    SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        ProgramValue::typed_pointer(Address::null(), ty.to_kernel_type()),
                    ))
                }
                _ => field.clone(),
            };
            arm_lets.push((fresh, Some(field_type), value));
        }
        let body = substitute_contract_expression(&arm.body, &arm_renames)?;
        lets.extend(arm_lets);
        selected = body;
    }
    // An algebraic body is read at the function's result type, as the
    // function's own definition reads it: a constructor's type arguments
    // come from that type, not from its fields.
    if matches!(return_type, ClickType::Algebraic(_)) {
        let result = SurfaceBinder::fresh();
        selected = SyntaxTerm::Let {
            name: result.clone(),
            click_type: Some(return_type.clone()),
            value: Box::new(selected),
            body: Box::new(result.reference()),
        };
    }
    Ok(lets
        .into_iter()
        .rev()
        .fold(selected, |body, (name, click_type, value)| {
            SyntaxTerm::Let {
                name,
                click_type,
                value: Box::new(value),
                body: Box::new(body),
            }
        }))
}

/// An explicit unfold selects known constructor arms. Substitute only each
/// selected scrutinee and the final body so nested matches keep linear work.
fn select_known_unfold_body(body: &SyntaxTerm) -> Result<SyntaxTerm, String> {
    let mut selected = body;
    let mut bindings = BTreeMap::new();
    while let SyntaxTerm::AlgebraicMatch { scrutinee, arms } = selected {
        crate::instrumentation::record_deterministic_work(1);
        let scrutinee = substitute_contract_expression(scrutinee, &bindings)?;
        let SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } = &scrutinee
        else {
            break;
        };
        let Some(arm) = arms.iter().find(|arm| {
            arm.type_name == algebraic_type.name
                && arm.variant == *variant
                && arm.bindings.len() == arguments.len()
        }) else {
            break;
        };
        bindings.extend(arm.bindings.iter().cloned().zip(arguments.iter().cloned()));
        selected = &arm.body;
    }
    substitute_contract_expression(selected, &bindings)
}
