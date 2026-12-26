//! Execution of the thread operations a front end's runtime binding names.
//! The generic call evaluator handles indirect calls and passes the resolved
//! operation here. Only creation needs the result slot to track its two outcomes.

use super::borrows::empty_checked_borrow_evidence_sequence;
use super::prelude::*;
use super::thread_runtime::{
    MUTEX_STORAGE_ALIGNMENT, MUTEX_STORAGE_BYTES, MutexOperation, ThreadOperation,
};

/// The modeled mutex operations transfer ordinary resources, including an
/// authority-bearing control, and change no population. Thread creation and
/// join follow the worker authority protocol: create applies the worker's
/// checked contract under the authority it transfers, and join returns it.
pub(super) fn execute_paths(
    operation: ThreadOperation,
    function_name: &str,
    state: &ExecutionState,
    result_call: Option<u32>,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    match operation {
        ThreadOperation::Create => create_paths(
            function_name,
            state,
            result_call,
            arguments,
            assumptions,
            environment,
            budget,
        ),
        ThreadOperation::Join => join_paths(state, arguments, assumptions, environment, budget),
        ThreadOperation::Mutex(op) => mutex_paths(
            state,
            op,
            function_name,
            arguments,
            assumptions,
            environment,
            budget,
        ),
    }
}

/// Other workers may change an unlocked payload before the next parent
/// operation. Forget observations both before acquisition and after release;
/// otherwise joining immediately after a parent write could preserve it.
fn freshen_shared_mutex_payload(
    state: &ExecutionState,
    mutex: &Address,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> Result<(ExecutionState, Vec<MemoryRange>), RuntimeError> {
    if !state
        .thread_ledger
        .as_ref()
        .is_some_and(|threads| threads.has_mutex_workers(mutex))
    {
        return Ok((state.clone(), Vec::new()));
    }
    let description = state
        .mutex_ledger
        .as_ref()
        .and_then(|ledger| ledger.protected_type(mutex))
        .ok_or_else(|| RuntimeError::MissingMutexUse {
            mutex: mutex.clone(),
        })?;
    let definition = environment
        .modeled_mutex_definitions
        .get(description.family())
        .ok_or_else(|| {
            RuntimeError::FunctionContract(
                "shared mutex access requires a guarded resource definition".into(),
            )
        })?;
    super::mutexes::MutexLedger::havoc_protected_for_call(
        state,
        mutex,
        definition,
        &environment.modeled_mutex_definition_list,
        assumptions,
        budget,
        super::mutexes::ProtocolSite::Own,
    )
    .map_err(|error| error.into_runtime_error(mutex))
}

fn mutex_paths(
    state: &ExecutionState,
    op: MutexOperation,
    function_name: &str,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    use super::ResourceFamily;
    let initializing = op == MutexOperation::Init;
    let interface = environment
        .thread_runtime
        .as_ref()
        .and_then(|runtime| runtime.interface(function_name));
    let refusal = |message: &str| {
        StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message.to_string()))
    };
    let Some(interface) = interface else {
        return Ok(vec![StatementExecutionPath::new(
            refusal("missing runtime contract"),
            Vec::new().into(),
            Vec::new(),
        )]);
    };
    if state.pending_thread_create.is_some()
        || environment.selected_call_contract.is_some()
        || arguments.len() != interface.parameters().len()
    {
        return Ok(vec![StatementExecutionPath::new(
            refusal(
                "modeled-pthread mutex call has unsupported arguments or pending thread authority",
            ),
            Vec::new().into(),
            Vec::new(),
        )]);
    }
    let selected = match environment
        .selected_call_binders
        .as_deref()
        .map(|map| interface.explicit_call_bindings(function_name, map, false))
        .transpose()
    {
        Ok(bindings) => bindings,
        Err(message) => {
            return Ok(vec![StatementExecutionPath::new(
                refusal(message),
                Vec::new().into(),
                Vec::new(),
            )]);
        }
    };
    let selected_authority = |family| {
        let bindings = selected?;
        let (id, _) = interface
            .named_transfers()
            .find(|spec| spec.family() == family)?
            .authority_binding()?;
        bindings.authority(id)
    };
    let selected_state = || {
        let bindings = selected?;
        let transfer = interface.dependent_transfers().first()?;
        bindings.instance(transfer.identity)
    };
    let mut paths = Vec::new();
    for mut path in super::functions::evaluate_program_arguments_paths(
        state,
        arguments,
        assumptions,
        budget,
        Some(environment),
    )? {
        let mut borrow_evidence = empty_checked_borrow_evidence_sequence();
        let outcome = if let Some(outcome) = path.outcome {
            match outcome {
                FunctionOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                FunctionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                _ => refusal("modeled-pthread mutex argument did not evaluate"),
            }
        } else if !matches!(&path.values[0], ProgramValue::Pointer(pointer) if !pointer.is_null()) {
            refusal("modeled-pthread mutex requires a nonnull mutex pointer")
        } else if initializing
            && !matches!(&path.values[1],
                ProgramValue::Pointer(pointer) if pointer.is_null())
            && !matches!(&path.values[1], ProgramValue::Int32(literal_word) if matches!(crate::kernel::MachineOperandView::Shared(literal_word.operand_root()).written_literal_bits(), Some((crate::kernel::MachineIntegerType::Int32, 0))))
        {
            refusal("modeled-pthread mutex init requires null attributes")
        } else {
            let ProgramValue::Pointer(mutex) = &path.values[0] else {
                unreachable!()
            };
            let current = super::reasoning::path_facts::assumptions_with_path_context(
                assumptions,
                &path.facts,
                &path.obligations,
            );
            let footprint = super::mutexes::storage_write_range(mutex, MUTEX_STORAGE_BYTES);
            let storage_refusal = (initializing && !state.preserves_mutex_protocols)
                .then(|| {
                    super::mutexes::initialization_storage_refusal(
                        state,
                        mutex.address(),
                        MUTEX_STORAGE_BYTES,
                        MUTEX_STORAGE_ALIGNMENT,
                        &current,
                    )
                })
                .flatten();
            let transition = if let Some(error) = storage_refusal {
                Err(error)
            } else if initializing {
                let context = if let Some(identity) = selected_state() {
                    super::mutexes::MutexContext::new(state.clone())
                        .publish_declared(
                            mutex.address(),
                            identity,
                            &environment.modeled_mutex_definitions,
                            &current,
                            MUTEX_STORAGE_BYTES,
                        )
                        .map_err(|message| RuntimeError::FunctionContract(message.to_string()))
                } else {
                    super::mutexes::MutexContext::new(state.clone())
                        .initialize_empty(mutex.address().clone(), MUTEX_STORAGE_BYTES)
                        .map_err(|message| RuntimeError::FunctionContract(message.to_string()))
                };
                let context = context.and_then(|context| {
                    context
                        .consume_initialized_storage(
                            mutex.address(),
                            MUTEX_STORAGE_BYTES,
                            selected_authority(ResourceFamily::Memory),
                            &current,
                        )
                        .map_err(|message| RuntimeError::FunctionContract(message.to_string()))
                });
                context.and_then(|context| {
                    let (next, evidence) = context.into_runtime_transition();
                    let Some(output) = selected_authority(ResourceFamily::MutexLive) else {
                        return Ok((next, evidence));
                    };
                    let live = super::mutexes::live_resource(&next, mutex.address(), false)
                        .expect("successful initialization establishes lifetime authority");
                    next.bind_named_authority(output, &live)
                        .map(|next| (next, evidence))
                        .map_err(|_| {
                            RuntimeError::FunctionContract(
                                "mutex lifetime output could not bind its owned authority".into(),
                            )
                        })
                })
            } else if op == MutexOperation::Destroy {
                if selected_authority(ResourceFamily::MutexLive).is_some_and(|identity| {
                    !matches!(
                        (
                            state.resolve_named_authority(identity),
                            super::mutexes::live_resource(state, mutex.address(), false)
                        ),
                        (Some(actual), Some(expected)) if actual == &expected
                    )
                }) {
                    Err(RuntimeError::MissingMutexLive {
                        mutex: mutex.address().clone(),
                    })
                } else {
                    super::mutexes::MutexContext::new(state.clone())
                        .destroy_selected(
                            mutex.address(),
                            selected_state(),
                            selected_authority(ResourceFamily::Memory),
                            &current,
                        )
                        .map(super::mutexes::MutexContext::into_runtime_transition)
                        .map_err(|error| error.into_runtime_error(mutex.address()))
                }
            } else {
                mutex_exchange(
                    state,
                    mutex.address(),
                    op == MutexOperation::Lock,
                    selected_authority(ResourceFamily::MutexUse),
                    selected_authority(ResourceFamily::MutexGuard),
                    selected_state(),
                    &current,
                    environment,
                    budget,
                )
            };
            let transition = transition.and_then(|(next, evidence)| {
                if op != MutexOperation::Unlock {
                    return Ok((next, evidence));
                }
                let (fresh, _) = freshen_shared_mutex_payload(
                    &next,
                    mutex.address(),
                    &current,
                    environment,
                    budget,
                )?;
                Ok((fresh, evidence))
            });
            match transition {
                Ok((mut next, evidence)) => {
                    borrow_evidence = evidence;
                    // Every runtime transition may change the opaque representation.
                    // Only this checked path bypasses its ordinary-write reservation.
                    if let Some(requirement) = state
                        .borrow_ledger()
                        .and_then(|ledger| ledger.memory_access_requirement(&footprint))
                    {
                        path.obligations.push(
                            ProofObligation::verification_condition(requirement)
                                .with_statement_entry_required(true)
                                .with_context("pthread mutex storage write separation"),
                        );
                    }
                    let storage = current.equality_graph.storage_address(mutex.address());
                    let storage_range = MemoryRange::object(
                        storage,
                        crate::kernel::LayoutSize::Bytes(MUTEX_STORAGE_BYTES),
                    );
                    let identity = budget.allocate_kernel_variable()?;
                    let memory = if op == MutexOperation::Destroy {
                        // Successful destruction consumed the live authority for
                        // this complete mutex object. Record its storage as the
                        // exact bound on the runtime representation write.
                        let storage_bound = MemoryRange::object(
                            mutex.address().clone(),
                            crate::kernel::LayoutSize::Bytes(MUTEX_STORAGE_BYTES),
                        )
                        .with_typed_carrier()
                        .with_bounds_owner(None, true);
                        next.memory().clone().with_bounded_storage_memory_havoc(
                            identity,
                            &[storage_range],
                            &current,
                            std::sync::Arc::new(Resource::Memory(storage_bound)),
                        )
                    } else {
                        next.memory().clone().with_storage_memory_havoc(
                            identity,
                            &[storage_range],
                            &current,
                        )
                    };
                    next.set_memory(memory);
                    StatementOutcome::Normal(Box::new(next))
                }
                Err(error) => StatementOutcome::RuntimeError(error),
            }
        };
        paths.push(StatementExecutionPath {
            loop_invariant_correspondence: Default::default(),
            call_result: matches!(outcome, StatementOutcome::Normal(_))
                .then(|| ProgramValue::int32_literal(0).into()),
            outcome,
            facts: path.facts,
            obligations: path.obligations,
            borrow_evidence,
        });
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

/// Resolve exactly the named permission and guard, if present. The
/// transition moves the payload once, whether the caller holds an
/// initialization or an assumed protocol from a function contract.
fn mutex_exchange(
    state: &ExecutionState,
    mutex: &Address,
    acquiring: bool,
    access: Option<super::AuthorityId>,
    guard: Option<super::AuthorityId>,
    payload: Option<super::InstanceId>,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> Result<
    (
        ExecutionState,
        super::borrows::CheckedBorrowCallEvidenceSequence,
    ),
    RuntimeError,
> {
    let missing = || RuntimeError::MissingMutexUse {
        mutex: mutex.clone(),
    };
    let source = access
        .map(|id| {
            let fact = state.resolve_named_authority(id).ok_or_else(missing)?;
            match fact.resource() {
                Resource::MutexUse(usage) if usage.mutex == *mutex => Ok(fact),
                Resource::MutexLive(_)
                    if !state.preserves_mutex_protocols
                        && super::mutexes::live_resource(state, mutex, false).as_ref()
                            == Some(fact) =>
                {
                    Ok(fact)
                }
                _ => Err(missing()),
            }
        })
        .transpose()?;
    if payload.is_none()
        && source.is_some_and(|fact| match fact.resource() {
            Resource::MutexUse(usage) => usage.protected.is_some(),
            Resource::MutexLive(_) => state
                .mutex_ledger
                .as_ref()
                .is_some_and(|ledger| ledger.protected_type(mutex).is_some()),
            _ => false,
        })
    {
        return Err(RuntimeError::FunctionContract(
            "the selected permission requires a named state transfer".into(),
        ));
    }
    if !acquiring
        && let Some(id) = guard
        && !matches!((state.resolve_named_authority(id),
            super::mutexes::guard_resource(state, mutex, false)),
            (Some(actual), Some(expected)) if actual == &expected)
    {
        return Err(RuntimeError::MissingMutexGuard {
            mutex: mutex.clone(),
        });
    }
    let (next, evidence) = if state.preserves_mutex_protocols
        && (acquiring
            || source.is_some()
            || state.resources.mutex_use_candidate_at(mutex).is_some()
            || state.opaque_mutex_acquisitions.is_some())
    {
        let definition = source
            .or_else(|| state.resources.mutex_use_candidate_at(mutex))
            .and_then(|fact| match fact.resource() {
                Resource::MutexUse(usage) => usage.protected.as_ref(),
                _ => None,
            })
            .and_then(|description| {
                environment
                    .modeled_mutex_definitions
                    .get(description.family())
            });
        super::mutexes::opaque_runtime_transition_with_selected_use(
            state,
            mutex,
            acquiring,
            assumptions,
            definition,
            &environment.modeled_mutex_definition_list,
            payload,
            budget,
            source,
            super::mutexes::ProtocolSite::Own,
        )
        .map_err(|error| error.into_runtime_error(mutex))?
    } else {
        let context = if acquiring {
            let (fresh, _) =
                freshen_shared_mutex_payload(state, mutex, assumptions, environment, budget)?;
            super::mutexes::MutexContext::new(fresh).acquire_selected(
                mutex,
                source,
                payload,
                assumptions,
            )
        } else {
            super::mutexes::MutexContext::new(state.clone()).release_selected(
                mutex,
                source,
                payload,
                assumptions,
            )
        };
        context
            .map_err(|error| error.into_runtime_error(mutex))?
            .into_runtime_transition()
    };
    if acquiring && let Some(output) = guard {
        let fact = super::mutexes::guard_resource(&next, mutex, false)
            .expect("checked acquisition establishes its guard");
        let next = next.bind_named_authority(output, &fact).map_err(|_| {
            RuntimeError::FunctionContract(
                "mutex guard output could not bind its owned authority".into(),
            )
        })?;
        return Ok((next, evidence));
    }
    Ok((next, evidence))
}

fn modeled_pthread_handle_store(
    state: &ExecutionState,
    slot: &ProgramValue,
    value: ExecutionValue,
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Option<(ExecutionState, Vec<ProofObligation>)>> {
    let statement = ProgramStatement::TypedStore {
        access_class: None,
        pointer: ProgramExpression::value(slot.clone()),
        value: ProgramExpression::value(value),
        value_type: ProgramType::UInt64,
        volatile: false,
        pointee_constant: false,
        source: Default::default(),
    };
    let paths = super::eval::execute_execution_statement_paths(
        state,
        &statement,
        assumptions,
        ExecutionContext::apply_verified_rules(environment),
        budget,
    )?;
    let [path] = paths.as_slice() else {
        return Ok(None);
    };
    match &path.outcome {
        StatementOutcome::Normal(next) => Ok(Some((*next.clone(), path.obligations.clone()))),
        _ => Ok(None),
    }
}

fn handle_slot_range(slot: &Address) -> MemoryRange {
    MemoryRange::from_bound_operands(
        slot.clone(),
        0u32.into(),
        1u32.into(),
        8,
        crate::kernel::RangeIndexKind::Int32,
    )
}

/// Re-reads the local that `slot`, where a create writes its handle, may be
/// another name for. This thread makes that write, so owning the local's cell
/// does not keep its value. The caller updates a local that `slot` names.
pub(super) fn refresh_local_holding_handle(
    state: &mut ExecutionState,
    slot: &Address,
    assumptions: &PureFactContext,
) {
    if !slot.base.is_local_block() {
        super::functions::refresh_locals_after_forgetting(
            state,
            &[handle_slot_range(slot)],
            &crate::kernel::ResourceContext::default(),
            assumptions,
        );
    }
}

fn modeled_pthread_indeterminate_handle(
    mut state: ExecutionState,
    slot: &Address,
    assumptions: &PureFactContext,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<ExecutionState> {
    let marker = budget.allocate_kernel_variable()?;
    state.set_memory(state.memory().clone().with_call_memory_havoc(
        marker,
        &[handle_slot_range(slot)],
        assumptions,
        None,
    ));
    refresh_local_holding_handle(&mut state, slot, assumptions);
    if let Some(name) = state.locals.slots.get(slot).cloned() {
        let binding = state.locals.binding(&name).cloned();
        if let Some(
            LocalBinding::Object {
                program_type,
                slot,
                volatile,
                pointee_volatile,
                constant,
                pointee_constant,
                ..
            }
            | LocalBinding::UninitializedObject {
                program_type,
                slot,
                volatile,
                pointee_volatile,
                constant,
                pointee_constant,
            },
        ) = binding
        {
            state.locals.set_uninitialized_with_all_qualifiers(
                name,
                program_type,
                slot,
                volatile,
                pointee_volatile,
                constant,
                pointee_constant,
            );
        }
    }
    Ok(state)
}

fn create_paths(
    function_name: &str,
    state: &ExecutionState,
    result_call: Option<u32>,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let refusal = |message: &str| {
        StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message.to_string()))
    };
    if state.pending_thread_create.is_some()
        || environment.selected_call_contract.is_some()
        || arguments.len() != 4
        || result_call.is_none()
    {
        return Ok(vec![StatementExecutionPath::new(
            refusal(
                "modeled-pthread create requires a direct, assigned four-argument call with no unresolved earlier create",
            ),
            Vec::new().into(),
            Vec::new(),
        )]);
    }
    let mut paths = Vec::new();
    for mut path in super::functions::evaluate_program_arguments_paths(
        state,
        arguments,
        assumptions,
        budget,
        Some(environment),
    )? {
        let mut call_result = None;
        let outcome = if let Some(outcome) = path.outcome {
            match outcome {
                FunctionOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                FunctionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                _ => refusal("modeled-pthread create argument did not evaluate"),
            }
        } else if !matches!(&path.values[0], ProgramValue::Pointer(slot) if slot.program_type() == ProgramType::UInt64.ptr())
            || !matches!(&path.values[1], ProgramValue::Pointer(attr) if attr.is_null())
            || !matches!(&path.values[3], ProgramValue::Pointer(_))
        {
            refusal(
                "modeled-pthread create requires a writable pthread_t slot, null attributes, and a pointer argument",
            )
        } else if let ProgramValue::Pointer(callback) = &path.values[2] {
            if let AddressBase::Function(worker_name) = &callback.base {
                let Some(worker) = environment.get_verified_function_rule(worker_name) else {
                    paths.push(StatementExecutionPath::new(
                        refusal(
                            "modeled-pthread create requires the direct worker's verified contract",
                        ),
                        path.facts,
                        path.obligations,
                    ));
                    continue;
                };
                let callback_type =
                    ProgramType::Function(ProgramType::qualified_function_pointer_signature(
                        ProgramType::Void.ptr(),
                        false,
                        &[(ProgramType::Void.ptr(), false)],
                    ))
                    .ptr();
                if callback.program_type() != callback_type
                    || worker.function.function_pointer_type() != callback_type
                {
                    paths.push(StatementExecutionPath::new(
                        refusal("modeled-pthread create requires a void *(*)(void *) worker"),
                        path.facts,
                        path.obligations,
                    ));
                    continue;
                }
                let termination = environment.get_verified_function_termination_rule(worker_name);
                let current = super::reasoning::path_facts::assumptions_with_path_context(
                    assumptions,
                    &path.facts,
                    &path.obligations,
                );
                match super::threads::ThreadContext::new(state.clone()) {
                    Ok(context) => match context.prepare_create(
                        worker,
                        termination,
                        path.values[3].clone(),
                        &current,
                        environment,
                        budget,
                    )? {
                        Ok(mut prepared) => {
                            let invocation = std::sync::Arc::new(arguments.to_vec());
                            let worker_arguments = std::sync::Arc::new(vec![arguments[3].clone()]);
                            for mut obligation in prepared.take_obligations() {
                                if let Some(source) = &mut obligation.call_requirement_site {
                                    let source = std::sync::Arc::make_mut(source);
                                    let site = std::sync::Arc::make_mut(&mut source.site);
                                    site.source_callee = Some(function_name.into());
                                    site.source_invocation_arguments = Some(invocation.clone());
                                    site.source_arguments = worker_arguments.clone();
                                }
                                path.obligations.push(obligation);
                            }
                            let failure = prepared.failure();
                            let (success, handle) = prepared.success();
                            let handle = handle.machine_root();
                            let checked_failure_value = ProgramValue::uint64_literal(0);
                            let slot = &path.values[0];
                            let checked_success = modeled_pthread_handle_store(
                                success.parent(),
                                slot,
                                handle.clone().into(),
                                &current,
                                environment,
                                budget,
                            )?;
                            let checked_failure = modeled_pthread_handle_store(
                                failure.parent(),
                                slot,
                                checked_failure_value.into(),
                                &current,
                                environment,
                                budget,
                            )?;
                            if let (
                                Some((mut success, success_obligations)),
                                Some((_, failure_obligations)),
                            ) = (checked_success, checked_failure)
                            {
                                path.obligations.extend(success_obligations);
                                path.obligations.extend(failure_obligations);
                                let ProgramValue::Pointer(slot_pointer) = slot else {
                                    unreachable!()
                                };
                                let output_slot = slot_pointer.address();
                                let mut failure = modeled_pthread_indeterminate_handle(
                                    failure.parent().clone(),
                                    output_slot,
                                    &current,
                                    budget,
                                )?;
                                let status = crate::kernel::StoredMachineTerm::variable(
                                    crate::kernel::MachineIntegerType::Int32,
                                    budget.allocate_kernel_variable()?,
                                );
                                let result = int32(status.clone());
                                call_result = Some(result.clone());
                                let Some(call) = result_call else {
                                    unreachable!("checked used status")
                                };
                                success.set_step_result(call, result.clone());
                                failure.set_step_result(call, result);
                                {
                                    let mut neutral = failure.clone();
                                    neutral.resources = success.resources.clone();
                                    neutral.borrow_ledger = success.borrow_ledger.clone();
                                    neutral.mutex_ledger = success.mutex_ledger.clone();
                                    neutral.carry_mint_log(success.mint_log());
                                    neutral.mutex_input_reservations =
                                        success.mutex_input_reservations.clone();
                                    neutral.opaque_mutex_acquisitions =
                                        success.opaque_mutex_acquisitions.clone();
                                    neutral.named_authorities = success.named_authorities.clone();
                                    neutral = modeled_pthread_indeterminate_handle(
                                        neutral,
                                        output_slot,
                                        &current,
                                        budget,
                                    )?;
                                    neutral.pending_thread_create =
                                        Some(super::threads::PendingThreadCreate::new(
                                            status,
                                            output_slot.clone(),
                                            handle,
                                            &success,
                                            &failure,
                                            Some(call),
                                        ));
                                    StatementOutcome::Normal(Box::new(neutral))
                                }
                            } else {
                                refusal(
                                    "modeled-pthread handle output is not writable or overlaps the worker task",
                                )
                            }
                        }
                        Err(error) => StatementOutcome::RuntimeError(error),
                    },
                    Err(error) => StatementOutcome::RuntimeError(error),
                }
            } else {
                refusal("modeled-pthread create requires a direct worker address")
            }
        } else {
            refusal("modeled-pthread create requires a direct worker address")
        };
        paths.push(
            StatementExecutionPath::new(outcome, path.facts, path.obligations)
                .with_call_result(call_result),
        );
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

fn join_paths(
    state: &ExecutionState,
    arguments: &[ProgramExpression],
    assumptions: &PureFactContext,
    environment: &ExecutionEnvironment,
    budget: &mut ExecutionBudget,
) -> ExecutionResult<Vec<StatementExecutionPath>> {
    let refusal = |message: &str| {
        StatementOutcome::RuntimeError(RuntimeError::FunctionContract(message.to_string()))
    };
    if environment.selected_call_contract.is_some() || arguments.len() != 2 {
        return Ok(vec![StatementExecutionPath::new(
            refusal("modeled-pthread join requires its direct two-argument C call"),
            Vec::new().into(),
            Vec::new(),
        )]);
    }
    let mut paths = Vec::new();
    for mut path in super::functions::evaluate_retained_program_arguments_paths(
        state,
        arguments,
        assumptions,
        budget,
        Some(environment),
    )? {
        let current = super::reasoning::path_facts::assumptions_with_path_context(
            assumptions,
            &path.facts,
            &path.obligations,
        );
        let outcome = if let Some(outcome) = path.outcome {
            match outcome {
                FunctionOutcome::UndefinedBehavior(error) => {
                    StatementOutcome::UndefinedBehavior(error)
                }
                FunctionOutcome::RuntimeError(error) => StatementOutcome::RuntimeError(error),
                _ => refusal("modeled-pthread join argument did not evaluate"),
            }
        } else if !path.values[1]
            .pointer()
            .is_some_and(|pointer| pointer.is_null())
        {
            refusal("modeled-pthread join requires a null result slot")
        } else if let Some(handle) =
            super::threads::ThreadHandle::resolve_value(&path.values[0], &current)
        {
            let joined = super::threads::ThreadContext::new(state.clone()).and_then(|context| {
                context
                    .join(
                        handle,
                        super::threads::JoinRuntimeAssumption::ValidJoinSucceeds,
                        &current,
                    )
                    .map_err(|message| RuntimeError::FunctionContract(message.to_string()))
            });
            match joined {
                Ok((joined, facts)) => {
                    path.facts.extend(facts);
                    let next = joined.parent().clone();
                    StatementOutcome::Normal(Box::new(next))
                }
                Err(error) => StatementOutcome::RuntimeError(error),
            }
        } else {
            refusal("modeled-pthread join handle does not name a live child")
        };
        paths.push(
            StatementExecutionPath::new(outcome, path.facts, path.obligations)
                .with_call_result(Some(ProgramValue::int32_literal(0))),
        );
    }
    budget.check_path_width(paths.len())?;
    Ok(paths)
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/kernel/pthread.rs");
}
