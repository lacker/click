//! Execution branch preparation, sibling arms, and join merging.

use super::*;
#[cfg(test)]
use crate::kernel::{CompareRelation, MachineIntegerType};

fn join_arm_borrow_evidence(
    parent: &ExecutionProofState,
    arms: [&ExecutionProofState; 2],
    label: &str,
) -> Result<crate::kernel::CheckedBorrowCallEvidenceSequence, ClickError> {
    let parent_evidence = parent.core.borrow_evidence();
    let then_suffix = arms[0]
        .core
        .borrow_evidence()
        .suffix_since(parent_evidence)
        .ok_or_else(|| {
            ClickError::new(format!(
                "{label} then arm borrow evidence does not descend from the branch root"
            ))
        })?;
    let else_suffix = arms[1]
        .core
        .borrow_evidence()
        .suffix_since(parent_evidence)
        .ok_or_else(|| {
            ClickError::new(format!(
                "{label} else arm borrow evidence does not descend from the branch root"
            ))
        })?;
    let joined = crate::kernel::concat_checked_borrow_evidence(parent_evidence, &then_suffix);
    Ok(crate::kernel::concat_checked_borrow_evidence(
        &joined,
        &else_suffix,
    ))
}
use crate::kernel::proof::PropositionIdentityKey;
use std::collections::BTreeSet;

/// A frontier condition's checked split and its feasible transitions.
pub(super) type ConditionSplit = (CheckedBranchSplit, Vec<CertifiedProofConditionTransition>);

/// How a planner `if` at the frontier splits.
enum FrontierCases {
    /// Path cases a C `branch` cannot represent: a proof-level case split.
    PathCases,
    /// A C branch, with the condition's checked split when it was computed.
    Branch(Option<ConditionSplit>),
}

impl<'a> Proof<'a> {
    /// Opens the C `if` at an execution frontier into its kernel-feasible
    /// checked arms.
    ///
    /// This is a structural operation rather than a surface `Step`: branch
    /// entry owns condition certification, path-fact admission, and movement
    /// to each selected arm. The enclosing `Branch` certificate is recorded
    /// only when those descendants join.
    /// Performs the audited C-branch entry work shared by the container
    /// and the in-`Proof` sibling split: guards, source resolution, the
    /// kernel condition transitions, and each feasible arm's checked facts,
    /// state, path-fact delta, and condition theorem. There is exactly
    /// one implementation of this branch-entry law.
    /// Whether the execution frontier is a C `if` whose condition, spelled
    /// at the statement entry, is `surface_condition`. A proof `if` whose
    /// arms begin with statement steps has the same shape whether it enters
    /// a C branch or splits the proof logically; only the frontier decides.
    /// The C condition anchored at a different statement entry is a checked
    /// branch spelling that names the wrong statement; that is an error, not
    /// a logical split.
    pub(in crate::surface::proof) fn frontier_is_execution_branch(
        &self,
        surface_condition: &SyntaxProposition,
    ) -> Result<bool, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Ok(false);
        };
        let Some(execution) = self.execution() else {
            return Ok(false);
        };
        if self.state().open_branches().is_discharged()
            || !matches!(self.focused_obligation(), Some(Obligation::Frontier(_)))
        {
            return Ok(false);
        }
        let statement_index = execution.core.frontier.next_statement_index;
        if !context
            .constants
            .source_layout
            .statement(statement_index)
            .is_some_and(|region| matches!(region.kind, SourceStatementKind::If { .. }))
        {
            return Ok(false);
        }
        let Ok((_, current_state, ProgramStatement::If { condition, .. }, _)) =
            next_top_level_statement_from_frontier_position(
                execution.view(),
                &execution.core.state,
                context.function,
                context.arguments,
                context.claim_label,
                context.tactic_index,
                "branch",
            )
        else {
            return Ok(false);
        };
        let entry_point = ProgramPointRef {
            region: CodeRegionRef::Region(statement_index),
            kind: ProgramPointKind::Entry,
        };
        let source_condition = surface_program_condition(
            &condition,
            &current_state,
            Some(&execution.presentation.recorded_states),
        )?;
        let checked = surface_at_program_point(&source_condition, &entry_point)?;
        if super::same_branch_condition(&checked, surface_condition) {
            return Ok(true);
        }
        // A current source condition follows the ordinary proof-if path.
        // Call results contain a region reference without being a condition
        // anchored at a different statement entry.
        if super::same_branch_condition(&source_condition, surface_condition) {
            return Ok(false);
        }
        if proposition_contains_at_expression(surface_condition) {
            let legacy = if context.constants.source_layout.has_call_captures() {
                let legacy = surface_program_condition(&condition, &current_state, None)?;
                let legacy = surface_at_program_point(&legacy, &entry_point)?;
                if super::same_branch_condition(&legacy, surface_condition) {
                    return Ok(true);
                }
                Some(legacy)
            } else {
                None
            };
            if surface_at_program_point(surface_condition, &entry_point).is_ok_and(|reanchored| {
                super::same_branch_condition(&reanchored, &checked)
                    || legacy
                        .as_ref()
                        .is_some_and(|legacy| super::same_branch_condition(&reanchored, legacy))
            }) {
                return Err(self.step_error(
                    "expanded execution branch condition does not match the checked C branch",
                ));
            }
        }
        Ok(false)
    }

    /// `split` is the frontier condition's checked split when the caller
    /// already computed it for this frontier; otherwise it is computed here.
    pub(super) fn prepare_execution_branch(
        &self,
        split: Option<ConditionSplit>,
    ) -> Result<PreparedExecutionBranch, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("`branch` requires an execution-frontier proof"));
        };
        if self.state().open_branches().is_discharged()
            || !matches!(self.focused_obligation(), Some(Obligation::Frontier(_)))
        {
            return Err(self.step_error("`branch` requires an open execution frontier"));
        }
        let execution = self
            .execution()
            .ok_or_else(|| self.step_error("execution-frontier proof lost its semantic state"))?;
        let statement_index = execution.core.frontier.next_statement_index;
        let source_region = context
            .constants
            .source_layout
            .statement(statement_index)
            .ok_or_else(|| {
                self.step_error(format!(
                    "`branch` could not resolve region({statement_index})"
                ))
            })?;
        let SourceStatementKind::If {
            then_statement_index,
            else_statement_index,
        } = source_region.kind
        else {
            return Err(self.step_error(format!(
                "`branch` requires a C `if` at the execution frontier, but region({statement_index}) is not an `if`"
            )));
        };
        let (execution_start_state, current_state, statement, remaining) =
            next_top_level_statement_from_frontier_position(
                execution.view(),
                &execution.core.state,
                context.function,
                context.arguments,
                context.claim_label,
                context.tactic_index,
                "branch",
            )?;
        let ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } = statement
        else {
            return Err(self.step_error("`branch` source region did not contain a C `if`"));
        };
        let branch_statement = ProgramStatement::If {
            condition: condition.clone(),
            then_branch: then_branch.clone(),
            else_branch: else_branch.clone(),
        };
        let surface_condition = surface_at_program_point(
            &surface_program_condition(
                &condition,
                &current_state,
                Some(&execution.presentation.recorded_states),
            )?,
            &ProgramPointRef {
                region: CodeRegionRef::Region(statement_index),
                kind: ProgramPointKind::Entry,
            },
        )?;
        let (checked_condition_split, transitions) = match split {
            Some(split) => split,
            None => certified_proof_condition_split(
                &current_state,
                self.facts(),
                &branch_statement,
                remaining.as_ref(),
                &format!(
                    "`{}` tactic {}: `branch`",
                    context.claim_label, context.tactic_index
                ),
                Some(context.parsed_function),
            )?,
        };
        // A `branch` has one arm per truth value. A condition that reaches one
        // value along several checked paths -- a short-circuit, or a load
        // that may read a cell an earlier store wrote -- has more cases than
        // arms, and one arm cannot stand for two paths with different facts.
        // Refuse here, naming the cases, rather than join an arm that covers
        // only one of them.
        let repeated_value = [true, false].into_iter().find(|value| {
            transitions
                .iter()
                .filter(|transition| transition.is_true == *value)
                .count()
                > 1
        });
        let source_condition = surface_program_condition(
            &condition,
            &current_state,
            Some(&execution.presentation.recorded_states),
        )?;
        let mut operand_condition = &source_condition;
        while let SyntaxProposition::Not(inner) = operand_condition {
            operand_condition = inner;
        }
        let short_circuit = matches!(
            operand_condition,
            SyntaxProposition::And(..) | SyntaxProposition::Or(..)
        );
        let selector = (repeated_value.is_some() || short_circuit)
            .then(|| {
                let path_facts = transitions
                    .iter()
                    .map(|transition| transition.path_facts.as_slice())
                    .collect::<Vec<_>>();
                super::super::cursor_execution::condition_path_case_split_condition(
                    &path_facts,
                    &|fact| self.facts().contains(fact),
                    &current_state,
                    context,
                )
                .and_then(|(kernel_condition, surface)| {
                    let expected = Proposition::condition_is(kernel_condition, true);
                    self.lower_surface_proposition(&surface, "execution path selector")
                        .ok()
                        .filter(|actual| actual == &expected)
                        .map(|_| (expected, surface))
                })
            })
            .flatten();
        // A short-circuit selector must remain explicit even when only one
        // path reaches each truth value. Assuming the negated whole condition
        // does not supply the individual false operand to a simple `step`.
        let operand_selector = short_circuit
            && transitions.len() > 1
            && selector.as_ref().is_none_or(|(expected, _)| {
                self.lower_surface_proposition(&surface_condition, "C branch condition")
                    .is_ok_and(|actual| actual != *expected)
            });
        if repeated_value.is_some() || operand_selector {
            let path_facts = transitions
                .iter()
                .map(|transition| transition.path_facts.as_slice())
                .collect::<Vec<_>>();
            let parameters = context.parsed_function.parameters();
            let cases = transitions
                .iter()
                .enumerate()
                .map(|(index, transition)| {
                    let selecting = transition
                        .path_facts
                        .iter()
                        .filter(|fact| !path_facts.iter().all(|other| other.contains(fact)))
                        .cloned()
                        .collect::<Vec<_>>();
                    format!(
                        "\n  path {}: {} {}",
                        index + 1,
                        if transition.is_true {
                            "true when"
                        } else {
                            "false when"
                        },
                        crate::surface::diagnostics::describe_pure_facts_for_diagnostic(
                            &selecting,
                            ParameterBinding::new(parameters, context.arguments),
                        )
                    )
                })
                .collect::<String>();
            let split_condition = selector.map(|(_, surface)| surface);
            let reason = match repeated_value {
                Some(value) => format!(
                    "its condition `{}` is {value} along {} checked paths, and `branch` has one arm per truth value",
                    crate::surface::diagnostics::describe_program_expression(&condition),
                    transitions
                        .iter()
                        .filter(|transition| transition.is_true == value)
                        .count(),
                ),
                None => "its short-circuit paths need an explicit operand selector".to_string(),
            };
            let error = self.step_error(format!(
                "`branch` cannot split the C `if` at region({statement_index}): {reason}{cases}\nSplit the proof on the facts that tell these paths apart with a proof `if` first; the implicit tail makes this split itself where the script ends.",
            ));
            return Err(match split_condition {
                Some(condition) => error.with_path_case_condition(condition),
                None => error.with_path_case_split(),
            });
        }
        let mut arms: [Option<PreparedExecutionArm>; 2] = [None, None];
        for transition in transitions {
            let take_then = transition.is_true;
            let selected_branch = if take_then {
                then_branch.as_ref()
            } else {
                else_branch.as_ref()
            };
            let mut arm_execution = execution.clone();
            // The arm's condition theorem is recorded while the arm still
            // stands at the parent's `if`, where the proof object checks
            // it; the arm frontier then moves into the selected branch.
            arm_execution
                .core
                .record_condition_transition(
                    context.function,
                    context.arguments,
                    transition.theorem.clone(),
                    transition.pure_facts.assumptions().clone(),
                    &transition.path_facts,
                    &[],
                )
                .map_err(|refusal| {
                    self.step_error(format!(
                        "`branch` recorded condition evidence the proof object rejected: {}",
                        crate::surface::proof::cursor_execution::describe_evidence_refusal(
                            &refusal,
                            context.parameter_binding(),
                        )
                    ))
                })?;
            record_statement_program_state(
                &mut arm_execution.presentation.recorded_states,
                context.function_block,
                statement_index,
                ProgramPointKind::Entry,
                current_state.clone(),
            );
            // Condition certification already resolved pending allocation
            // outcomes and retained that exact successor. Recomputing it
            // here creates an equal resource context with different mutation
            // ancestry, so a later checked resource exchange rejects it.
            let resolved_state = arm_execution.core.reached_state().clone();
            arm_execution.core.frontier.next_statement_index = if take_then {
                then_statement_index
            } else {
                else_statement_index
            };
            arm_execution.core.frontier.execution_start_state = Some(execution_start_state.clone());
            arm_execution.core.state = resolved_state.into();
            // The arm frontier owns exactly the arm's own statement tree:
            // exhausting it reaches the typed region boundary, and the join
            // restores the parent frontier. Enclosing continuations belong
            // to the parent, never to a bounded arm.
            arm_execution.core.frontier.continuations = PersistentSequence::default();
            arm_execution.core.frontier.region = ExecutionRegionKind::BranchArm;
            if matches!(selected_branch, ProgramStatement::Skip) {
                record_statement_program_state(
                    &mut arm_execution.presentation.recorded_states,
                    context.function_block,
                    statement_index,
                    ProgramPointKind::Exit,
                    (*arm_execution.core.state).clone(),
                );
                arm_execution.core.frontier.position = FrontierPosition::RegionBoundary;
            } else {
                arm_execution.core.frontier.position = FrontierPosition::StatementEntry {
                    remaining: Arc::new(selected_branch.clone()),
                };
            }
            record_current_statement_entry(
                &arm_execution.core.frontier,
                &mut arm_execution.presentation.recorded_states,
                &arm_execution.core.state,
                context.function_block,
                context.function,
                context.arguments,
                context.claim_label,
                context.tactic_index,
                "branch",
            )?;
            let surface_path_fact = if take_then {
                surface_condition.clone()
            } else {
                negate_click_proposition(&surface_condition)
            };
            let pre_state = context
                .old_reference_state(&arm_execution.core.frontier, &arm_execution.core.state);
            let kernel_path_fact = lower_fixed_state_proposition_with_assumptions(
                &surface_path_fact,
                transition.pure_facts.assumptions(),
                context.parameter_binding(),
                FixedStateFrame::new(
                    pre_state,
                    &arm_execution.core.state,
                    None,
                    &arm_execution.presentation.recorded_states,
                ),
                context.spec_definitions,
            )
            .map_err(|message| {
                self.step_error(format!(
                    "could not retain the checked C branch condition form: {message}"
                ))
            })?;
            arm_execution
                .presentation
                .surface_propositions
                .record_lowering(&surface_path_fact, &kernel_path_fact)?;
            arm_execution
                .presentation
                .branch_surface_facts
                .insert(kernel_path_fact.clone());
            // `surface_path_fact` already reads the `if` statement's entry
            // state, so it survives the body's later stores and a bundle
            // closer on this arm may name it.
            arm_execution
                .presentation
                .path_branch_premises
                .push(surface_path_fact.clone());
            arm_execution
                .presentation
                .branch_decisions
                .push(ExecutionBranchDecision {
                    fingerprint: std::sync::OnceLock::new(),
                    condition: surface_condition.clone(),
                    value: take_then,
                });
            arm_execution.core.has_structured_branch_history = true;
            arm_execution.presentation.branch_path.push(format!(
                "{} arm of C `if` at region({statement_index})",
                if take_then { "then" } else { "else" }
            ));
            arms[usize::from(!take_then)] = Some(PreparedExecutionArm {
                facts: transition.pure_facts,
                execution: arm_execution,
                path_facts: transition.path_facts,
                condition_theorem: transition.theorem,
            });
        }
        if arms.iter().all(Option::is_none) {
            return Err(self.step_error("`branch` found no feasible C `if` arm"));
        }
        Ok(PreparedExecutionBranch {
            statement_index,
            continuation_index: source_region.continuation_node,
            continuation_remaining: remaining.map(Arc::new),
            execution_start_state,
            checked_condition_split,
            arms,
        })
    }

    /// Splits the focused branch execution frontier at a C `if` into sibling
    /// frontier goals inside this same proof state: the in-`Proof` form of
    /// the execution branch. Each kernel-feasible arm becomes one sibling
    /// goal owning its checked arm facts and state; the returned record
    /// carries the split identity, per-arm condition theorems, split-time
    /// fact bases for `introduced_since`, and the shared continuation data
    /// its joins verify — bookkeeping, never semantic authority.
    /// The delta checks both execution join variants share: the arm kept
    /// its recorded condition polarity, and every check store the join
    /// migrates changed by exactly the arm's claimed introduction delta,
    /// while the unmigrated stores did not change at all.
    pub(super) fn validate_execution_join_arm_deltas(
        &self,
        variant: &str,
        name: &str,
        expected: bool,
        arm: &CheckedExecutionJoinArm<'_>,
        parent_execution: &ExecutionProofState,
    ) -> Result<(), ClickError> {
        if let Some(condition_theorem) = arm.condition_theorem
            && !matches!(
                condition_theorem.execution_conclusion(),
                Proposition::ProgramConditionEvaluates {
                    outcome: ConditionOutcome::Value(actual),
                    ..
                } if *actual == expected
            )
        {
            return Err(self.step_error(format!("{name} arm retained the wrong condition theorem")));
        }
        if arm.execution.core.function_entry_derivations.len()
            != parent_execution.core.function_entry_derivations.len()
                + arm.introduced_derivations.len()
            || arm.execution.presentation.frontier_loop_clauses.len()
                != parent_execution.presentation.frontier_loop_clauses.len()
                    + arm.introduced_loop_clauses.len()
            || arm.execution.core.frontier_loop_rules.len()
                != parent_execution.core.frontier_loop_rules.len() + arm.introduced_loop_rules.len()
        {
            return Err(self.step_error(format!(
                "{name} execution arm changed check metadata that the checked {variant} has not migrated"
            )));
        }
        Ok(())
    }

    /// The retention law for a decided `branch ensuring`: the explicit
    /// interface is validated on the sole kernel-feasible arm with no
    /// abstraction or resource merge — the surviving checked state remains
    /// the successor, so ownership assertions are safe here even though
    /// two-arm ownership normalization has not migrated. Produces the arm's
    /// post-interface context and the structured `Branch { ensuring, .. }`
    /// with an empty impossible arm.
    pub(super) fn merge_decided_interface_execution_path(
        &self,
        parent_execution: &ExecutionProofState,
        continuation_index: usize,
        take_then: bool,
        assertions: Vec<ProofAssertion>,
        arm: &CheckedExecutionJoinArm<'_>,
    ) -> Result<CheckedExecutionJoinParts, ClickError> {
        if !arm.execution.core.frontier.is_at_region_boundary()
            && !arm.execution.core.frontier.is_at_function_exit()
        {
            return Err(self.step_error(format!(
                "the sole feasible {} `branch ensuring` arm has not reached its region boundary or function exit",
                if take_then { "then" } else { "else" }
            )));
        }
        self.validate_execution_join_arm_deltas(
            "path operation",
            "the decided interface",
            take_then,
            arm,
            parent_execution,
        )?;

        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        let target = ProgramPointRef {
            region: CodeRegionRef::Region(continuation_index),
            kind: ProgramPointKind::Entry,
        };
        let mut execution = arm.execution.clone();
        let mut facts = arm.facts.clone();
        let facts_before_interface = facts.clone();
        let join_next_kernel_variable = execution.core.kernel_variable_mark();
        apply_branch_interface_with_proof_facts(
            "branch ensuring",
            &target,
            &assertions,
            &assertions,
            &mut execution,
            context,
            &mut facts,
            None,
            join_next_kernel_variable,
        )
        .map_err(|error| {
            let error = add_proof_branch_path(error, &execution.presentation.branch_path);
            match self.focus_branch(arm.branch_id) {
                Ok(focused) => focused.attach_step_diagnostic(error),
                Err(_) => error,
            }
        })?;
        execution.presentation.branch_path = parent_execution.presentation.branch_path.clone();
        execution.presentation.case_assumptions =
            parent_execution.presentation.case_assumptions.clone();

        let mut added_facts = arm.introduced_facts.clone();
        for assertion in &assertions {
            let ProofAssertion::Fact(surface) = assertion else {
                continue;
            };
            if let Some(fact) = execution
                .presentation
                .surface_propositions
                .unique_kernel(surface)
                && !facts_before_interface.contains_top_level(fact)
                && !added_facts.contains(fact)
            {
                added_facts.push(fact.clone());
            }
        }
        let selected = arm.certificate.clone();
        let empty = ProofCertificate::pruned_execution_arm();
        let (then_proof, else_proof) = if take_then {
            (selected, empty)
        } else {
            (empty, selected)
        };

        Ok(CheckedExecutionJoinParts {
            trace_arm_paths: None,
            execution,
            facts,
            common_added_facts: added_facts,
            step: ProofStep::Branch {
                ensuring: Some(assertions),
                then_proof: Box::new(then_proof),
                else_proof: Box::new(else_proof),
            },
        })
    }

    /// The retention law for a decided execution branch: the kernel
    /// certified exactly one feasible arm, so the surviving descendant's
    /// context becomes the successor while a logical `If` records the
    /// checked source condition and an empty contradictory arm. Verifies
    /// arrival at the shared continuation or function exit, condition
    /// polarity, and the migrated check deltas, and produces the `If`
    /// step. Callers assemble the successor around the arm's own context.
    pub(super) fn merge_decided_execution_path(
        &self,
        parent_execution: &ExecutionProofState,
        statement_index: usize,
        take_then: bool,
        arm: &CheckedExecutionJoinArm<'_>,
    ) -> Result<ProofStep, ClickError> {
        if !arm.execution.core.frontier.is_at_region_boundary()
            && !arm.execution.core.frontier.is_at_function_exit()
        {
            return Err(self.step_error(format!(
                "the sole feasible {} execution arm has not reached its region boundary or function exit",
                if take_then { "then" } else { "else" }
            )));
        }
        self.validate_execution_join_arm_deltas(
            "path operation",
            "the decided",
            take_then,
            arm,
            parent_execution,
        )?;

        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        let (_, current_state, statement, _) = next_top_level_statement_from_frontier_position(
            parent_execution.view(),
            &parent_execution.core.state,
            context.function,
            context.arguments,
            context.claim_label,
            context.tactic_index,
            "decided branch",
        )?;
        let ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } = statement
        else {
            return Err(
                self.step_error("decided execution branch root no longer points at a C `if`")
            );
        };
        let surface_condition = surface_at_program_point(
            &surface_program_condition(
                &condition,
                &current_state,
                Some(&parent_execution.presentation.recorded_states),
            )?,
            &ProgramPointRef {
                region: CodeRegionRef::Region(statement_index),
                kind: ProgramPointKind::Entry,
            },
        )?;
        let source_arm = if take_then {
            then_branch.as_ref()
        } else {
            else_branch.as_ref()
        };
        let entry_steps = 1 + usize::from(matches!(source_arm, ProgramStatement::Skip));
        let mut selected_steps = Vec::with_capacity(entry_steps + arm.certificate.steps().len());
        selected_steps.push(ProofStep::Step);
        selected_steps.resize_with(entry_steps, || ProofStep::Step);
        selected_steps.extend_from_slice(arm.certificate.steps());
        let selected = ProofCertificate::from_steps(selected_steps)?;
        let empty = ProofCertificate::pruned_execution_arm();
        let (then_proof, else_proof) = if take_then {
            (selected, empty)
        } else {
            (empty, selected)
        };
        Ok(ProofStep::If {
            condition: surface_condition,
            ensuring: None,
            then_proof: Box::new(then_proof),
            else_proof: Box::new(else_proof),
        })
    }

    /// Retain the kernel's exact failed proposition, including a failed
    /// evaluation prerequisite, rather than reducing it to message text.
    fn interface_join_error(
        &self,
        message: &str,
        assertions: &[ProofAssertion],
        rejoins_cases: bool,
        parameter_binding: ParameterBinding<'_>,
        missing: Option<crate::kernel::proof::UnestablishedInterfaceGoal>,
    ) -> ClickError {
        let requirement = missing
            .as_ref()
            .map(|missing| ("goal", Box::new(missing.goal.clone()), None));
        let detail = missing
                .map(|missing| {
                    let fact = assertions
                        .iter()
                        .filter_map(|assertion| match assertion {
                            ProofAssertion::Fact(fact) => Some(fact),
                            ProofAssertion::Resource(_) => None,
                        })
                        .nth(missing.fact)
                        .map_or_else(String::new, |fact| {
                            format!(
                                " `{}`",
                                crate::surface::printing::source_click_proposition(fact)
                            )
                        });
                    let arm = match (rejoins_cases, missing.arm) {
                        (true, 0) => "first",
                        (true, _) => "second",
                        (false, 0) => "then",
                        (false, _) => "else",
                    };
                    let goal = crate::surface::diagnostics::describe_required_pure_fact(
                        &missing.goal,
                        parameter_binding,
                    );
                    if missing.arm == 2 && missing.side_condition {
                        // Each arm holds it from its own facts, which the
                        // join does not carry.
                        format!(
                            ": the arms hold the interface fact{fact}, but the join does not carry what its terms need to denote a value, `{goal}`. Prove that in each arm as well, for example `have defined(j + 1) by {{ ... }}` for a fact that mentions `j + 1`"
                        )
                    } else if missing.arm == 2 {
                        format!(": the join does not retain the interface fact{fact}")
                    } else if missing.side_condition {
                        format!(
                            ": the {arm} arm holds the interface fact{fact} but not what its terms need to denote a value, `{goal}`. Prove that in each arm as well, for example `have defined(j + 1) by {{ ... }}` for a fact that mentions `j + 1`"
                        )
                    } else {
                        format!(": the {arm} arm does not hold the interface fact{fact}")
                    }
                })
            .unwrap_or_default();
        self.step_error_with_requirement(
            format!("kernel rejected the checked `ensuring` interface: {message}{detail}"),
            None,
            requirement,
        )
    }

    fn resolve_interface_assertions(
        &self,
        written_assertions: &[ProofAssertion],
        context: &ExecutionProofContext<'_>,
    ) -> Result<Vec<ProofAssertion>, ClickError> {
        // The interface is written inside this frontier's proof scope: a
        // proof `match` arm's fields, `let` names, call-result binders. Its
        // entries name them as a `have` goal here would, so they are
        // resolved before anything is lowered.
        let proof_locals =
            crate::surface::lowering::ContractSubstitutions::new(&self.state().locals().values);
        written_assertions
            .iter()
            .map(|assertion| match assertion {
                ProofAssertion::Fact(fact) => {
                    crate::surface::lowering::substitute_click_proposition_in(fact, &proof_locals)
                        .map(ProofAssertion::Fact)
                        .map_err(|message| {
                            self.step_error(format!(
                                "could not resolve the names in an `ensuring` fact: {message}"
                            ))
                        })
                }
                ProofAssertion::Resource(resource) => {
                    crate::surface::verification::substitute_resource_clause_for_summary_in(
                        resource,
                        &proof_locals,
                    )
                    .map_err(|message| {
                        self.step_error(format!(
                            "could not resolve the names in an `ensuring` resource: {message}"
                        ))
                    })
                    .and_then(|resource| {
                        crate::surface::lowering::loop_resource_with_field_schema(
                            &resource,
                            context.resource_environment,
                        )
                    })
                    .map(ProofAssertion::Resource)
                }
            })
            .collect()
    }

    /// A sole surviving arm already has one concrete state. Validate its
    /// interface there, as for a decided C branch.
    pub(in crate::surface::proof) fn check_sole_arm_interface(
        &self,
        written: &[ProofAssertion],
    ) -> Result<Self, ClickError> {
        self.check_named_sole_arm_interface("branch ensuring", written)
    }

    fn check_named_sole_arm_interface(
        &self,
        interface_name: &str,
        written: &[ProofAssertion],
    ) -> Result<Self, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("`ensuring` requires an execution proof"));
        };
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("`ensuring` lost its execution state"))?;
        let obligation = self
            .focused_obligation()
            .ok_or_else(|| self.step_error("`ensuring` requires an open execution path"))?;
        let frontier_state = execution.core.state.clone();
        let result = match obligation {
            Obligation::FunctionOutcome(goal) => {
                execution.core.state = goal.data.core.state.clone();
                Some(goal.data.core.result.native())
            }
            Obligation::Frontier(_) if self.is_at_function_exit() => {
                let written = Arc::from(written);
                return self.defer_post_execution_source_tactic(
                    context.tactic_index,
                    usize::MAX,
                    PostExecutionTactic::Ensuring(written),
                    None,
                );
            }
            _ => None,
        };
        let assertions = self.resolve_interface_assertions(written, context)?;
        let facts = super::super::cursor_execution::check_concrete_branch_interface(
            interface_name,
            &assertions,
            written,
            &mut execution,
            context,
            self.facts(),
            result.as_deref(),
        )
        .map_err(|error| self.attach_step_diagnostic(error))?;
        execution.core.state = frontier_state;
        let state = self
            .state
            .publish_checked_focused_transition(
                obligation.clone(),
                facts,
                Some(Arc::new(execution)),
                Vec::new(),
                Vec::new(),
            )
            .map_err(|_| self.step_error("`ensuring` lost its open execution path"))?;
        Ok(self.with_kernel_state(state))
    }

    /// The merge law for a checked two-arm interface join: each arm is
    /// independently abstracted through the explicit `branch ensuring`
    /// interface before any result is selected, the join is accepted only
    /// when the abstract states and exported facts agree exactly, and the
    /// owned resource interface is consumed from both concrete arms before
    /// intersecting their residuals. Produces the abstract continuation
    /// context and the `Branch { ensuring, .. }` step.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn merge_interface_execution_join(
        &self,
        parent_facts: &PureFactStore,
        parent_execution: &ExecutionProofState,
        statement_index: usize,
        continuation_index: usize,
        continuation_remaining: &Option<Arc<ProgramStatement>>,
        execution_start_state: ExecutionState,
        // The C branch the arms came from, or `None` with
        // `proof_case_condition` when they are the arms of a logical proof split.
        checked_condition_split: Option<CheckedBranchSplit>,
        proof_case_condition: Option<&ProofCaseCondition>,
        assertions: Vec<ProofAssertion>,
        arms: [CheckedExecutionJoinArm<'_>; 2],
    ) -> Result<CheckedExecutionJoinParts, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        // A named interface resource is a binder declared inside a proof
        // script, so it gets its field schema here, where the interface is
        // lowered, as a loop binder does. The certificate keeps the
        // assertions as written.
        let written_assertions = assertions;
        let assertions = self.resolve_interface_assertions(&written_assertions, context)?;
        // The cases of a proof `if` rejoin where they stand: at the program
        // point both arms reached, not after a C statement.
        let rejoins_cases = proof_case_condition.is_some();
        let is_disjunction = proof_case_condition.is_some_and(ProofCaseCondition::is_cases);
        let interface_name = if is_disjunction {
            "cases ensuring"
        } else {
            "branch ensuring"
        };
        if rejoins_cases
            && !arms[0]
                .execution
                .core
                .frontier
                .at_same_program_point(&arms[1].execution.core.frontier)
        {
            let split = if is_disjunction {
                "`cases ensuring`"
            } else {
                "proof `if`"
            };
            return Err(self.step_error(format!(
                "the arms of this {split} end at different program points, so they cannot rejoin"
            )));
        }
        // `old(...)` in an interface fact means what it means everywhere
        // else in this proof: the function's entry, also inside a loop body.
        let interface_reference_state = context
            .old_reference_state(
                &parent_execution.core.frontier,
                &parent_execution.core.state,
            )
            .clone();
        let join_continuation = derive_execution_join_continuation(
            parent_execution,
            continuation_remaining,
            continuation_index,
        );
        // The interface anchors at its continuation's entry. A `branch
        // ensuring` that ends its region has no live parent continuation,
        // but the patched source layout supplies the same statically known
        // continuation statement the arms recorded at their boundaries.
        let target = ProgramPointRef {
            region: CodeRegionRef::Region(match &join_continuation {
                _ if rejoins_cases => arms[0].execution.core.frontier.next_statement_index,
                Some(join) => join.next_statement_index,
                None => continuation_index,
            }),
            kind: ProgramPointKind::Entry,
        };
        let interface_resource_specs = assertions
            .iter()
            .filter_map(|assertion| match assertion {
                ProofAssertion::Fact(_) => None,
                ProofAssertion::Resource(resource) => {
                    Some(crate::surface::verification::resource_clause_to_resource_spec(resource))
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        for (name, expected, arm) in [("then", true, &arms[0]), ("else", false, &arms[1])] {
            if !rejoins_cases && !arm.execution.core.frontier.is_at_region_boundary() {
                return Err(self.step_error(format!(
                    "{name} `branch ensuring` arm has not reached its region boundary"
                )));
            }
            self.validate_execution_join_arm_deltas(
                "interface join",
                name,
                expected,
                arm,
                parent_execution,
            )?;
        }
        let common_states = arms[0]
            .execution
            .presentation
            .recorded_states
            .common_descendant(
                &arms[1].execution.presentation.recorded_states,
                &parent_execution.presentation.recorded_states,
            )
            .ok_or_else(|| {
                self.step_error(
                    "`branch ensuring` arms do not descend from the root recorded states",
                )
            })?;
        // A mark freezes only the expressions inside `at(...)`. Mixed facts
        // still read the current arm/successor and need the same checked
        // interface lowering as unmarked facts. Resolve frozen expressions
        // from states shared by both arms, never an arm-private mark.
        let interface_specs = assertions
            .iter()
            .filter_map(|assertion| match assertion {
                ProofAssertion::Fact(fact) => Some(lower_branch_interface_fact(
                    fact,
                    context.parsed_function,
                    &interface_reference_state,
                    &parent_execution.core.state,
                    &target,
                    &common_states,
                    context.parameter_binding(),
                    context.spec_definitions,
                    // A fact is written at the branch: at its join the arms'
                    // locals have left scope, leaving the names in scope
                    // where the branch statement starts. It binds no Click
                    // names of the proof.
                    &crate::surface::lowering::elaborate_proof_clause(
                        fact,
                        context.parsed_function,
                        context
                            .constants
                            .source_layout
                            .site(parent_execution.core.frontier.next_statement_index)
                            .map_or_else(
                                || context.parsed_function.body_end_scope(),
                                |site| site.scope(),
                            ),
                        &PersistentBinderMap::default(),
                        &BTreeMap::new(),
                        false,
                        Some(&common_states),
                        context.spec_definitions,
                    ),
                )),
                ProofAssertion::Resource(_) => None,
            })
            .collect::<Result<Vec<_>, _>>()?;
        let joined_borrow_evidence = join_arm_borrow_evidence(
            parent_execution,
            [arms[0].execution, arms[1].execution],
            "interface execution join",
        )?;

        let sibling_join_states: [&ExecutionState; 2] =
            [&arms[0].execution.core.state, &arms[1].execution.core.state];
        // Both arms abstract from the higher of their two counters: their
        // abstractions are compared for equality below, so one shared lower
        // bound is what makes them agree, and taking the maximum is what
        // keeps the join off an identity either arm has already spent.
        let join_next_kernel_variable = arms[0]
            .execution
            .core
            .kernel_variable_mark()
            .max(arms[1].execution.core.kernel_variable_mark());

        let split_state = checked_condition_split.as_ref().map_or_else(
            || parent_execution.core.reached_state(),
            CheckedBranchSplit::state,
        );
        let arm_endpoints = arms
            .each_ref()
            .map(|arm| arm.execution.core.reached_state());
        let abstract_arm = |arm: &CheckedExecutionJoinArm<'_>,
                            other_abstraction: Option<&ExecutionState>|
         -> Result<(ExecutionProofState, PureFactStore), ClickError> {
            let mut execution = arm.execution.clone();
            let mut facts = arm.facts.clone();
            let ProofContext::Execution(context) = self.context.as_ref() else {
                unreachable!("execution branch retained a non-execution context")
            };
            apply_branch_interface_with_proof_facts(
                interface_name,
                &target,
                &assertions,
                &written_assertions,
                &mut execution,
                context,
                &mut facts,
                Some(
                    crate::surface::proof::cursor_execution::BranchInterfaceJoinInputs {
                        sibling_states: &sibling_join_states,
                        arm_endpoints,
                        split_state,
                        other_abstraction,
                        recorded_states: &common_states,
                        proof: self,
                        entry_facts: parent_facts,
                    },
                ),
                join_next_kernel_variable,
            )
            .map_err(|error| {
                let error = add_proof_branch_path(error, &execution.presentation.branch_path);
                match self.focus_branch(arm.branch_id) {
                    Ok(focused) => focused.attach_step_diagnostic(error),
                    Err(_) => error,
                }
            })?;
            Ok((execution, facts))
        };
        let (then_abstract, then_interface_facts) = abstract_arm(&arms[0], None)?;
        let (else_abstract, else_interface_facts) =
            abstract_arm(&arms[1], Some(&then_abstract.core.state))?;

        let then_interface_vec = then_interface_facts.to_vec();
        let else_interface_vec = else_interface_facts.to_vec();
        if then_interface_vec != else_interface_vec
            || !then_abstract.core.state.eq_with_memories_from(
                &else_abstract.core.state,
                parent_execution.core.state.memory(),
            )
        {
            // Say which part of the two abstractions disagrees: the arms
            // must agree on everything the interface does not abstract.
            let (then_state, else_state) = (&then_abstract.core.state, &else_abstract.core.state);
            let mut differing = Vec::new();
            if then_interface_vec != else_interface_vec {
                differing.push("the facts the interface exports");
            }
            if then_state.locals() != else_state.locals() {
                differing.push("the local variables");
            }
            let memory_parts = then_state.memory().differing_parts(else_state.memory());
            let memory_difference = format!("the memory ({})", memory_parts.join(", "));
            if then_state.memory() != else_state.memory() {
                differing.push(memory_difference.as_str());
            }
            if then_state.resources() != else_state.resources() {
                differing.push("the interface resources");
            }
            if differing.is_empty() {
                differing.push("state outside locals, memory, and resources");
            }
            return Err(self.step_error(format!(
                "`branch ensuring` arms produced different abstract successor states: they differ in {}",
                differing.join(", ")
            )));
        }

        // The facts the joined proof holds: the interface's, and what both
        // arms established anyway. The kernel constructs the resource
        // successor under exactly these facts.
        let mut facts = parent_facts.clone();
        let mut added_facts = Vec::new();
        let else_introduced: std::collections::BTreeSet<&Proposition> =
            arms[1].introduced_facts.iter().collect();
        let retained_facts = then_interface_vec
            .iter()
            .chain(arms[0].introduced_facts.iter().filter(|fact| {
                else_introduced.contains(fact)
                    && arms[0].facts.contains(fact)
                    && arms[1].facts.contains(fact)
            }))
            .collect::<Vec<_>>();
        for fact in &retained_facts {
            if !facts.contains_top_level(fact) {
                facts = facts.with_kernel_checked_fact((*fact).clone());
                added_facts.push((*fact).clone());
            }
        }

        // The kernel constructs the resource exchange from the concrete
        // arms. Supply only the arm abstraction here; constructing its
        // resource successor here would duplicate the same exchange.
        let abstract_state = (*then_abstract.core.state).clone();
        let mut execution = parent_execution.clone();
        execution.core.has_empty_execution_branch_leaf |=
            then_abstract.core.has_empty_execution_branch_leaf
                || else_abstract.core.has_empty_execution_branch_leaf;
        self.merge_branch_surface_facts(
            &mut execution,
            parent_execution,
            [&then_abstract, &else_abstract],
            true,
        )?;
        execution.core.state = abstract_state.clone().into();
        execution.core.borrow_evidence = joined_borrow_evidence;
        execution.presentation.recorded_states = common_states;
        execution.core.frontier.execution_start_state = Some(execution_start_state);
        match join_continuation {
            _ if rejoins_cases => {
                execution.core.frontier = arms[0].execution.core.frontier.clone();
            }
            Some(join) => {
                execution.core.frontier.next_statement_index = join.next_statement_index;
                execution.core.frontier.continuations = join.continuations;
                execution.core.frontier.position = FrontierPosition::StatementEntry {
                    remaining: join.remaining,
                };
            }
            None => {
                // The joined `branch ensuring` ends its enclosing region:
                // the parent rests at its own typed boundary.
                execution.core.frontier.continuations = PersistentSequence::default();
                if !finish_exhausted_region(&mut execution.core.frontier) {
                    return Err(self.step_error(
                        "execution `branch` reached the end of the function without a return",
                    ));
                }
            }
        }
        execution.core.has_structured_branch_history = true;
        execution.core.execution_abstraction = true;

        // The joined path is still on the cases the proof took before this
        // split. Its own two cases are the ones that end here.
        execution.presentation.case_assumptions =
            parent_execution.presentation.case_assumptions.clone();
        execution.core.next_opaque_call = then_abstract
            .core
            .next_opaque_call
            .max(else_abstract.core.next_opaque_call);
        // The fresh-variable counter is not carried across from the arms here.
        // This join invents identities, so the kernel recomputes the
        // abstraction below and installs the mark that abstraction reached
        // (`record_interface_branch_join`). A counter the surface chose is
        // exactly what was not being checked.
        migrate_arm_metadata(&mut execution, &arms, false);
        execution.presentation.branch_path.clear();
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };

        for fact in retained_facts {
            for surface in then_abstract.surface_propositions.surfaces(fact) {
                if else_abstract
                    .surface_propositions
                    .surfaces(fact)
                    .any(|candidate| candidate == surface)
                {
                    execution
                        .presentation
                        .surface_propositions
                        .record_lowering(surface, fact)?;
                }
            }
        }

        let joined_state = (*execution.core.state).clone();
        let arm_effect_facts: [&ExecutionFacts; 2] = [
            arms[0].introduced_effect_facts(),
            arms[1].introduced_effect_facts(),
        ];
        let joined_effect = match checked_condition_split {
            Some(checked_condition_split) => {
                let [Some(then_theorem), Some(else_theorem)] =
                    [arms[0].condition_theorem, arms[1].condition_theorem]
                else {
                    return Err(self
                        .step_error("checked interface join lost one of its condition theorems"));
                };
                execution.core.record_interface_branch_join(
                    checked_condition_split,
                    parent_facts,
                    [then_theorem, else_theorem],
                    [arms[0].facts, arms[1].facts],
                    &parent_execution.core,
                    [&arms[0].execution.core, &arms[1].execution.core],
                    context.function,
                    context.arguments,
                    &interface_specs,
                    &interface_resource_specs,
                    arm_effect_facts,
                    &joined_state,
                    &facts,
                    Some(&interface_reference_state),
                )
            }
            None => execution.core.record_interface_proof_case_join(
                &parent_execution.core,
                parent_facts,
                [
                    (&arms[0].execution.core, arms[0].facts),
                    (&arms[1].execution.core, arms[1].facts),
                ],
                context.function,
                context.arguments,
                &interface_specs,
                &interface_resource_specs,
                arm_effect_facts,
                &joined_state,
                &facts,
                Some(&interface_reference_state),
            ),
        }
        .map_err(|message| {
            let missing = (message == "an interface fact is not established by both concrete arms"
                || message == "an interface fact is not retained at the abstract successor")
                .then(crate::kernel::proof::take_unestablished_interface_goal)
                .flatten();
            self.interface_join_error(
                message,
                &assertions,
                rejoins_cases,
                context.parameter_binding(),
                missing,
            )
        })?;
        append_execution_effect_facts(&mut execution.core.effect_facts, &joined_effect);

        let abstract_state = (*execution.core.state).clone();
        if !rejoins_cases {
            execution
                .presentation
                .recorded_states
                .record_effect(execution.core.last_footprint.as_ref());
        }
        execution
            .presentation
            .recorded_states
            .insert(target, abstract_state.clone());
        if !rejoins_cases {
            execution.presentation.recorded_states.insert(
                ProgramPointRef {
                    region: CodeRegionRef::Region(statement_index),
                    kind: ProgramPointKind::Exit,
                },
                abstract_state.clone(),
            );
        }
        if !rejoins_cases {
            record_statement_program_state(
                &mut execution.presentation.recorded_states,
                context.function_block,
                statement_index,
                ProgramPointKind::Exit,
                abstract_state,
            );
        }
        record_current_statement_entry(
            &execution.core.frontier,
            &mut execution.presentation.recorded_states,
            &execution.core.state,
            context.function_block,
            context.function,
            context.arguments,
            context.claim_label,
            context.tactic_index,
            "branch ensuring",
        )?;

        #[cfg(test)]
        CHECKED_EXECUTION_INTERFACE_JOINS.with(|count| count.set(count.get() + 1));

        // A logical split keeps even an empty interface so replay requests a join.
        let written_ensuring = (proof_case_condition.is_some() || !written_assertions.is_empty())
            .then_some(written_assertions);
        let [then_view, else_view] = arms;
        let step = match proof_case_condition {
            Some(condition) => condition.step(
                written_ensuring,
                then_view.certificate,
                else_view.certificate,
            ),
            None => ProofStep::Branch {
                ensuring: written_ensuring.clone(),
                then_proof: Box::new(then_view.certificate),
                else_proof: Box::new(else_view.certificate),
            },
        };
        Ok(CheckedExecutionJoinParts {
            trace_arm_paths: None,
            execution,
            facts,
            common_added_facts: added_facts,
            step,
        })
    }

    /// Joins the two sibling execution frontier goals created by
    /// [`Proof::split_focused_execution_branch`] through one explicit
    /// common frontier interface, resuming the parent obligation under its
    /// original id with the abstract continuation context. A one-arm split
    /// is a decided path: the interface is validated on the sole sibling
    /// with no abstraction or resource merge, as in the container form.
    pub(in crate::surface::proof) fn join_focused_execution_interface(
        &self,
        record: &ExecutionSplit<'a>,
        assertions: Vec<ProofAssertion>,
    ) -> Result<Self, ClickError> {
        let sole_arm = match record.arm_branches {
            [Some(id), None] => Some((true, 0usize, id)),
            [None, Some(id)] => Some((false, 1, id)),
            _ => None,
        };
        if let Some((take_then, arm_index, id)) = sole_arm {
            let [mut steps, trailing] =
                self.partition_steps_since(&record.marker, record.split, [id, id])?;
            steps.extend(trailing);
            let name = if take_then { "then" } else { "else" };
            let view = self.sibling_execution_arm_view(record, name, arm_index, id, steps)?;
            let mut parts = self.merge_decided_interface_execution_path(
                &record.parent_execution,
                record.continuation_index,
                take_then,
                assertions,
                &view,
            )?;
            self.install_parent_frontier_after_decided(&mut parts.execution, record)?;
            return self.resume_parent_after_sibling_join(record, [id, id], parts);
        }
        let (ids, arms) = self.sibling_execution_arm_views(record)?;
        let parts = self.merge_interface_execution_join(
            &record.parent_facts,
            &record.parent_execution,
            record.statement_index,
            record.continuation_index,
            &record.continuation_remaining,
            record.execution_start_state.clone(),
            match &record.checked_split {
                CheckedExecutionSplit::Branch(split) => Some(split.clone()),
                CheckedExecutionSplit::CallOutcomes(_) => {
                    return Err(
                        self.step_error("`branch ensuring` cannot apply to a call-outcome split")
                    );
                }
            },
            None,
            assertions,
            arms,
        )?;
        self.resume_parent_after_sibling_join(record, ids, parts)
    }

    pub(in crate::surface::proof) fn retain_case_after_sibling_refutation(
        &self,
        record: &ExecutionProofCaseSplit<'a>,
        refuted: &Self,
    ) -> Result<Self, ClickError> {
        let state = self
            .state
            .retain_frontier_after_case_refutation(&record.parent_execution.core, &refuted.state)
            .map_err(|message| self.step_error(message))?;
        Ok(self.with_kernel_state(state))
    }

    pub(in crate::surface::proof) fn join_after_case_refutation(
        &self,
        record: &ExecutionProofCaseSplit<'a>,
        ensuring: Option<Vec<ProofAssertion>>,
    ) -> Result<Self, ClickError> {
        let [then_steps, else_steps] =
            self.partition_steps_since(&record.marker, record.split, record.arm_branches)?;
        let mut execution = self
            .execution()
            .cloned()
            .ok_or_else(|| self.step_error("the surviving case lost its execution state"))?;
        if !self.is_at_function_exit() {
            execution.presentation.case_assumptions = record
                .parent_execution
                .presentation
                .case_assumptions
                .clone();
        }
        let parts = CheckedExecutionJoinParts {
            execution,
            facts: self.facts().clone(),
            common_added_facts: Vec::new(),
            step: record.case_condition.step(
                ensuring.clone(),
                ProofCertificate::from_steps(then_steps)?,
                ProofCertificate::from_steps(else_steps)?,
            ),
            trace_arm_paths: None,
        };
        // Restore the split's lexical scope before continuing on the parent.
        let mut locals = record.parent_locals.clone();
        locals.next_choice_variable = locals
            .next_choice_variable
            .max(self.state.locals().next_choice_variable);
        let joined = self
            .with_kernel_state(self.state.with_locals(locals))
            .resume_parent_after_sibling_join_from_marker(
                &record.marker,
                record.split,
                record.arm_branches,
                parts,
            )?;
        if let Some(assertions) = ensuring {
            let name = if record.is_cases() {
                "cases ensuring"
            } else {
                "branch ensuring"
            };
            return joined.check_named_sole_arm_interface(name, &assertions);
        }
        Ok(joined)
    }

    /// Rejoins the two arms of a logical execution split through an
    /// explicit interface: the arms end at one program point in different
    /// states, and the proof continues once from the abstraction of both
    /// that keeps what the interface names.
    pub(in crate::surface::proof) fn join_focused_execution_if_interface(
        &self,
        record: &ExecutionProofCaseSplit<'a>,
        assertions: Vec<ProofAssertion>,
    ) -> Result<Self, ClickError> {
        let [then_steps, else_steps] =
            self.partition_steps_since(&record.marker, record.split, record.arm_branches)?;
        let then_view = self.sibling_execution_arm_view_from_bases(
            "then",
            record.split,
            record.arm_branches[0],
            then_steps,
            &record.base_facts[0],
            &record.common_facts,
            &record.base_executions[0],
            None,
        )?;
        let else_view = self.sibling_execution_arm_view_from_bases(
            "else",
            record.split,
            record.arm_branches[1],
            else_steps,
            &record.base_facts[1],
            &record.common_facts,
            &record.base_executions[1],
            None,
        )?;
        let statement_index = record.parent_execution.core.frontier.next_statement_index;
        let parts = self.merge_interface_execution_join(
            &record.common_facts,
            &record.parent_execution,
            statement_index,
            statement_index,
            &None,
            record.execution_start_state.clone(),
            None,
            Some(&record.case_condition),
            assertions,
            [then_view, else_view],
        )?;
        self.resume_parent_after_sibling_join_from_marker(
            &record.marker,
            record.split,
            record.arm_branches,
            parts,
        )
    }

    /// Carries only checked C-branch anchor spellings across a structural
    /// join, when `carry_condition_spellings` is set. A terminal join does
    /// not set it: carrying them there re-recorded every enclosing arm's
    /// condition at each nested join, quadratic work in a function's early
    /// returns, for a frontier that has no successor to read them.
    /// The persistent fact set is owned by `Proof`; it retains exact
    /// historical premises and extraction spellings without publishing
    /// unrelated arm-local predicate or resource evidence.
    pub(super) fn merge_branch_surface_facts(
        &self,
        execution: &mut ExecutionProofState,
        parent: &ExecutionProofState,
        arms: [&ExecutionProofState; 2],
        carry_condition_spellings: bool,
    ) -> Result<(), ClickError> {
        self.merge_branch_generated_load_bindings(execution, parent, arms)?;
        self.merge_branch_generated_load_source_events(execution, parent, arms)?;
        merge_branch_store_separation_misses(execution, parent, arms);
        if !carry_condition_spellings {
            return Ok(());
        }
        for arm in arms {
            let introduced = arm
                .branch_surface_facts
                .introduced_since(&parent.branch_surface_facts)
                .ok_or_else(|| {
                    self.step_error(
                        "execution branch surface facts do not descend from the split root",
                    )
                })?;
            for fact in introduced {
                for surface in arm.surface_propositions.surfaces(&fact) {
                    execution
                        .presentation
                        .surface_propositions
                        .record_lowering(surface, &fact)?;
                }
                execution.presentation.branch_surface_facts.insert(fact);
            }
        }
        Ok(())
    }

    /// Propagates only producer observations appended by each arm after the
    /// split root. The presentation map is persistent, while the event
    /// sequence supplies an identity-checked, output-sized arm delta. A
    /// conflicting exact observation is reduced to the existing variable
    /// tombstone by `record_generated_load_bindings`.
    fn merge_branch_generated_load_bindings(
        &self,
        execution: &mut ExecutionProofState,
        parent: &ExecutionProofState,
        arms: [&ExecutionProofState; 2],
    ) -> Result<(), ClickError> {
        for (name, arm) in [("then", arms[0]), ("else", arms[1])] {
            let introduced = arm
                .presentation
                .generated_load_binding_events
                .suffix_since(&parent.presentation.generated_load_binding_events)
                .ok_or_else(|| {
                    self.step_error(format!(
                        "{name} execution load bindings do not descend from the split root"
                    ))
                })?;
            execution
                .presentation
                .record_generated_load_bindings(&introduced);
        }
        Ok(())
    }

    /// Propagates source identities appended by each arm after the split
    /// root. The persistent event sequence keeps this merge output-sized and
    /// rejects a non-descending arm rather than scanning ambient facts.
    fn merge_branch_generated_load_source_events(
        &self,
        execution: &mut ExecutionProofState,
        parent: &ExecutionProofState,
        arms: [&ExecutionProofState; 2],
    ) -> Result<(), ClickError> {
        for (name, arm) in [("then", arms[0]), ("else", arms[1])] {
            let introduced = arm
                .presentation
                .generated_load_source_events
                .suffix_since(&parent.presentation.generated_load_source_events)
                .ok_or_else(|| {
                    self.step_error(format!(
                        "{name} execution load source events do not descend from the split root"
                    ))
                })?;
            execution
                .presentation
                .record_generated_load_source_events(&introduced);
        }
        Ok(())
    }

    /// The merge law for a terminal two-arm execution join: both arms
    /// completed at function exit, so distinct return outcomes remain as
    /// separate paths instead of requiring one equal C state. Produces the
    /// function-exit continuation context and the structured logical `If`
    /// step, wrapping each arm's body certificate with its explicit entry
    /// steps. Callers assemble the successor proof.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn merge_terminal_execution_join(
        &self,
        parent_facts: &PureFactStore,
        parent_execution: &ExecutionProofState,
        statement_index: usize,
        execution_start_state: ExecutionState,
        proof_case_condition: Option<ProofCaseCondition>,
        call: Option<&CallOutcomeSplitPresentation>,
        arms: [CheckedExecutionJoinArm<'_>; 2],
    ) -> Result<CheckedExecutionJoinParts, ClickError> {
        // Both arms completed at function exit. Their outcomes remain
        // separate paths, each with its own state and resources, and kernel
        // certification runs once per recorded case, so the arms' resource
        // contexts need not agree.
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("terminal execution join retained a non-execution context")
        };
        let call_outcomes = call.is_some();
        let proof_case_split = proof_case_condition.is_some();
        let has_terminal_cursor = arms.iter().any(|arm| {
            arm.execution.presentation.post_execution_tactics.len()
                > parent_execution.presentation.post_execution_tactics.len()
        });
        let terminal_route = if !call_outcomes && has_terminal_cursor {
            Some(new_terminal_execution_route()?)
        } else {
            None
        };
        let (surface_condition, empty_source_arms, direct_returns) = if call_outcomes {
            (
                SyntaxProposition::Comparison {
                    left: SyntaxTerm::ProgramExpression(ProgramExpression::Value(
                        crate::kernel::api::int32(0),
                    )),
                    operator: ComparisonOperator::Equal,
                    right: SyntaxTerm::ProgramExpression(ProgramExpression::Value(
                        crate::kernel::api::int32(0),
                    )),
                },
                [false, false],
                false,
            )
        } else if let Some(condition) = &proof_case_condition {
            (condition.proposition().clone(), [false, false], false)
        } else {
            let (_, current_state, statement, _) = next_top_level_statement_from_frontier_position(
                parent_execution.view(),
                &parent_execution.core.state,
                context.function,
                context.arguments,
                context.claim_label,
                context.tactic_index,
                "terminal branch join",
            )?;
            let ProgramStatement::If {
                condition,
                then_branch,
                else_branch,
            } = statement
            else {
                return Err(
                    self.step_error("terminal execution branch root no longer points at a C `if`")
                );
            };
            (
                surface_at_program_point(
                    &surface_program_condition(
                        &condition,
                        &current_state,
                        Some(&parent_execution.presentation.recorded_states),
                    )?,
                    &ProgramPointRef {
                        region: CodeRegionRef::Region(statement_index),
                        kind: ProgramPointKind::Entry,
                    },
                )?,
                [
                    matches!(then_branch.as_ref(), ProgramStatement::Skip),
                    matches!(else_branch.as_ref(), ProgramStatement::Skip),
                ],
                matches!(then_branch.as_ref(), ProgramStatement::Return(_))
                    && matches!(else_branch.as_ref(), ProgramStatement::Return(_)),
            )
        };
        // Outcome routing uses the C condition even when the terminal
        // certificate is written as a `branch`.
        let split_condition = proof_case_condition
            .clone()
            .unwrap_or_else(|| ProofCaseCondition::If(surface_condition.clone()));
        for (name, expected, arm) in [("then", true, &arms[0]), ("else", false, &arms[1])] {
            if !arm.execution.core.frontier.is_at_function_exit() {
                return Err(self.step_error(format!(
                    "{name} branch arm has not completed at function exit"
                )));
            }
            if !call_outcomes {
                self.validate_execution_join_arm_deltas(
                    "terminal join",
                    name,
                    expected,
                    arm,
                    parent_execution,
                )?;
            }
        }

        // Keep the logical encoding for nested or falling-through C arms:
        // replay as a written branch would impose a bounded arm and its
        // recursive region checker on those scripts.
        let replay_as_branch = direct_returns
            && parent_execution.core.frontier.region == ExecutionRegionKind::Function;
        let terminal_certificate = |body: &ProofCertificate, empty_source_arm: bool| {
            let entry_steps = 1 + u8::from(empty_source_arm);
            let mut steps = Vec::with_capacity(usize::from(entry_steps) + body.steps().len());
            steps.resize_with(usize::from(entry_steps), || ProofStep::Step);
            steps.extend_from_slice(body.steps());
            let certificate = ProofCertificate::from_steps(steps)?;
            Ok::<_, ClickError>(if replay_as_branch {
                certificate.with_checked_branch_entry_steps(entry_steps)
            } else {
                certificate
            })
        };
        let then_proof = if proof_case_split || call_outcomes {
            arms[0].certificate.clone()
        } else {
            terminal_certificate(&arms[0].certificate, empty_source_arms[0])?
        };
        let else_proof = if proof_case_split || call_outcomes {
            arms[1].certificate.clone()
        } else {
            terminal_certificate(&arms[1].certificate, empty_source_arms[1])?
        };
        let then_expansion = &arms[0].execution.presentation.expansion;
        let else_expansion = &arms[1].execution.presentation.expansion;
        let common_states = arms[0]
            .execution
            .presentation
            .recorded_states
            .common_descendant(
                &arms[1].execution.presentation.recorded_states,
                &parent_execution.presentation.recorded_states,
            )
            .ok_or_else(|| {
                self.step_error(
                    "terminal execution arms do not descend from the branch root's recorded states",
                )
            })?;

        // Root facts remain shared in `ProofState`. Only facts introduced in
        // one arm need to be copied into that arm's returned execution paths;
        // doing so avoids duplicating the complete ambient proof context per
        // outcome.
        let completed_arms = [&arms[0], &arms[1]].map(|arm| {
            arm.execution
                .core
                .frontier
                .execution()
                .expect("validated terminal arm")
        });
        // The trace shows the arm that holds a failing outcome path; the
        // joined outcomes list the then-arm's paths first.
        let trace_arm_paths = crate::surface::proof_trace::enabled_for(self.claim_label())
            .then(|| completed_arms.map(|completed| completed.path_count()));
        let can_share_publication = !call_outcomes
            && terminal_route.is_none()
            && arms.iter().zip(completed_arms).all(|(arm, completed)| {
                arm.execution.core.frontier_loop_rules.is_empty()
                    && arm.execution.presentation.loop_return_proofs.is_empty()
                    && completed.path_count() == arm.execution.core.execution_evidence.len()
                    && arm.introduced_facts.iter().all(|fact| {
                        completed.common_facts_contain(&ExecutionPureFact::new(fact.clone()))
                    })
                    && (!arm.execution.presentation.outcome_evidence.is_empty()
                        || completed.path_count() == 1)
            });
        #[cfg(test)]
        TERMINAL_PUBLICATION_VISITS.with(|counts| {
            let (shared, read) = counts.get();
            counts.set((
                shared + usize::from(can_share_publication),
                read + if can_share_publication {
                    0
                } else {
                    completed_arms
                        .iter()
                        .map(|paths| paths.path_count())
                        .sum::<usize>()
                },
            ));
        });
        let (outcomes, execution_evidence, outcome_evidence) = if can_share_publication {
            let outcomes = crate::kernel::concat_retained_function_candidates(
                execution_start_state.clone(),
                completed_arms,
                parent_execution.core.publication_case_prefix(),
            );
            let mut evidence = arms[0].execution.core.execution_evidence.clone();
            evidence.append_shared(&arms[1].execution.core.execution_evidence);
            let arm_evidence = |arm: &CheckedExecutionJoinArm<'_>| {
                if arm.execution.presentation.outcome_evidence.is_empty() {
                    vec![arm.execution.evidence_for_outcome(0)].into()
                } else {
                    arm.execution.presentation.outcome_evidence.clone()
                }
            };
            let mut outcome_evidence: crate::kernel::proof::PersistentVector<OutcomeEvidence> =
                arm_evidence(&arms[0]);
            outcome_evidence.append_shared(&arm_evidence(&arms[1]));
            (outcomes, evidence, outcome_evidence)
        } else {
            #[cfg(test)]
            let materialized_before = crate::kernel::assumptions::materialized_execution_facts();
            let mut paths = Vec::new();
            let mut execution_evidence = Vec::new();
            let mut outcome_evidence: Vec<OutcomeEvidence> = Vec::new();
            for (arm_index, arm) in arms.iter().enumerate() {
                let completed = arm
                    .execution
                    .core
                    .frontier
                    .execution()
                    .expect("validated terminal arm is at function exit");
                if completed.paths().len() != arm.execution.core.execution_evidence.len() {
                    return Err(self.step_error(format!(
                        "{} terminal branch arm lost its checked execution evidence",
                        if arm_index == 0 { "then" } else { "else" }
                    )));
                }
                // Every path the arm completed publishes the arm's case facts
                // first, so a fact among them needs no lookup in the path's own
                // (otherwise unindexed) streams.
                let arm_case_facts = arm.execution.core.publication_case_prefix();
                arm_case_facts.ensure_indexed();
                let route_decision = terminal_route.map(|_| {
                    Arc::new(ExecutionBranchDecision {
                        fingerprint: std::sync::OnceLock::new(),
                        condition: surface_condition.clone(),
                        value: arm_index == 0,
                    })
                });
                for (arm_path_index, path) in completed.paths().iter().enumerate() {
                    let mut path_evidence = arm.execution.evidence_for_outcome(arm_path_index);
                    if path_evidence
                        .checked_leaf_facts
                        .as_deref()
                        .is_some_and(|(candidate, _, _)| !candidate.shares_record_with(path))
                    {
                        path_evidence.checked_leaf_facts = None;
                    }

                    if call_outcomes {
                        // A nested split was joined first, so its edge follows this one.
                        path_evidence.call_routes.insert(0, arm_index == 0);
                    }
                    // A returned path of a summarized loop carries what the arm
                    // had established when its loop was summarized, not what the
                    // arm went on to establish on the continuing path.
                    let introduced = match arm
                    .execution
                    .core
                    .pending_loop_return_pure_facts(arm_path_index)
                {
                    Some(returned_facts) => {
                        returned_facts.introduced_since(parent_facts).ok_or_else(|| {
                            self.step_error(
                                "a loop's returned path does not descend from the branch root's facts",
                            )
                        })?
                    }
                    None => arm.introduced_facts.clone(),
                };
                    // The arm's checked introduction delta is true on every
                    // descendant leaf. Preserve its checked context through
                    // publication; summarized loop returns keep their own base.
                    if path_evidence.loop_return.is_some() {
                        path_evidence.checked_leaf_facts = None;
                    } else if let Some(cache) = &mut path_evidence.checked_leaf_facts
                        // A leaf already holding the delta, as each of a run
                        // of returns does, is shared rather than copied.
                        && introduced
                            .iter()
                            .any(|proposition| !cache.1.contains_top_level(proposition))
                    {
                        let (_, facts, _) = Arc::make_mut(cache);
                        for proposition in &introduced {
                            *facts = facts.with_kernel_checked_fact(proposition.clone());
                        }
                    }
                    // The path's facts are its own facts and then its effects
                    // they do not repeat. Membership reads both indexes; the
                    // path's (possibly long) streams are shared, never merged
                    // into a fresh copy, so a path an enclosing join republishes
                    // costs its introduced facts rather than its whole history.
                    let mut additional_facts = crate::kernel::ExecutionFacts::new();
                    for proposition in &introduced {
                        // This is an ordinary logical introduction, not a new
                        // producer record. An existing certified occurrence
                        // already states it and retains its producer metadata.
                        if !arm_case_facts.contains_proposition(proposition)
                            && !path.facts().contains_proposition(proposition)
                            && !path.effect_facts().contains_proposition(proposition)
                            && !additional_facts.contains_proposition(proposition)
                        {
                            additional_facts.push(ExecutionPureFact::new(proposition.clone()));
                        }
                    }
                    // Equal-looking outcomes can carry different checked case
                    // evidence. Retain every leaf with its own path_evidence rather
                    // than discarding the evidence of a coincident outcome.
                    let published =
                        crate::kernel::program_function_execution_candidate_with_additional_facts(
                            path,
                            &additional_facts,
                        );
                    // A path this join republishes unchanged keeps its
                    // record, and its leaf is shared rather than copied.
                    if let Some(cache) = &mut path_evidence.checked_leaf_facts
                        && !cache.0.shares_record_with(&published)
                    {
                        let (candidate, _, _) = Arc::make_mut(cache);
                        // Reclassification preserves the checked facts;
                        // this join admitted the new arm suffix above.
                        *candidate = published.clone();
                    }
                    paths.push(published);
                    execution_evidence
                        .push(arm.execution.core.execution_evidence[arm_path_index].clone());
                    // Proof cases retain their decision when the checked arm
                    // opens, so this path already shares the complete ordered
                    // case history. A join must not rebuild its nested suffix.
                    if let Some(route) = terminal_route {
                        path_evidence.branch_decisions.record_route(
                            route,
                            Arc::clone(
                                route_decision
                                    .as_ref()
                                    .expect("terminal route owns its decision"),
                            ),
                        );
                    }
                    outcome_evidence.push(path_evidence);
                }
            }

            #[cfg(test)]
            TERMINAL_JOIN_MATERIALIZED_FACTS.with(|count| {
                count.set(
                    count.get() + crate::kernel::assumptions::materialized_execution_facts()
                        - materialized_before,
                )
            });
            let outcomes = crate::kernel::program_function_execution_candidates_from_retained_paths(
                execution_start_state.clone(),
                context.function.clone(),
                context.arguments.to_vec(),
                paths,
            );
            (outcomes, execution_evidence.into(), outcome_evidence.into())
        };
        let mut execution = parent_execution.clone();
        execution.core.has_empty_execution_branch_leaf |= arms
            .iter()
            .any(|arm| arm.execution.core.has_empty_execution_branch_leaf);
        self.merge_branch_surface_facts(
            &mut execution,
            parent_execution,
            [arms[0].execution, arms[1].execution],
            // Both arms ended at function exit: nothing runs after this
            // join to cite an arm's condition, and each terminal path keeps
            // its own spellings in its outcome evidence.
            false,
        )?;
        execution.core.state = execution_start_state.clone().into();
        execution.presentation.recorded_states = common_states;
        execution.core.frontier.continuations.clear();
        execution.core.frontier.execution_start_state = Some(execution_start_state);
        execution.core.frontier.position = FrontierPosition::FunctionExit {
            execution: outcomes,
        };
        execution.core.execution_evidence = execution_evidence;
        // Each arm's completed paths, the returned loop paths it retained
        // among them, are in the joined set above.
        execution.core.clear_pending_loop_returns();
        execution.core.borrow_evidence = crate::kernel::empty_checked_borrow_evidence_sequence();
        execution.core.evidence_completed = true;
        execution.core.evidence_state = None;
        execution.core.evidence_source = None;
        execution.presentation.branch_decisions =
            parent_execution.presentation.branch_decisions.clone();
        execution.presentation.outcome_evidence = outcome_evidence;
        if call_outcomes {
            execution.presentation.call_outcome_edges = execution
                .presentation
                .outcome_evidence
                .iter()
                .map(|path| path.call_routes.first().copied())
                .collect();
        }
        execution.core.has_structured_branch_history = true;
        execution.core.next_opaque_call = arms[0]
            .execution
            .core
            .next_opaque_call
            .max(arms[1].execution.core.next_opaque_call);
        // A structural join invents no identity: it keeps the arms' own
        // states, so the successor only has to stay clear of what either arm
        // spent. The checked setter is what makes that a forward move rather
        // than a surface-chosen counter.
        advance_joined_kernel_variable_mark(&mut execution, &arms)
            .map_err(|message| self.step_error(message))?;
        // The frontier holds every effect either arm retained. Each arm's
        // stream is the root's followed by its own suffix, so start from the
        // arm that appended more and add the other's suffix: a run of early
        // returns nests every deeper effect in one arm, which this join then
        // shares instead of copying.
        let base =
            usize::from(arms[1].introduced_effect_count() >= arms[0].introduced_effect_count());
        execution.core.effect_facts = arms[base].execution.core.effect_facts.clone();
        append_execution_effect_facts(
            &mut execution.core.effect_facts,
            arms[1 - base].introduced_effect_facts(),
        );
        migrate_arm_metadata(&mut execution, &arms, true);
        execution.presentation.branch_path = parent_execution.presentation.branch_path.clone();
        execution.presentation.case_assumptions =
            parent_execution.presentation.case_assumptions.clone();

        // A selected-site capture is attribution metadata for one source
        // occurrence. It may be inherited unchanged by both arms, or begin
        // in exactly one arm. Retain that cursor across the audited join, but
        // reject two different captures rather than guessing which source
        // occurrence owns the eventual expansion.
        let parent_capture = parent_execution
            .presentation
            .expansion
            .deferred_tactic_capture
            .as_ref();
        let then_capture = then_expansion.deferred_tactic_capture.as_ref();
        let else_capture = else_expansion.deferred_tactic_capture.as_ref();
        if parent_capture.is_some()
            && (then_capture != parent_capture || else_capture != parent_capture)
        {
            return Err(
                self.step_error("terminal execution arm lost its inherited selected-tactic cursor")
            );
        }
        execution.presentation.expansion.deferred_tactic_capture =
            match (then_capture, else_capture) {
                (Some(then_capture), Some(else_capture)) if then_capture == else_capture => {
                    Some(then_capture.clone())
                }
                (Some(capture), None) if parent_capture.is_none() => {
                    let mut capture = capture.clone();
                    capture.branch_skeleton = Arc::new(if call_outcomes {
                        vec![ProofTactic::CallOutcomes(ProofCallOutcomes {
                            payload_bindings: call
                                .map_or([None, None], |call| call.payload_bindings.clone()),
                            returned_tactics: capture.branch_skeleton.as_ref().clone(),
                            threw_tactics: Vec::new(),
                        })]
                    } else {
                        vec![
                            split_condition
                                .tactic(capture.branch_skeleton.as_ref().clone(), Vec::new()),
                        ]
                    });
                    Some(capture)
                }
                (None, Some(capture)) if parent_capture.is_none() => {
                    let mut capture = capture.clone();
                    capture.branch_skeleton = Arc::new(if call_outcomes {
                        vec![ProofTactic::CallOutcomes(ProofCallOutcomes {
                            payload_bindings: call
                                .map_or([None, None], |call| call.payload_bindings.clone()),
                            returned_tactics: Vec::new(),
                            threw_tactics: capture.branch_skeleton.as_ref().clone(),
                        })]
                    } else {
                        vec![
                            split_condition
                                .tactic(Vec::new(), capture.branch_skeleton.as_ref().clone()),
                        ]
                    });
                    Some(capture)
                }
                (None, None) => None,
                _ => {
                    return Err(self.step_error(
                        "terminal execution arms retained different selected-tactic cursors",
                    ));
                }
            };

        let parent_batch = &parent_execution
            .presentation
            .expansion
            .batch_deferred_captures;
        let mut batch = parent_batch.clone();
        for (arm_index, arm_expansion) in [then_expansion, else_expansion].into_iter().enumerate() {
            for (index, arm_capture) in &arm_expansion.batch_deferred_captures {
                if let Some(parent) = parent_batch.get(index) {
                    if parent != arm_capture {
                        return Err(
                            self.step_error("terminal arm changed an inherited batch cursor")
                        );
                    }
                    continue;
                }
                if let Some(existing) = batch.get(index) {
                    if existing.source_index != arm_capture.source_index {
                        return Err(self
                            .step_error("terminal arms disagree about a selected source cursor"));
                    }
                    let mut combined = existing.clone();
                    let mut skeleton = combined.branch_skeleton.as_ref().clone();
                    match skeleton.as_mut_slice() {
                        [ProofTactic::If(branch)] if !call_outcomes && arm_index == 1 => {
                            branch.else_tactics = arm_capture.branch_skeleton.as_ref().clone();
                        }
                        [ProofTactic::CallOutcomes(branch)] if call_outcomes && arm_index == 1 => {
                            branch.threw_tactics = arm_capture.branch_skeleton.as_ref().clone();
                        }
                        _ => {
                            return Err(self.step_error(
                                "selected batch cursor lost its terminal branch owner",
                            ));
                        }
                    }
                    combined.branch_skeleton = Arc::new(skeleton);
                    batch.insert(*index, combined);
                    continue;
                }
                let mut captured = arm_capture.clone();
                let (first, second) = if arm_index == 0 {
                    (captured.branch_skeleton.as_ref().clone(), Vec::new())
                } else {
                    (Vec::new(), captured.branch_skeleton.as_ref().clone())
                };
                captured.branch_skeleton = Arc::new(if call_outcomes {
                    vec![ProofTactic::CallOutcomes(ProofCallOutcomes {
                        payload_bindings: call
                            .map_or([None, None], |call| call.payload_bindings.clone()),
                        returned_tactics: first,
                        threw_tactics: second,
                    })]
                } else {
                    vec![split_condition.tactic(first, second)]
                });
                batch.insert(*index, captured);
            }
        }
        execution.presentation.expansion.batch_deferred_captures = batch;
        // Terminal arm tactics are source-order cursors, not semantic state.
        // Preserve only the append-only suffix each checked arm added after
        // the split root, nested under the exact condition this audited join
        // retained in its `If` record. Ordered finalization later asks
        // each focused branch outcome Proof to select one arm and apply those
        // ordinary operations; the joined execution frontier gains no facts,
        // C state, resources, or successor authority from this tree.
        let then_post_execution = arms[0]
            .execution
            .presentation
            .post_execution_tactics
            .suffix_since(&parent_execution.presentation.post_execution_tactics)
            .ok_or_else(|| {
                self.step_error(
                    "terminal then-arm finalization cursor does not descend from the split root",
                )
            })?;
        let else_post_execution = arms[1]
            .execution
            .presentation
            .post_execution_tactics
            .suffix_since(&parent_execution.presentation.post_execution_tactics)
            .ok_or_else(|| {
                self.step_error(
                    "terminal else-arm finalization cursor does not descend from the split root",
                )
            })?;
        if !then_post_execution.is_empty() || !else_post_execution.is_empty() {
            let attribution = then_post_execution
                .first()
                .or_else(|| else_post_execution.first())
                .expect("a nonempty terminal cursor has one attributed operation");
            execution.presentation.defer_post_execution(
                attribution.tactic_index,
                attribution.source_index,
                if call_outcomes {
                    PostExecutionTactic::CallOutcomes {
                        returned_tactics: Arc::new(then_post_execution),
                        threw_tactics: Arc::new(else_post_execution),
                    }
                } else {
                    PostExecutionTactic::If {
                        condition: surface_condition.clone(),
                        disjunction: split_condition.is_cases(),
                        execution_route: terminal_route,
                        ensuring: None,
                        then_tactics: Arc::new(then_post_execution),
                        else_tactics: Arc::new(else_post_execution),
                    }
                },
                None,
            );
        }

        let mut facts = parent_facts.clone();
        let mut common_added_facts = Vec::new();
        let else_introduced: std::collections::BTreeSet<&Proposition> =
            arms[1].introduced_facts.iter().collect();
        for fact in &arms[0].introduced_facts {
            if else_introduced.contains(fact)
                && arms[0].facts.contains(fact)
                && arms[1].facts.contains(fact)
                && !facts.contains(fact)
            {
                facts = facts.with_kernel_checked_fact(fact.clone());
                common_added_facts.push(fact.clone());
                for surface in arms[0]
                    .execution
                    .presentation
                    .surface_propositions
                    .surfaces(fact)
                {
                    if arms[1]
                        .execution
                        .presentation
                        .surface_propositions
                        .surfaces(fact)
                        .any(|candidate| candidate == surface)
                    {
                        execution
                            .presentation
                            .surface_propositions
                            .record_lowering(surface, fact)?;
                    }
                }
            }
        }

        let step = if let Some(call) = call {
            ProofStep::CallOutcomes {
                payload_bindings: call.payload_bindings.clone(),
                returned_proof: Box::new(then_proof),
                threw_proof: Box::new(else_proof),
            }
        } else {
            split_condition.step(None, then_proof, else_proof)
        };
        Ok(CheckedExecutionJoinParts {
            trace_arm_paths,
            execution,
            facts,
            common_added_facts,
            step,
        })
    }

    /// The merge law for a checked two-arm execution join: verifies both
    /// arms reached the shared continuation with identical C states and
    /// matching condition polarity, re-applies each arm's introduction
    /// deltas on the parent context, and produces the continuation context
    /// plus the structured `Branch` step. Callers assemble the successor.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn merge_checked_execution_join(
        &self,
        parent_facts: &PureFactStore,
        parent_execution: &ExecutionProofState,
        statement_index: usize,
        continuation_index: usize,
        continuation_remaining: Option<Arc<ProgramStatement>>,
        execution_start_state: ExecutionState,
        checked_condition_split: CheckedBranchSplit,
        require_empty: bool,
        arms: [CheckedExecutionJoinArm<'_>; 2],
    ) -> Result<CheckedExecutionJoinParts, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        for (name, expected, arm) in [("then", true, &arms[0]), ("else", false, &arms[1])] {
            if require_empty && !arm.certificate.steps().is_empty() {
                return Err(self.step_error(format!(
                    "cannot use the empty execution join for a nonempty {name} arm"
                )));
            }
            if !arm.execution.core.frontier.is_at_region_boundary() {
                return Err(self.step_error(format!(
                    "{name} branch arm has not reached its shared continuation"
                )));
            }
            self.validate_execution_join_arm_deltas("join", name, expected, arm, parent_execution)?;
        }
        let then_state = &arms[0].execution.core.state;
        let else_state = &arms[1].execution.core.state;
        if **then_state != **else_state {
            return Err(self.step_error("execution `branch` arms reached different C states"));
        }
        let mut execution = parent_execution.clone();
        let joined_borrow_evidence = join_arm_borrow_evidence(
            parent_execution,
            [arms[0].execution, arms[1].execution],
            "checked execution join",
        )?;
        let [Some(then_theorem), Some(else_theorem)] =
            [arms[0].condition_theorem, arms[1].condition_theorem]
        else {
            return Err(self.step_error("checked C branch join lost one of its condition theorems"));
        };
        let joined_effect = execution
            .core
            .record_exhaustive_branch_join(
                checked_condition_split,
                parent_facts,
                [then_theorem, else_theorem],
                [arms[0].facts, arms[1].facts],
                &parent_execution.core,
                [&arms[0].execution.core, &arms[1].execution.core],
                context.function,
                context.arguments,
                [
                    arms[0].introduced_effect_facts(),
                    arms[1].introduced_effect_facts(),
                ],
            )
            .map_err(|message| {
                self.step_error(format!("checked C branch join rejected: {message}"))
            })?;
        execution.core.has_empty_execution_branch_leaf |= arms
            .iter()
            .any(|arm| arm.execution.core.has_empty_execution_branch_leaf);
        self.merge_branch_surface_facts(
            &mut execution,
            parent_execution,
            [arms[0].execution, arms[1].execution],
            true,
        )?;
        execution.core.state = (**then_state).clone().into();
        execution.core.borrow_evidence = joined_borrow_evidence;
        execution.presentation.recorded_states.insert(
            ProgramPointRef {
                region: CodeRegionRef::Region(statement_index),
                kind: ProgramPointKind::Exit,
            },
            (**then_state).clone(),
        );
        execution.core.frontier.execution_start_state = Some(execution_start_state);
        // The parent frontier continues around the joined state: its own
        // tail when it has one; otherwise control returns through the
        // parent's enclosing loop-iteration continuations, and an exhausted
        // bounded region rests at its typed boundary.
        match continuation_remaining {
            Some(remaining) => {
                execution.core.frontier.next_statement_index = continuation_index;
                execution.core.frontier.position = FrontierPosition::StatementEntry { remaining };
            }
            None => match resume_after_completed_region(&mut execution.core.frontier) {
                Some(remaining) => {
                    execution.core.frontier.position = FrontierPosition::StatementEntry {
                        remaining: remaining.into(),
                    };
                }
                None => {
                    if !finish_exhausted_region(&mut execution.core.frontier) {
                        return Err(self.step_error(
                            "execution `branch` reached the end of the function without a return",
                        ));
                    }
                }
            },
        }
        execution.core.has_structured_branch_history = true;
        execution.core.next_opaque_call = arms[0]
            .execution
            .core
            .next_opaque_call
            .max(arms[1].execution.core.next_opaque_call);
        // As above: a structural join keeps an arm's state and invents
        // nothing, so the successor continues from the higher arm counter
        // through the kernel's checked forward-only setter.
        advance_joined_kernel_variable_mark(&mut execution, &arms)
            .map_err(|message| self.step_error(message))?;
        append_execution_effect_facts(&mut execution.core.effect_facts, &joined_effect);
        migrate_arm_metadata(&mut execution, &arms, true);
        // The joined C arms discharge only their own split. Execution was
        // cloned from the parent, so retain its enclosing proof cases and
        // branch path for certificate reconstruction and diagnostics.
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        record_statement_program_state(
            &mut execution.presentation.recorded_states,
            context.function_block,
            statement_index,
            ProgramPointKind::Exit,
            (**then_state).clone(),
        );
        record_current_statement_entry(
            &execution.core.frontier,
            &mut execution.presentation.recorded_states,
            &execution.core.state,
            context.function_block,
            context.function,
            context.arguments,
            context.claim_label,
            context.tactic_index,
            "branch",
        )?;

        let mut facts = parent_facts.clone();
        let mut common_added_facts = Vec::new();
        let else_introduced: std::collections::BTreeSet<&Proposition> =
            arms[1].introduced_facts.iter().collect();
        for fact in &arms[0].introduced_facts {
            if else_introduced.contains(fact)
                && arms[0].facts.contains(fact)
                && arms[1].facts.contains(fact)
                && !facts.contains(fact)
            {
                facts = facts.with_kernel_checked_fact(fact.clone());
                common_added_facts.push(fact.clone());
                for surface in arms[0]
                    .execution
                    .presentation
                    .surface_propositions
                    .surfaces(fact)
                {
                    if arms[1]
                        .execution
                        .presentation
                        .surface_propositions
                        .surfaces(fact)
                        .any(|candidate| candidate == surface)
                    {
                        execution
                            .presentation
                            .surface_propositions
                            .record_lowering(surface, fact)?;
                    }
                }
            }
        }

        let [then_arm, else_arm] = arms;
        let step = ProofStep::Branch {
            ensuring: None,
            then_proof: Box::new(then_arm.certificate),
            else_proof: Box::new(else_arm.certificate),
        };
        Ok(CheckedExecutionJoinParts {
            trace_arm_paths: None,
            execution,
            facts,
            common_added_facts,
            step,
        })
    }

    /// Joins the two sibling execution frontier goals created by
    /// [`Proof::split_focused_execution_branch`] at their shared
    /// continuation. Both recorded arms must be open frontier goals that
    /// reached the continuation; the interleaved steps since the split
    /// marker are partitioned into per-arm certificates by recorded
    /// attribution, each arm's introduction deltas are recovered by suffix
    /// walks against the split-time bases, and the parent obligation
    /// resumes under its original id with the merged continuation context.
    pub(in crate::surface::proof) fn join_focused_execution_branch(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<Self, ClickError> {
        self.join_focused_execution_checked(record, false)
    }

    pub(super) fn join_focused_execution_checked(
        &self,
        record: &ExecutionSplit<'a>,
        require_empty: bool,
    ) -> Result<Self, ClickError> {
        let (ids, arms) = self.sibling_execution_arm_views(record)?;
        let parts = self.merge_checked_execution_join(
            &record.parent_facts,
            &record.parent_execution,
            record.statement_index,
            record.continuation_index,
            record.continuation_remaining.clone(),
            record.execution_start_state.clone(),
            match &record.checked_split {
                CheckedExecutionSplit::Branch(split) => split.clone(),
                CheckedExecutionSplit::CallOutcomes(_) => {
                    return Err(self.step_error("checked C branch join lost its branch witness"));
                }
            },
            require_empty,
            arms,
        )?;
        self.resume_parent_after_sibling_join(record, ids, parts)
    }

    /// Joins the two sibling execution frontier goals created by
    /// [`Proof::split_focused_execution_branch`] when both arms completed
    /// at function exit: distinct return outcomes remain as separate paths
    /// under a logical `If`, and the parent obligation resumes at function
    /// exit under its original id.
    pub(in crate::surface::proof) fn join_focused_execution_terminal(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<Self, ClickError> {
        let (ids, arms) = self.sibling_execution_arm_views(record)?;
        let parts = self.merge_terminal_execution_join(
            &record.parent_facts,
            &record.parent_execution,
            record.statement_index,
            record.execution_start_state.clone(),
            None,
            None,
            arms,
        )?;
        self.resume_parent_after_sibling_join(record, ids, parts)
    }

    /// Joins the returned and caught-throw descendants of one live call.
    /// Each arm certificate starts at its checked call successor.
    pub(in crate::surface::proof) fn join_focused_call_outcomes_terminal(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<Self, ClickError> {
        let [Some(returned_id), Some(threw_id)] = record.arm_branches else {
            return Err(self.step_error("call outcomes require returned and thrown arms"));
        };
        let [returned_steps, threw_steps] =
            self.partition_steps_since(&record.marker, record.split, [returned_id, threw_id])?;
        self.validate_checked_execution_split(record)?;
        let returned_view = self.sibling_execution_arm_view_from_bases(
            "returned",
            record.split,
            returned_id,
            returned_steps,
            record.base_facts[0].as_ref().expect("returned base facts"),
            &record.parent_facts,
            record.base_executions[0]
                .as_ref()
                .expect("returned base execution"),
            record.condition_theorems[0].as_ref(),
        )?;
        let threw_view = self.sibling_execution_arm_view_from_bases(
            "threw",
            record.split,
            threw_id,
            threw_steps,
            record.base_facts[1].as_ref().expect("threw base facts"),
            &record.parent_facts,
            record.base_executions[1]
                .as_ref()
                .expect("threw base execution"),
            record.condition_theorems[1].as_ref(),
        )?;
        let parts = self.merge_terminal_execution_join(
            &record.parent_facts,
            &record.parent_execution,
            record.statement_index,
            record.execution_start_state.clone(),
            None,
            record.call_outcomes.as_ref(),
            [returned_view, threw_view],
        )?;
        self.resume_parent_after_sibling_join(record, [returned_id, threw_id], parts)
    }

    /// Joins the two terminal arms of a proof-level execution `if`. Both arms
    /// retain the same checked C root; the join adds only the proof `if` and
    /// its arm bodies.
    pub(in crate::surface::proof) fn join_focused_execution_if_terminal(
        &self,
        record: &ExecutionProofCaseSplit<'a>,
    ) -> Result<Self, ClickError> {
        let [then_steps, else_steps] =
            self.partition_steps_since(&record.marker, record.split, record.arm_branches)?;
        let then_view = self.sibling_execution_arm_view_from_bases(
            "then",
            record.split,
            record.arm_branches[0],
            then_steps,
            &record.base_facts[0],
            &record.common_facts,
            &record.base_executions[0],
            None,
        )?;
        let else_view = self.sibling_execution_arm_view_from_bases(
            "else",
            record.split,
            record.arm_branches[1],
            else_steps,
            &record.base_facts[1],
            &record.common_facts,
            &record.base_executions[1],
            None,
        )?;
        let parts = self.merge_terminal_execution_join(
            &record.common_facts,
            &record.parent_execution,
            record.parent_execution.core.frontier.next_statement_index,
            record.execution_start_state.clone(),
            Some(record.case_condition.clone()),
            None,
            [then_view, else_view],
        )?;
        self.resume_parent_after_sibling_join_from_marker(
            &record.marker,
            record.split,
            record.arm_branches,
            parts,
        )
    }

    /// Rejoins the two arms of a proof-level execution `if` so the proof
    /// continues once, from one state, with the facts both arms established.
    ///
    /// `None` when the arms cannot be rejoined here: one of them reached
    /// function exit, they ended at different program points or in different
    /// states, or one proved a loop. The caller then keeps the cases separate.
    pub(in crate::surface::proof) fn try_join_focused_execution_if(
        &self,
        record: &ExecutionProofCaseSplit<'a>,
    ) -> Result<Option<Self>, ClickError> {
        let [then_steps, else_steps] =
            self.partition_steps_since(&record.marker, record.split, record.arm_branches)?;
        let then_view = self.sibling_execution_arm_view_from_bases(
            "then",
            record.split,
            record.arm_branches[0],
            then_steps,
            &record.base_facts[0],
            &record.common_facts,
            &record.base_executions[0],
            None,
        )?;
        let else_view = self.sibling_execution_arm_view_from_bases(
            "else",
            record.split,
            record.arm_branches[1],
            else_steps,
            &record.base_facts[1],
            &record.common_facts,
            &record.base_executions[1],
            None,
        )?;
        let Some(parts) = self.merge_case_execution_join(
            &record.common_facts,
            &record.parent_execution,
            record.case_condition.clone(),
            [then_view, else_view],
        )?
        else {
            return Ok(None);
        };
        self.resume_parent_after_sibling_join_from_marker(
            &record.marker,
            record.split,
            record.arm_branches,
            parts,
        )
        .map(Some)
    }

    /// The merge law for a logical two-arm join. The kernel checks the arms
    /// against the partition they entered, that they end at one program
    /// point in one state, and decides which facts survive. Arms that ran C
    /// ran the same statements from the same state, so the frontier, the
    /// state, and the effect facts are either arm's.
    fn merge_case_execution_join(
        &self,
        parent_facts: &PureFactStore,
        parent_execution: &ExecutionProofState,
        case_condition: ProofCaseCondition,
        arms: [CheckedExecutionJoinArm<'_>; 2],
    ) -> Result<Option<CheckedExecutionJoinParts>, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("an execution `if` retained a non-execution context")
        };
        if arms.iter().any(|arm| {
            arm.execution.core.frontier.is_at_function_exit()
                || !arm.introduced_derivations.is_empty()
                || !arm.introduced_loop_clauses.is_empty()
                || !arm.introduced_loop_rules.is_empty()
        }) {
            return Ok(None);
        }
        if !arms[0]
            .execution
            .core
            .frontier
            .at_same_program_point(&arms[1].execution.core.frontier)
            || *arms[0].execution.core.state != *arms[1].execution.core.state
            || arms[0].introduced_effect_facts() != arms[1].introduced_effect_facts()
        {
            return Ok(None);
        }
        let mut execution = parent_execution.clone();
        // What every arm established holds after the join. The kernel checks
        // exactly that of the facts it is handed.
        let mut facts = parent_facts.clone();
        let mut common_added_facts = Vec::new();
        for fact in &arms[0].introduced_facts {
            if !arms[1].facts.contains(fact) || facts.contains(fact) {
                continue;
            }
            facts = facts.with_kernel_checked_fact(fact.clone());
            common_added_facts.push(fact.clone());
            for surface in arms[0]
                .execution
                .presentation
                .surface_propositions
                .surfaces(fact)
            {
                if arms[1]
                    .execution
                    .presentation
                    .surface_propositions
                    .surfaces(fact)
                    .any(|candidate| candidate == surface)
                {
                    execution
                        .presentation
                        .surface_propositions
                        .record_lowering(surface, fact)?;
                }
            }
        }
        let Ok(changed_execution) = execution.core.record_proof_case_join(
            &parent_execution.core,
            &[
                (&arms[0].execution.core, arms[0].facts),
                (&arms[1].execution.core, arms[1].facts),
            ],
            context.function,
            context.arguments,
            &facts,
        ) else {
            return Ok(None);
        };
        if changed_execution {
            // The arms ran the same statements, so the points they recorded
            // on the way are common to both; a point only one arm named is
            // not carried.
            let Some(retained_states) = arms[0]
                .execution
                .presentation
                .recorded_states
                .common_descendant(
                    &arms[1].execution.presentation.recorded_states,
                    &parent_execution.presentation.recorded_states,
                )
            else {
                return Ok(None);
            };
            let Ok(borrow_evidence) = join_arm_borrow_evidence(
                parent_execution,
                [arms[0].execution, arms[1].execution],
                "proof `if` join",
            ) else {
                return Ok(None);
            };
            execution.presentation.recorded_states = retained_states;
            execution.core.borrow_evidence = borrow_evidence;
            execution.core.state = arms[0].execution.core.state.clone();
            execution.core.frontier = arms[0].execution.core.frontier.clone();
            execution.core.has_empty_execution_branch_leaf |= arms
                .iter()
                .any(|arm| arm.execution.core.has_empty_execution_branch_leaf);
            execution.core.has_structured_branch_history |= arms
                .iter()
                .any(|arm| arm.execution.core.has_structured_branch_history);
            append_execution_effect_facts(
                &mut execution.core.effect_facts,
                arms[0].introduced_effect_facts(),
            );
            execution.presentation.resource_unfolded =
                arms[0].execution.presentation.resource_unfolded
                    && arms[1].execution.presentation.resource_unfolded;
        }
        self.merge_branch_surface_facts(
            &mut execution,
            parent_execution,
            [arms[0].execution, arms[1].execution],
            false,
        )?;
        execution.core.next_opaque_call = arms[0]
            .execution
            .core
            .next_opaque_call
            .max(arms[1].execution.core.next_opaque_call);
        advance_joined_kernel_variable_mark(&mut execution, &arms)
            .map_err(|message| self.step_error(message))?;
        migrate_arm_metadata(&mut execution, &arms, true);

        let [then_arm, else_arm] = arms;
        Ok(Some(CheckedExecutionJoinParts {
            trace_arm_paths: None,
            execution,
            facts,
            common_added_facts,
            step: case_condition.step(None, then_arm.certificate, else_arm.certificate),
        }))
    }

    /// Reduces the two sibling arms of an in-`Proof` execution split to the
    /// shared per-arm join view: both recorded goals must be open execution
    /// frontiers, the steps since the split marker partition by recorded
    /// attribution into per-arm body certificates, and each arm's
    /// introduction deltas are recovered by suffix walks against the
    /// recorded split-time bases.
    pub(super) fn sibling_execution_arm_views<'v>(
        &'v self,
        record: &'v ExecutionSplit<'a>,
    ) -> Result<([BranchId; 2], [CheckedExecutionJoinArm<'v>; 2]), ClickError> {
        let [Some(then_id), Some(else_id)] = record.arm_branches else {
            return Err(self.step_error(
                "an execution `branch` with one feasible arm is a decided path, not a join",
            ));
        };
        let [then_steps, else_steps] =
            self.partition_steps_since(&record.marker, record.split, [then_id, else_id])?;
        let then_view = self.sibling_execution_arm_view(record, "then", 0, then_id, then_steps)?;
        let else_view = self.sibling_execution_arm_view(record, "else", 1, else_id, else_steps)?;
        Ok(([then_id, else_id], [then_view, else_view]))
    }

    /// Reduces one sibling arm of an in-`Proof` execution split to the
    /// shared per-arm join view: the recorded goal must be an open
    /// execution frontier, the partitioned steps become its body
    /// certificate, and its introduction deltas are recovered by suffix
    /// walks against the recorded split-time bases.
    pub(super) fn sibling_execution_arm_view<'v>(
        &'v self,
        record: &'v ExecutionSplit<'a>,
        name: &str,
        arm_index: usize,
        id: BranchId,
        steps: Vec<ProofStep>,
    ) -> Result<CheckedExecutionJoinArm<'v>, ClickError> {
        self.validate_checked_execution_split(record)?;
        let base_facts = record.base_facts[arm_index]
            .as_ref()
            .expect("a recorded arm id has a recorded fact base");
        let base_execution = record.base_executions[arm_index]
            .as_ref()
            .expect("a recorded arm id has a recorded execution base");
        let condition_theorem = record.condition_theorems[arm_index]
            .as_ref()
            .expect("a recorded arm id has a recorded condition theorem");
        self.sibling_execution_arm_view_from_bases(
            name,
            record.split,
            id,
            steps,
            base_facts,
            &record.parent_facts,
            base_execution,
            Some(condition_theorem),
        )
    }

    fn validate_checked_execution_split(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<(), ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Err(self.step_error("checked C branch split lost its execution context"));
        };
        let arm_theorems = [
            record.condition_theorems[0].as_ref(),
            record.condition_theorems[1].as_ref(),
        ];
        let arm_facts = [record.base_facts[0].as_ref(), record.base_facts[1].as_ref()];
        match &record.checked_split {
            CheckedExecutionSplit::Branch(split) => {
                let (_, current_state, statement, _) =
                    next_top_level_statement_from_frontier_position(
                        record.parent_execution.view(),
                        &record.parent_execution.core.state,
                        context.function,
                        context.arguments,
                        context.claim_label,
                        context.tactic_index,
                        "branch join",
                    )?;
                let ProgramStatement::If { condition, .. } = statement else {
                    return Err(self.step_error("checked C branch split no longer names a C `if`"));
                };
                if !split.validates_exhaustive_join(
                    &current_state,
                    &condition,
                    &record.parent_facts,
                    arm_theorems,
                    arm_facts,
                ) {
                    return Err(self.step_error(
                        "checked C branch split does not exhaust its recorded condition paths",
                    ));
                }
            }
            CheckedExecutionSplit::CallOutcomes(split) => {
                if !split.validates(
                    &record.split_state,
                    &record.split_statement,
                    &record.parent_facts,
                    arm_theorems[0].ok_or_else(|| {
                        self.step_error("call-outcome split lost its returned theorem")
                    })?,
                    arm_theorems[1].ok_or_else(|| {
                        self.step_error("call-outcome split lost its thrown theorem")
                    })?,
                ) {
                    return Err(self.step_error(
                        "checked call-outcome split no longer matches its call frontier",
                    ));
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn sibling_execution_arm_view_from_bases<'v>(
        &'v self,
        name: &str,
        split: SplitId,
        id: BranchId,
        steps: Vec<ProofStep>,
        ancestry_facts: &'v PureFactStore,
        delta_facts: &'v PureFactStore,
        delta_execution: &'v ExecutionProofState,
        condition_theorem: Option<&'v Theorem>,
    ) -> Result<CheckedExecutionJoinArm<'v>, ClickError> {
        let Some(branch) = self.state().open_branches().get(id) else {
            return Err(self.step_error(format!(
                "cannot join `branch`: the {name} arm is not an open execution frontier"
            )));
        };
        if !matches!(branch.obligation, Obligation::Frontier(_)) {
            return Err(self.step_error(format!(
                "cannot join `branch`: the {name} arm is not an open execution frontier"
            )));
        }
        let execution = branch.state.execution.as_deref().ok_or_else(|| {
            self.step_error(format!("{name} branch arm lost its execution state"))
        })?;
        // Fact introductions are measured against the PARENT facts, not the
        // arm's split-time base: the container seeded each arm's record with
        // the prepared introduction set, so an arm's path facts count as
        // introduced and flow into its retained outcome paths. The check
        // stores below instead diff against the arm base, matching the
        // container's empty per-arm records. The base ancestry check keeps
        // the arm honest about deriving from this exact split.
        if branch
            .state
            .facts
            .introduced_since(ancestry_facts)
            .is_none()
        {
            return Err(self.step_error(format!(
                "cannot join `branch`: the {name} arm facts do not descend from split {:?}",
                split
            )));
        }
        let introduced_facts = branch
            .state
            .facts
            .introduced_since(delta_facts)
            .ok_or_else(|| self.step_error(format!(
                "cannot join `branch`: the {name} arm fact delta does not descend from split {:?}", split
            )))?;
        // The arm's effects extend the split's by construction: the arm
        // forked that stream and only appends to it. What it appended is
        // taken without comparing the shared prefix, and only when read.
        if execution.core.effect_facts.len() < delta_execution.core.effect_facts.len() {
            return Err(self.step_error(format!(
                "cannot join `branch`: the {name} arm effect facts do not descend from split {:?}",
                split
            )));
        }
        let introduced_derivations = execution
            .core
            .function_entry_derivations
            .introduced_since(&delta_execution.core.function_entry_derivations)
            .ok_or_else(|| self.step_error(format!(
                "cannot join `branch`: the {name} arm derivations do not descend from split {:?}", split
            )))?;

        let introduced_loop_clauses = execution
            .presentation
            .frontier_loop_clauses
            .suffix_since(&delta_execution.presentation.frontier_loop_clauses)
            .ok_or_else(|| self.step_error(format!(
                "cannot join `branch`: the {name} arm loop clauses do not descend from split {:?}", split
            )))?
            .to_vec();
        let introduced_loop_rules = execution
            .core
            .frontier_loop_rules
            .suffix_since(&delta_execution.core.frontier_loop_rules)
            .ok_or_else(|| self.step_error(format!(
                "cannot join `branch`: the {name} arm loop rules do not descend from split {:?}", split
            )))?
            .to_vec();
        Ok(CheckedExecutionJoinArm {
            branch_id: id,
            certificate: ProofCertificate::from_steps(steps)?,
            facts: &branch.state.facts,
            execution,
            condition_theorem,
            introduced_facts,
            effect_base: &delta_execution.core.effect_facts,
            introduced_effect_facts: std::cell::OnceCell::new(),
            introduced_derivations,
            introduced_loop_clauses,
            introduced_loop_rules,
        })
    }

    /// Finishes an in-`Proof` execution split for which the kernel
    /// certified exactly one feasible arm. This is path retention, not a
    /// join: the sole sibling's evolved context becomes the continuation
    /// while a logical `If` records the checked source condition and an
    /// empty contradictory arm. The parent obligation resumes under its
    /// original id — unlike the container form, which keeps the arm's id —
    /// because the sibling form splices over the split region and enclosing
    /// attribution must keep addressing the parent.
    pub(in crate::surface::proof) fn finish_focused_execution_decided(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<Self, ClickError> {
        let (take_then, arm_index, id) = match record.arm_branches {
            [Some(id), None] => (true, 0usize, id),
            [None, Some(id)] => (false, 1, id),
            _ => {
                return Err(self.step_error(
                    "a decided execution branch requires exactly one kernel-feasible arm",
                ));
            }
        };
        // Both partition slots name the sole arm: every step recorded since
        // the marker must be attributed to it.
        let [mut steps, trailing] =
            self.partition_steps_since(&record.marker, record.split, [id, id])?;
        steps.extend(trailing);
        let name = if take_then { "then" } else { "else" };
        let view = self.sibling_execution_arm_view(record, name, arm_index, id, steps)?;
        let step = self.merge_decided_execution_path(
            &record.parent_execution,
            record.statement_index,
            take_then,
            &view,
        )?;
        let mut execution = view.execution.clone();
        self.install_parent_frontier_after_decided(&mut execution, record)?;
        execution.presentation.branch_path =
            record.parent_execution.presentation.branch_path.clone();
        execution.core.has_empty_execution_branch_leaf = true;
        let parts = CheckedExecutionJoinParts {
            trace_arm_paths: None,
            execution,
            facts: view.facts.clone(),
            common_added_facts: view.introduced_facts.clone(),
            step,
        };
        self.resume_parent_after_sibling_join(record, [id, id], parts)
    }

    /// Consumes both sibling arm goals and resumes the parent obligation
    /// under its original id with the merged continuation context, splicing
    /// the structured join step over the split region so step attribution
    /// stays correct for enclosing splits.
    pub(super) fn resume_parent_after_sibling_join(
        &self,
        record: &ExecutionSplit<'a>,
        ids: [BranchId; 2],
        parts: CheckedExecutionJoinParts,
    ) -> Result<Self, ClickError> {
        self.resume_parent_after_sibling_join_from_marker(&record.marker, record.split, ids, parts)
    }

    pub(super) fn resume_parent_after_sibling_join_from_marker(
        &self,
        marker: &ProofCheckpoint<'a>,
        split: SplitId,
        ids: [BranchId; 2],
        parts: CheckedExecutionJoinParts,
    ) -> Result<Self, ClickError> {
        let parent_goal = marker.node.focused_branch;
        let parent_node = marker.node.parent.clone().ok_or_else(|| {
            self.step_error("cannot join `branch`: the split marker lost its root")
        })?;
        let trace_arm_paths = parts.trace_arm_paths;
        let trace_added_facts =
            crate::surface::proof_trace::enabled_for(self.claim_label()).then(|| {
                (
                    parts
                        .common_added_facts
                        .iter()
                        .filter(|fact| crate::surface::proof_trace::visible_checked_fact(fact))
                        .take(8)
                        .cloned()
                        .collect::<Vec<_>>(),
                    parts
                        .common_added_facts
                        .iter()
                        .filter(|fact| crate::surface::proof_trace::visible_checked_fact(fact))
                        .count()
                        .saturating_sub(8),
                )
            });
        let state = self
            .state
            .publish_reserved_checked_frontier_join(
                split,
                ids,
                parent_goal,
                parts.facts,
                parts.execution,
                parts.common_added_facts.clone(),
                parts.common_added_facts,
            )
            .map_err(|_| self.step_error("cannot join `branch`: invalid branch lineage"))?;
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::step_child(&parent_node, parent_goal, Arc::new(parts.step)),
        };
        if crate::surface::proof_trace::enabled_for(self.claim_label()) {
            let (trace_added_facts, more_facts) =
                trace_added_facts.expect("trace facts retained when enabled");
            let facts = trace_added_facts
                .into_iter()
                .map(|fact| successor.checked_trace_fact(fact))
                .collect();
            crate::surface::proof_trace::record_join(
                crate::surface::proof_trace::trace_node_key(&successor.node),
                crate::surface::proof_trace::TraceJoin {
                    marker: Arc::as_ptr(&marker.node) as usize,
                    arms: [
                        trace_arm_lineage(&self.node, &marker.node, ids[0]),
                        trace_arm_lineage(&self.node, &marker.node, ids[1]),
                    ],
                    facts,
                    more_facts,
                    continuation_arm: None,
                    arm_paths: trace_arm_paths,
                    _retained: Box::new(self.node.clone()),
                },
            );
        }
        Ok(successor)
    }

    /// Focuses one recorded sibling arm and installs that arm's split-time
    /// path facts as the proof's delta. The container gave each arm proof
    /// its own `added_facts`; with siblings sharing one proof, the cursor
    /// move re-presents the delta that created the now-focused branch obligation
    /// so smart premise selection sees the same candidates.
    pub(in crate::surface::proof) fn focus_split_arm(
        &self,
        record: &ExecutionSplit<'a>,
        take_then: bool,
    ) -> Result<Self, ClickError> {
        let arm_index = usize::from(!take_then);
        let Some(id) = record.arm_branches[arm_index] else {
            return Err(self.step_error(format!(
                "cannot focus the infeasible {} execution arm",
                if take_then { "then" } else { "else" }
            )));
        };
        let path_facts = record.path_facts[arm_index]
            .clone()
            .expect("a recorded arm id has recorded path facts");
        let state = self
            .state
            .focus_open_branch_with_fact_deltas(id, path_facts.clone(), path_facts)
            .map_err(|error| match error {
                ProofFocusError::NotOpen => {
                    self.step_error(format!("goal {id:?} is not open in this proof"))
                }
            })?;
        Ok(self.with_kernel_state(state))
    }

    pub(in crate::surface::proof) fn focus_call_outcome_arm(
        &self,
        record: &ExecutionSplit<'a>,
        returned: bool,
        parent: &Self,
    ) -> Result<Self, ClickError> {
        let focused = self.focus_split_arm(record, returned)?;
        let call = record.call_outcomes.as_ref().expect("checked call split");
        let arm = usize::from(!returned);
        let bindings = &parent.state.locals().values;
        let Some(name) = &call.payload_bindings[arm] else {
            return Ok(focused.with_surface_local_scope(bindings));
        };
        let value = call.payloads[arm]
            .clone()
            .expect("binding checked at split");
        Ok(
            focused.with_surface_local_scope(&focused.scope_call_payload(
                Some(bindings),
                name,
                value,
            )),
        )
    }

    pub(in crate::surface::proof) fn leave_call_outcome_arm(&self, parent: &Self) -> Self {
        self.with_surface_local_scope(&parent.state.locals().values)
    }

    /// Focuses one proof-level execution case. No C transition is repeated;
    /// the recorded polarity is re-presented only as the focused branch operation's
    /// local delta.
    pub(in crate::surface::proof) fn focus_execution_if_arm(
        &self,
        record: &ExecutionProofCaseSplit<'a>,
        take_then: bool,
    ) -> Result<Self, ClickError> {
        let arm_index = usize::from(!take_then);
        let focused_branch = self.focus_branch(record.arm_branches[arm_index])?;
        let path_facts = record.path_facts[arm_index].clone();
        // The arm starts in the split's lexical scope, not in what a sibling
        // arm left bound; choice variables stay fresh across both.
        let mut locals = record.parent_locals.clone();
        locals.next_choice_variable = locals
            .next_choice_variable
            .max(focused_branch.state.locals().next_choice_variable);
        Ok(focused_branch.with_kernel_state(
            focused_branch
                .state
                .with_locals(locals)
                .with_fact_deltas(path_facts.clone(), path_facts),
        ))
    }

    /// Runs the narrow statement selector on this focused branch frontier until it
    /// reaches function exit. A nested C `if` uses an in-`Proof`
    /// split whose arms are driven by an explicit continuation stack; any other
    /// structural frontier is a search miss.
    #[cfg(test)]
    pub(in crate::surface::proof) fn try_focused_execute_to_exit(
        &self,
    ) -> Result<Option<Self>, ClickError> {
        crate::kernel::search::ProofSearch::try_focused_execute_to_exit_within(
            self,
            Vec::new(),
            &mut BTreeSet::new(),
            &mut 0,
            None,
            None,
        )
    }

    /// Charges one statement step of the implicit tail against its fixed
    /// step budget. A loop the context decides is walked one iteration at a
    /// time, so a loop that never exits must stop here, naming the statement
    /// it stands at, rather than run until the work limit. `splits` is how
    /// many C branches this implicit tail has split at; each arm runs to function
    /// exit, so sequential branches multiply its paths, and the refusal names
    /// the explicit join that keeps them linear.
    pub(in crate::surface::proof) fn charge_execute_step(
        &self,
        steps: &mut usize,
        splits: usize,
    ) -> Result<(), ClickError> {
        let limit = super::super::cursor_execution::BOUNDED_EXECUTE_STEP_LIMIT;
        let split_limit = super::super::cursor_execution::BOUNDED_EXECUTE_SPLIT_LIMIT;
        if splits > split_limit {
            let statement = self
                .current_statement_index()?
                .map_or_else(String::new, |index| format!(" at region({index})"));
            return Err(self.step_error(format!(
                "the implicit tail split at more than {split_limit} C branches{statement}; it runs each arm of a branch to function exit, so sequential branches multiply its paths. Join the arms of each branch where it occurs: `branch ensuring {{ ... }} {{ true => {{ ... }} false => {{ ... }} }}` at a C `if` (`click docs branch`), or a proof `if <condition> ensuring {{ ... }} then {{ ... }} else {{ ... }}` at a condition inside a statement, such as `?:` (`click docs if`)"
            )));
        }
        if *steps == limit {
            let statement = self
                .current_statement_index()?
                .map_or_else(String::new, |index| format!(" at region({index})"));
            let branches = if splits == 0 {
                String::new()
            } else {
                format!(
                    " after splitting at {splits} C branches; it runs each arm of a branch to function exit, so sequential branches multiply its paths. Join the arms of each branch where it occurs: `branch ensuring {{ ... }} {{ true => {{ ... }} false => {{ ... }} }}` at a C `if` (`click docs branch`), or a proof `if <condition> ensuring {{ ... }} then {{ ... }} else {{ ... }}` at a condition inside a statement, such as `?:` (`click docs if`)"
                )
            };
            return Err(self.step_error(format!(
                "execution exhausted its {limit}-step budget{statement}{branches}"
            )));
        }
        *steps += 1;
        Ok(())
    }

    /// Splits the proof on `condition` and runs each case to function exit,
    /// then joins the two terminal cases. `enclosing` is the chain of bounded
    /// arms the split runs inside; each case escapes all of them.
    #[cfg(test)]
    fn try_focused_execute_cases_to_exit(
        &self,
        condition: SyntaxProposition,
        enclosing: &[&ExecutionSplit<'a>],
        retried_requirements: &mut BTreeSet<PropositionIdentityKey>,
        steps: &mut usize,
    ) -> Result<Option<Self>, ClickError> {
        let (mut advanced, record) = self.prepare_focused_execute_cases(condition)?;
        for take_then in [true, false] {
            let Some(next) =
                crate::kernel::search::ProofSearch::try_focused_execute_to_exit_within(
                    &(advanced.focus_execution_if_arm(&record, take_then)?),
                    enclosing.to_vec(),
                    retried_requirements,
                    steps,
                    None,
                    None,
                )?
            else {
                return Ok(None);
            };
            advanced = next;
        }
        retried_requirements.clear();
        advanced
            .join_focused_execution_if_terminal(&record)
            .map(Some)
    }

    fn prepare_focused_execute_cases(
        &self,
        condition: SyntaxProposition,
    ) -> Result<(Self, ExecutionProofCaseSplit<'a>), ClickError> {
        // This selector will also surround deferred path-dependent closers
        // after return. Read it where the case was checked, rather than from
        // a compiler temporary or a parameter's later value at function exit.
        let mut proof = self.clone();
        let execution = proof.execution().expect("execute cases retain a frontier");
        let ProofContext::Execution(context) = proof.context.as_ref() else {
            unreachable!("execute cases retain an execution context")
        };
        let point = ProgramPointRef {
            region: CodeRegionRef::Region(execution.core.frontier.next_statement_index),
            kind: ProgramPointKind::Entry,
        };
        let frontier = execution.core.frontier.clone();
        let state = execution.core.state.clone();
        let (recorded, result) = proof.clone().edit_execution_presentation(|presentation| {
            record_current_statement_entry(
                &frontier,
                &mut presentation.recorded_states,
                &state,
                context.function_block,
                context.function,
                context.arguments,
                context.claim_label,
                context.tactic_index,
                "execute cases",
            )
        })?;
        result?;
        proof = recorded;
        let anchored =
            super::super::cursor_execution::surface_frozen_at_program_point(&condition, &point)?;
        let original = proof.lower_surface_proposition(&condition, "execute case condition")?;
        let frozen =
            proof.lower_surface_proposition(&anchored, "anchored execute case condition")?;
        // A synthesized source selector can lower to a condition the case
        // already knows without selecting the kernel statement's successors.
        // Splitting that condition again makes no progress and can exhaust
        // the native stack before the execution work budget is reached.
        let opposite = proof.lower_surface_proposition(
            &SyntaxProposition::Not(Box::new(condition.clone())),
            "execute case negation",
        )?;
        if proof.facts().contains(&original) || proof.facts().contains(&opposite) {
            return Err(proof.step_error(
                "the implicit tail cannot advance after selecting this path condition; use explicit cases and `step()` to expose the remaining obligation",
            ));
        }
        if original != frozen {
            return Err(
                proof.step_error("anchored execute case condition changed its checked meaning")
            );
        }
        proof.split_focused_execution_if(anchored)
    }

    /// Validates and applies one already-expanded logical execution arm.
    ///
    /// Terminal and decided branches render one structural branch-entry
    /// `step()` (two for an empty C arm). The split already performed
    /// those transitions, so this checks the exact Surface operations against
    /// the C branch and applies only the remaining body steps to the focused branch
    /// sibling. No certificate is constructed or interpreted.
    pub(in crate::surface::proof) fn checked_expanded_execution_arm_entry_steps(
        &self,
        record: &ExecutionSplit<'a>,
        take_then: bool,
        surface_condition: Option<&SyntaxProposition>,
    ) -> Result<Vec<ProofStep>, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        let (_, current_state, statement, _) = next_top_level_statement_from_frontier_position(
            record.parent_execution.view(),
            &record.parent_execution.core.state,
            context.function,
            context.arguments,
            context.claim_label,
            context.tactic_index,
            "expanded execution branch",
        )?;
        let ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } = statement
        else {
            return Err(self.step_error("expanded execution branch root is not a C `if`"));
        };
        if let Some(surface_condition) = surface_condition {
            let entry = ProgramPointRef {
                region: CodeRegionRef::Region(record.statement_index),
                kind: ProgramPointKind::Entry,
            };
            let checked = surface_program_condition(
                &condition,
                &current_state,
                Some(&record.parent_execution.presentation.recorded_states),
            )?;
            if !super::same_branch_condition(
                surface_condition,
                &surface_at_program_point(&checked, &entry)?,
            ) && !(context.constants.source_layout.has_call_captures()
                && super::same_branch_condition(
                    surface_condition,
                    &surface_at_program_point(
                        &surface_program_condition(&condition, &current_state, None)?,
                        &entry,
                    )?,
                ))
            {
                return Err(self.step_error(
                    "expanded execution branch condition does not match the checked C branch",
                ));
            }
        }
        let source_arm = if take_then {
            then_branch.as_ref()
        } else {
            else_branch.as_ref()
        };
        let entry_steps = 1 + usize::from(matches!(source_arm, ProgramStatement::Skip));
        let mut expected = vec![ProofStep::Step];
        expected.resize_with(entry_steps, || ProofStep::Step);
        Ok(expected)
    }

    pub(in crate::surface::proof) fn focus_expanded_execution_arm_entry(
        &self,
        record: &ExecutionSplit<'a>,
        take_then: bool,
        surface_condition: &SyntaxProposition,
        steps: &[ProofStep],
    ) -> Result<Option<(Self, usize)>, ClickError> {
        let expected = self.checked_expanded_execution_arm_entry_steps(
            record,
            take_then,
            Some(surface_condition),
        )?;
        let entry_steps = expected.len();
        if record.arm_id(take_then).is_none() {
            // A common extracted surface tree may retain the checked entry
            // prefix for an arm that earlier path facts make unreachable on
            // this particular outcome. Validate that prefix exactly before
            // declining to apply the remaining, structurally classified
            // syntax: there is no successor Proof on which it could act.
            if !steps.is_empty() && !arm_entry_steps_match(steps, &expected) {
                return Err(self.step_error(format!(
                    "expanded execution infeasible {} arm does not begin with its {entry_steps} checked branch-entry step(s)",
                    if take_then { "then" } else { "else" },
                )));
            }
            return Ok(None);
        }
        if !arm_entry_steps_match(steps, &expected) {
            return Err(self.step_error(format!(
                "expanded execution {} arm does not begin with its {entry_steps} checked branch-entry step(s)",
                if take_then { "then" } else { "else" },
            )));
        }
        Ok(Some((
            self.focus_split_arm(record, take_then)?,
            entry_steps,
        )))
    }

    /// Whether the next C operation at the focused frontier has path cases a
    /// C `branch` cannot represent: a plain statement (whose cases a planner
    /// `if` can only select by their facts), or a C `if` whose condition
    /// reaches one truth value along several checked paths. A C `if` that
    /// a branch can represent carries its checked condition split, so the
    /// branch does not evaluate the condition again.
    fn execution_frontier_cases(&self) -> Result<FrontierCases, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Ok(FrontierCases::Branch(None));
        };
        let Some(execution) = self.execution() else {
            return Ok(FrontierCases::Branch(None));
        };
        if matches!(
            execution.core.frontier.position,
            FrontierPosition::FunctionExit { .. } | FrontierPosition::RegionBoundary
        ) {
            return Ok(FrontierCases::Branch(None));
        }
        let Ok((_, current_state, statement, remaining)) =
            next_top_level_statement_from_frontier_position(
                execution.view(),
                &execution.core.state,
                context.function,
                context.arguments,
                context.claim_label,
                context.tactic_index,
                "planned case split",
            )
        else {
            return Ok(FrontierCases::Branch(None));
        };
        let ProgramStatement::If { .. } = &statement else {
            return Ok(FrontierCases::PathCases);
        };
        let (checked_split, transitions) = certified_proof_condition_split(
            &current_state,
            self.facts(),
            &statement,
            remaining.as_ref(),
            &format!(
                "`{}` tactic {}: planned case split",
                context.claim_label, context.tactic_index
            ),
            Some(context.parsed_function),
        )?;
        let path_cases = [true, false].into_iter().any(|value| {
            transitions
                .iter()
                .filter(|transition| transition.is_true == value)
                .count()
                > 1
        });
        Ok(if path_cases {
            FrontierCases::PathCases
        } else {
            FrontierCases::Branch(Some((checked_split, transitions)))
        })
    }

    fn execution_frontier_is_switch(&self) -> Result<bool, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Ok(false);
        };
        let execution = self
            .execution()
            .ok_or_else(|| self.step_error("execution-frontier proof lost its semantic state"))?;
        let statement = match &execution.core.frontier.position {
            FrontierPosition::FunctionEntry => context.function.body().clone(),
            FrontierPosition::StatementEntry { remaining } => remaining.as_ref().clone(),
            FrontierPosition::FunctionExit { .. } | FrontierPosition::RegionBoundary => {
                return Ok(false);
            }
        };
        Ok(
            super::super::cursor_execution::split_next_source_operation(&statement)
                .is_ok_and(|(statement, _)| matches!(statement, ProgramStatement::Switch { .. })),
        )
    }

    /// Restores the parent frontier around a decided arm that rests at its
    /// typed region boundary. The parent's own remaining tail continues it;
    /// with no tail, control returns through the parent's loop-iteration
    /// continuations, and an exhausted bounded parent rests at its own
    /// boundary. A terminal decided arm keeps its function exit.
    fn install_parent_frontier_after_decided(
        &self,
        execution: &mut ExecutionProofState,
        record: &ExecutionSplit<'a>,
    ) -> Result<(), ClickError> {
        // The decided path is the parent's frontier from here on, whether the
        // sole arm ended at its typed boundary or returned: a function-exit
        // frontier reached inside an arm belongs to the enclosing region, so
        // source-ordered outcome tactics see it as the function's exit.
        execution.core.frontier.region = record.parent_execution.core.frontier.region;
        if !execution.core.frontier.is_at_region_boundary() {
            return Ok(());
        }
        execution.core.frontier.continuations =
            record.parent_execution.core.frontier.continuations.clone();
        execution.core.frontier.next_statement_index = record.continuation_index;
        match record.continuation_remaining.clone() {
            Some(remaining) => {
                execution.core.frontier.position = FrontierPosition::StatementEntry { remaining };
            }
            None => match resume_after_completed_region(&mut execution.core.frontier) {
                Some(remaining) => {
                    execution.core.frontier.position = FrontierPosition::StatementEntry {
                        remaining: remaining.into(),
                    };
                }
                None => {
                    if !finish_exhausted_region(&mut execution.core.frontier) {
                        return Err(self.step_error(
                            "decided `branch` reached the end of the function without a return",
                        ));
                    }
                }
            },
        }
        // The continuation's first statement is entered here, as a step
        // onto it would enter it, so its entry point is recorded the same
        // way. An expanded branch that follows names that point in its
        // condition.
        let ProofContext::Execution(context) = self.context.as_ref() else {
            unreachable!("execution branch retained a non-execution context")
        };
        record_current_statement_entry(
            &execution.core.frontier,
            &mut execution.presentation.recorded_states,
            &execution.core.state,
            context.function_block,
            context.function,
            context.arguments,
            context.claim_label,
            context.tactic_index,
            "branch",
        )?;
        Ok(())
    }

    /// The terminal-execution escape from a bounded arm: a smart or
    /// execute-to-exit operation at the arm's typed boundary continues
    /// privately into the parent's continuation, exactly as the container
    /// form allowed, using only the split record's checked continuation
    /// data. Checked statement transitions stay refused at the boundary,
    /// so only terminal execution can pass it.
    pub(in crate::surface::proof) fn continue_arm_into_parent_frontier(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<Self, ClickError> {
        let Some(execution) = self.execution() else {
            return Ok(self.clone());
        };
        if !execution.core.frontier.is_at_region_boundary() {
            return Ok(self.clone());
        }
        let mut execution = execution.clone();
        self.install_parent_frontier_after_decided(&mut execution, record)?;
        let state = self
            .state
            .publish_checked_frontier_transition(
                self.facts().clone(),
                execution,
                Vec::new(),
                Vec::new(),
            )
            .map_err(|error| self.execution_update_error("continue branch arm", error))?;
        Ok(Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: self.node.clone(),
        })
    }

    /// Preserves the original empty-arm entry point for callers that require
    /// the sibling branch region to contain no body steps.
    pub(in crate::surface::proof) fn join_focused_execution_empty(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<Self, ClickError> {
        self.join_focused_execution_checked(record, true)
    }

    /// True when the split recorded two feasible arms and both sibling
    /// goals completed at function exit.
    /// Checks a `branch ensuring` interface on this arm's frontier: every
    /// fact is lowered here and must be available or proved by the context.
    /// A resource item is not checked this way (`Ok(false)`).
    pub(in crate::surface::proof) fn interface_facts_established(
        &self,
        assertions: &[ProofAssertion],
    ) -> Result<bool, ClickError> {
        for assertion in assertions {
            let ProofAssertion::Fact(surface) = assertion else {
                return Ok(false);
            };
            let fact = self.lower_surface_proposition(surface, "`branch ensuring` fact")?;
            if !crate::kernel::proof::checked_branch_fact_is_available(self.facts(), &fact) {
                return Err(self.step_error(format!(
                    "`branch ensuring` did not establish fact `{}`",
                    describe_click_proposition(surface)
                )));
            }
        }
        Ok(true)
    }

    /// Whether one arm of the split reached function exit.
    pub(in crate::surface::proof) fn arm_at_function_exit(
        &self,
        record: &ExecutionSplit<'a>,
        take_then: bool,
    ) -> bool {
        record.arm_id(take_then).is_some_and(|id| {
            self.state()
                .open_branches()
                .get(id)
                .and_then(|branch| branch.state.execution.as_deref())
                .is_some_and(|execution| execution.core.frontier.is_at_function_exit())
        })
    }

    /// How one arm of this split left a loop body, if it did.
    ///
    /// A `branch` joins its arms at the `if`'s continuation. An arm that
    /// left the loop through `break`, or reached the back edge through
    /// `continue`, never arrives there, so there is nothing to join and the
    /// caller refuses instead of merging two paths that go to different
    /// places.
    pub(in crate::surface::proof) fn arm_loop_control(
        &self,
        record: &ExecutionSplit<'a>,
        take_then: bool,
    ) -> LoopControlExit {
        record
            .arm_id(take_then)
            .and_then(|id| {
                self.state()
                    .open_branches()
                    .get(id)
                    .and_then(|branch| branch.state.execution.as_deref())
                    .map(|execution| execution.core.frontier.loop_control)
            })
            .unwrap_or_default()
    }

    pub(in crate::surface::proof) fn split_arms_at_function_exit(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> bool {
        record.sole_feasible_arm().is_none()
            && record.arm_branches.iter().flatten().all(|id| {
                self.state()
                    .open_branches()
                    .get(*id)
                    .and_then(|branch| branch.state.execution.as_deref())
                    .is_some_and(|execution| execution.core.frontier.is_at_function_exit())
            })
    }

    /// Selects the structural join for an advanced in-`Proof` execution
    /// split, mirroring the container's join dispatch: an explicit
    /// interface joins (or decides) through it, a sole feasible arm is
    /// decided path retention, two returned arms join terminally, and a
    /// nonterminal region joins at the shared continuation.
    pub(in crate::surface::proof) fn join_focused_execution_split(
        &self,
        record: &ExecutionSplit<'a>,
        empty: bool,
        ensuring: Option<Vec<ProofAssertion>>,
    ) -> Result<Self, ClickError> {
        if let Some(assertions) = ensuring {
            self.join_focused_execution_interface(record, assertions)
        } else if record.sole_feasible_arm().is_some() {
            self.finish_focused_execution_decided(record)
        } else if self.split_arms_at_function_exit(record) {
            self.join_focused_execution_terminal(record)
        } else if empty {
            self.join_focused_execution_empty(record)
        } else if self.split_arms_end_apart(record)? {
            // Arms that end in different states join keeping what both
            // agree on: the join an interface makes, with nothing stated.
            // `ensuring { ... }` is what a proof adds to say more.
            self.join_focused_execution_interface(record, Vec::new())
        } else {
            self.join_focused_execution_branch(record)
        }
    }

    /// Whether both arms of a C branch reached its continuation in
    /// different states, where a join that can abstract them is available.
    /// Costs the arms' own steps, which the join then partitions again.
    pub(in crate::surface::proof) fn split_arms_end_apart(
        &self,
        record: &ExecutionSplit<'a>,
    ) -> Result<bool, ClickError> {
        if record.sole_feasible_arm().is_some()
            || self.split_arms_at_function_exit(record)
            || !record.supports_interface_branch()
        {
            return Ok(false);
        }
        let (_, arms) = self.sibling_execution_arm_views(record)?;
        Ok(*arms[0].execution.core.state != *arms[1].execution.core.state)
    }

    pub(in crate::surface::proof) fn split_focused_execution_branch(
        &self,
    ) -> Result<(Self, ExecutionSplit<'a>), ClickError> {
        self.split_focused_execution_branch_with(None)
    }

    fn split_focused_execution_branch_with(
        &self,
        split: Option<ConditionSplit>,
    ) -> Result<(Self, ExecutionSplit<'a>), ClickError> {
        let _timing = crate::instrumentation::OperationTiming::new("", "", "C branch split");
        let prepared = self.prepare_execution_branch(split)?;
        let Some(Obligation::Frontier(_)) = self.focused_obligation() else {
            return Err(self.step_error("`branch` requires an open execution frontier"));
        };
        let branch_state = &self.focused_branch().expect("focused branch exists").state;

        let parent_facts = branch_state.facts.clone();
        let parent_execution = branch_state
            .execution
            .clone()
            .expect("the preparation requires an execution frontier");
        let mut condition_theorems: [Option<Theorem>; 2] = [None, None];
        let mut base_facts: [Option<PureFactStore>; 2] = [None, None];
        let mut base_executions: [Option<Arc<ExecutionProofState>>; 2] = [None, None];
        let mut path_facts: [Option<Vec<Proposition>>; 2] = [None, None];
        let mut arms = [None, None];
        for (arm_index, prepared_arm) in prepared.arms.into_iter().enumerate() {
            let Some(prepared_arm) = prepared_arm else {
                continue;
            };
            condition_theorems[arm_index] = Some(prepared_arm.condition_theorem);
            base_facts[arm_index] = Some(prepared_arm.facts.clone());
            path_facts[arm_index] = Some(prepared_arm.path_facts);
            let execution = Arc::new(prepared_arm.execution);
            base_executions[arm_index] = Some(execution.clone());
            arms[arm_index] = Some((prepared_arm.facts, execution));
        }
        let (state, split, arm_ids) = self
            .state
            .publish_checked_partial_frontier_split(arms, path_facts.clone())
            .map_err(|error| self.execution_update_error("`branch`", error))?;
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::marker(
                &self.node,
                self.focused_branch_id(),
                arm_ids.iter().flatten().copied().collect(),
            ),
        };
        successor.record_trace_program_branch(&successor.node, arm_ids, &path_facts);
        let record = Arc::new(ExecutionSplitData {
            marker: successor.checkpoint(),
            split,
            arm_branches: arm_ids,
            condition_theorems,
            call_outcomes: None,
            checked_split: CheckedExecutionSplit::Branch(prepared.checked_condition_split),
            base_facts,
            base_executions,
            path_facts,
            parent_facts,
            parent_execution: parent_execution.clone(),
            statement_index: prepared.statement_index,
            continuation_index: prepared.continuation_index,
            continuation_remaining: prepared.continuation_remaining,
            execution_start_state: prepared.execution_start_state,
            split_state: (*parent_execution.core.state).clone(),
            split_statement: ProgramStatement::Skip,
        });
        Ok((successor, record))
    }

    /// Opens a live caught-throw call into returned and handler-entry proof
    /// siblings. The call is evaluated once. Each descendant records one of
    /// those already-certified transitions; no descendant re-evaluates the
    /// call.
    pub(in crate::surface::proof) fn split_focused_call_outcomes(
        &self,
        payload_bindings: [Option<String>; 2],
    ) -> Result<Option<(Self, ExecutionSplit<'a>)>, ClickError> {
        let ProofContext::Execution(context) = self.context.as_ref() else {
            return Ok(None);
        };
        let Some(parent_execution) = self.execution().cloned() else {
            return Ok(None);
        };
        // The call runs in the whole proof context, as a `step()` does: the
        // list holds only what the call and the handler entry add, and each
        // arm is the proof's facts with those, not a copy of every fact.
        let root_facts = self.facts().clone();
        let fact_context = root_facts.assumptions().clone();
        let available_facts = PureFactList::default();
        let Some(prepared) = crate::surface::proof::cursor_execution::prepare_call_outcome_split(
            &parent_execution,
            context,
            &available_facts,
            Some(&fact_context),
            "outcomes",
        )?
        else {
            return Ok(None);
        };
        let normal_index = prepared
            .transitions
            .iter()
            .position(|transition| matches!(transition.outcome, StatementOutcome::Normal(_)))
            .expect("prepared call split has a normal transition");
        let throw_index = prepared
            .transitions
            .iter()
            .position(|transition| matches!(transition.outcome, StatementOutcome::Throw { .. }))
            .expect("prepared call split has a throw transition");
        let normal = &prepared.transitions[normal_index];
        let thrown = &prepared.transitions[throw_index];
        let StatementOutcome::Normal(returned_state) = &normal.outcome else {
            unreachable!("selected the normal edge");
        };
        let StatementOutcome::Throw { value, .. } = &thrown.outcome else {
            unreachable!("selected the exceptional edge");
        };
        let payloads = [
            crate::surface::proof::cursor_execution::checked_returned_call_value(
                &prepared.statement,
                returned_state,
            ),
            Some(value.clone()),
        ];
        for (binding, payload) in payload_bindings.iter().zip(&payloads) {
            if let Some(name) = binding
                && payload.is_none()
            {
                return Err(self.step_error(format!(
                    "`outcomes` cannot bind `{name}`: this call edge has no bindable payload"
                )));
            }
        }
        let mut returned_execution = prepared.execution.clone();
        let mut returned_available_facts = available_facts.clone();
        let mut returned_introduced_facts = Vec::new();
        crate::surface::proof::cursor_execution::apply_prepared_call_outcome_transition(
            &mut returned_execution,
            context,
            &mut returned_available_facts,
            &mut returned_introduced_facts,
            &prepared,
            normal,
            Some(&fact_context),
        )?;
        let mut threw_execution = prepared.execution.clone();
        let mut threw_available_facts = available_facts.clone();
        let mut threw_introduced_facts = Vec::new();
        crate::surface::proof::cursor_execution::apply_prepared_call_outcome_transition(
            &mut threw_execution,
            context,
            &mut threw_available_facts,
            &mut threw_introduced_facts,
            &prepared,
            thrown,
            Some(&fact_context),
        )?;
        let facts_descending_from_root = |facts: &PureFactList| {
            facts.iter().fold(root_facts.clone(), |current, fact| {
                if current.contains(fact) {
                    current
                } else {
                    current.with_kernel_checked_fact(fact.clone())
                }
            })
        };
        let returned_facts = facts_descending_from_root(&returned_available_facts);
        let threw_facts = facts_descending_from_root(&threw_available_facts);
        let returned_execution = Arc::new(returned_execution);
        let threw_execution = Arc::new(threw_execution);
        let arms = [
            Some((returned_facts.clone(), returned_execution.clone())),
            Some((threw_facts.clone(), threw_execution.clone())),
        ];
        let path_facts = [
            Some(normal.path_facts.clone()),
            Some(thrown.path_facts.clone()),
        ];
        let (state, split, arm_ids) = self
            .state
            .publish_checked_partial_frontier_split(arms, path_facts.clone())
            .map_err(|error| self.execution_update_error("`outcomes`", error))?;
        let successor = Self {
            site: self.site.clone(),
            context: self.context.clone(),
            state,
            node: ProofNode::marker(
                &self.node,
                self.focused_branch_id(),
                arm_ids.iter().flatten().copied().collect(),
            ),
        };
        let checked_split = CheckedCallOutcomeSplit::from_certified_transitions(
            prepared.current_state.clone(),
            prepared.statement.clone(),
            &root_facts,
            &normal.theorem,
            &normal.outcome,
            &normal.path_facts,
            &normal.obligations,
            &thrown.theorem,
            &thrown.outcome,
            &thrown.path_facts,
            &thrown.obligations,
        )
        .map_err(|_| {
            self.step_error("`outcomes` could not certify the returned/threw call split")
        })?;
        let record = Arc::new(ExecutionSplitData {
            marker: successor.checkpoint(),
            split,
            arm_branches: arm_ids,
            condition_theorems: [Some(normal.theorem.clone()), Some(thrown.theorem.clone())],
            checked_split: CheckedExecutionSplit::CallOutcomes(checked_split),
            call_outcomes: Some(CallOutcomeSplitPresentation {
                payload_bindings,
                payloads,
            }),
            base_facts: [Some(returned_facts), Some(threw_facts)],
            base_executions: [Some(returned_execution), Some(threw_execution)],
            path_facts,
            parent_facts: root_facts,
            parent_execution: Arc::new(parent_execution),
            statement_index: prepared.statement_index,
            continuation_index: prepared.statement_index,
            continuation_remaining: None,
            execution_start_state: prepared.execution_start_state,
            split_state: prepared.current_state,
            split_statement: prepared.statement,
        });
        Ok(Some((successor, record)))
    }
}

/// Whether an arm's leading steps are its checked branch-entry steps.
fn arm_entry_steps_match(steps: &[ProofStep], expected: &[ProofStep]) -> bool {
    steps.len() >= expected.len()
        && steps
            .iter()
            .zip(expected)
            .all(|(actual, expected)| actual == expected)
}

/// Continues a joined execution from the higher of its arms' fresh-variable
/// counters, through the kernel's forward-only setter.
///
/// Both arms forked from this execution, so neither counter is below the
/// successor's and the move always succeeds; the setter is what says so
/// rather than a comment. A join that invents identities of its own does not
/// use this -- the kernel installs the abstraction's own mark there.
fn advance_joined_kernel_variable_mark(
    execution: &mut ExecutionProofState,
    arms: &[CheckedExecutionJoinArm<'_>; 2],
) -> Result<(), String> {
    let mark = arms[0]
        .execution
        .core
        .kernel_variable_mark()
        .max(arms[1].execution.core.kernel_variable_mark());
    execution
        .core
        .advance_kernel_variable_mark(mark)
        .map_err(|message| format!("branch join: {message}"))
}

/// Applies the shared metadata policy for a two-arm join. Entry
/// prerequisites and derivation theorems are self-contained checked
/// obligations, so either arm may contribute them. An unfold marker is a
/// frontier-local planning hint and becomes common only when both arms
/// introduced it. Presentation clauses are deduplicated by code region;
/// every checked loop rule is retained so a ranked branch cannot mask an
/// unranked sibling's termination obligation.
fn migrate_arm_metadata(
    execution: &mut ExecutionProofState,
    arms: &[CheckedExecutionJoinArm<'_>; 2],
    _retain_common_unfolds: bool,
) {
    for arm in arms {
        for theorem in &arm.introduced_derivations {
            execution
                .core
                .function_entry_derivations
                .insert(theorem.clone());
        }
    }

    for arm in arms {
        // Clauses describe source presentation and may share a C loop across
        // proof branches. Rules are checked path evidence: retain every rule,
        // including unranked siblings and nested rules with no separate clause.
        for rule in &arm.introduced_loop_rules {
            execution.core.frontier_loop_rules.push(rule.clone());
        }
        for clause in &arm.introduced_loop_clauses {
            if execution
                .presentation
                .frontier_loop_clauses
                .iter()
                .any(|existing: &StructuralClause| existing.region() == clause.region())
            {
                continue;
            }
            execution
                .presentation
                .frontier_loop_clauses
                .push(clause.clone());
        }
    }
}

#[cfg(test)]
mod progress_tests {
    use super::*;
    use crate::surface::tests::raw_machine_comparison;
    fn indexed_fact(index: u32) -> Proposition {
        Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &OldMachineTerm::Variable(Variable(0)),
                &OldMachineTerm::constant(index),
            ),
            true,
        )
    }

    #[test]
    fn rejected_interface_reports_the_exact_kernel_goal() {
        let file =
            crate::surface::parse("int32 identity(int32 x) { ensures result == x; }").unwrap();
        let parsed = syntax::parse_function("int32 identity(int32 x) { return x; }").unwrap();
        let function = parsed.to_kernel_function();
        let arguments = [ProgramExpression::Value(ProgramValue::Int32(
            OldMachineTerm::Variable(Variable(71_000)),
        ))];
        let functions = ExecutionEnvironment::new();
        let resources = ResourceEnvironment::new(&[]);
        let predicates = PredicateEnvironment::new(&[]);
        let click_functions = ClickFunctionEnvironment::new(&[]);
        let theorems = TheoremEnvironment::new(&[]);
        let proof = Proof::for_execution_frontier(
            "identity.contract",
            0,
            ExecutionProofState::at_entry(
                ExecutionState::new(),
                ExecutionFrontier::default(),
                RecordedStates::new(),
                SurfacePropositionMap::default(),
                PersistentSequence::default(),
            ),
            vec![],
            ExecutionProofConstants::default(),
            &file.function_blocks()[0],
            &function,
            &parsed,
            &arguments,
            &functions,
            &resources,
            SpecDefinitions::new(&predicates, &click_functions),
            &theorems,
        );
        let written = SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("x".into())),
            operator: ComparisonOperator::LessThan,
            right: SyntaxTerm::ProgramExpression(ProgramExpression::Value(int32(10))),
        };
        let assertions = [
            ProofAssertion::Fact(SyntaxProposition::Comparison {
                left: SyntaxTerm::ProgramExpression(ProgramExpression::Value(int32(0))),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::ProgramExpression(ProgramExpression::Value(int32(0))),
            }),
            ProofAssertion::Fact(written),
        ];
        let comparison = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &OldMachineTerm::Variable(Variable(71_000)),
                &OldMachineTerm::constant(10),
            ),
            true,
        );
        let read = Proposition::MemoryReadDefined {
            point: Default::default(),
            at: None,
            memory: SymbolicMemory::new(),
            pointer: Address::symbolic(Variable(71_001)),
            value_type: ProgramType::Int32,
        };
        for arm in [0, 1, 2] {
            for (goal, side_condition, expected, expected_trace) in [
                (comparison.clone(), false, "goal: x < 10", "goal: x < 10"),
                (
                    read.clone(),
                    true,
                    "goal: defined(",
                    "goal: defined-read(state#1, value#1)",
                ),
            ] {
                let error = proof.interface_join_error(
                    "an interface fact is not retained at the abstract successor",
                    &assertions,
                    true,
                    ParameterBinding::new(parsed.parameters(), &arguments),
                    Some(crate::kernel::proof::UnestablishedInterfaceGoal {
                        fact: 1,
                        arm,
                        goal: goal.clone(),
                        side_condition,
                    }),
                );
                let report = error.concise_report();
                assert!(report.contains("interface fact `x < 10`"), "{report}");
                assert!(report.contains(expected), "{report}");
                assert_eq!(
                    error
                        .diagnostic()
                        .unwrap()
                        .state
                        .as_ref()
                        .unwrap()
                        .failed_requirement()
                        .unwrap()
                        .1,
                    &goal,
                    "the report must retain the exact checked proposition",
                );
                let trace =
                    crate::surface::with_proof_trace("identity", || error.trace_context_report())
                        .expect("retained diagnostic context");
                assert!(trace.contains(expected_trace), "{trace}");
                assert_eq!(
                    trace
                        .lines()
                        .filter(|line| line.starts_with("goal:"))
                        .count(),
                    1,
                    "{trace}"
                );
                if side_condition {
                    assert!(trace.contains("state#1 = initial empty memory"), "{trace}");
                }
            }
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn execute_refuses_to_split_an_already_selected_path_condition() {
        let click_file = crate::surface::parse(
            r#"
            int32 identity(int32 x) {
                ensures result == x;
            } by {
                close();
            }
        "#,
        )
        .expect("test contract should parse");
        let function_block = &click_file.function_blocks()[0];
        let predicate_environment = PredicateEnvironment::new(&[]);
        let click_function_environment =
            ClickFunctionEnvironment::new(click_file.click_function_definitions());
        let theorem_environment = TheoremEnvironment::new(click_file.theorem_definitions());
        let resource_environment = ResourceEnvironment::new(click_file.resource_definitions());
        let parsed_function = syntax::parse_function(
            "int32 identity(int32 x) { int32 copied; copied = x; return copied; }",
        )
        .expect("test C function should parse");
        let function = parsed_function.to_kernel_function();
        let arguments = vec![ProgramExpression::Value(ProgramValue::Int32(
            OldMachineTerm::Variable(Variable(71_000)),
        ))];
        let function_environment = ExecutionEnvironment::new();
        let condition = SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                ("x".to_string()).into(),
            )),
            operator: ComparisonOperator::GreaterEqual,
            right: SyntaxTerm::ProgramExpression(ProgramExpression::Value(int32(0))),
        };

        for size in [8_u32, 32, 128] {
            let root = Proof::for_execution_frontier(
                "execution proof if scaling",
                0,
                ExecutionProofState::at_entry(
                    ExecutionState::new(),
                    ExecutionFrontier::default(),
                    RecordedStates::new(),
                    SurfacePropositionMap::default(),
                    PersistentSequence::default(),
                ),
                (0..size).map(indexed_fact).collect::<Vec<_>>(),
                ExecutionProofConstants {
                    source_layout: SourceExecutionLayout::new(parsed_function.body()),
                    ..ExecutionProofConstants::default()
                },
                function_block,
                &function,
                &parsed_function,
                &arguments,
                &function_environment,
                &resource_environment,
                SpecDefinitions::new(&predicate_environment, &click_function_environment),
                &theorem_environment,
            )
            .driver()
            .apply_step(ProofStep::Step)
            .expect("the declaration prefix should execute before the proof split");

            let (split, record) = root.split_focused_execution_if(condition.clone()).unwrap();
            for take_then in [true, false] {
                let focused = split.focus_execution_if_arm(&record, take_then).unwrap();
                let mut steps = 0;
                let error = focused
                    .try_focused_execute_cases_to_exit(
                        condition.clone(),
                        &[],
                        &mut BTreeSet::new(),
                        &mut steps,
                    )
                    .err()
                    .expect("a selected condition must not recurse into another identical split");
                assert!(
                    error
                        .message()
                        .contains("cannot advance after selecting this path condition"),
                    "{error}"
                );
                assert_eq!(steps, 0, "refusal must precede recursive execution");
            }
            let mut steps = 0;
            assert!(
                root.try_focused_execute_cases_to_exit(
                    condition.clone(),
                    &[],
                    &mut BTreeSet::new(),
                    &mut steps,
                )
                .unwrap()
                .is_some(),
                "an undecided condition must still execute both cases"
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!(
        "../../../scaling_tests/surface/proof/proof_object/execution_joins/deep_execute_tests.rs"
    );
    mod call_outcome_split {
        include!(
            "../../../scaling_tests/surface/proof/proof_object/execution_joins/call_outcome_split_tests.rs"
        );
    }
}

/// Where `step_until` stops: the entry of a statement region, in
/// executable preorder, or function exit. Either way it never splits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::surface::proof) enum StepUntilTarget {
    Region(usize),
    FunctionExit,
}

/// `step_until` never splits. Its refusal at a branch the facts do not
/// decide, on the way to function exit, names the split to write there.
fn step_until_refusal(
    proof: &Proof<'_>,
    target: StepUntilTarget,
    error: ClickError,
) -> Result<ClickError, ClickError> {
    if target == StepUntilTarget::FunctionExit
        && (proof.is_at_call_outcomes_frontier()? || proof.is_at_execution_branch()?)
    {
        return Ok(proof.step_error(format!(
            "`step_until(function.exit)` stopped at a C branch the facts do not decide; it \
             never splits. Split there with `branch` at the C `if` (`click docs branch`), or \
             with a proof `if <condition> {{ ... }} else {{ ... }}` (`click docs if`), and \
             step each arm\n{}",
            error.raw_summary()
        )));
    }
    Ok(error)
}

mod search;

#[path = "../driver/joins.rs"]
mod driver;

/// Carries the store-search misses each arm recorded after the split root,
/// so a refusal after the join still names the store that dropped a cell it
/// reads. Diagnostic presentation only, output-sized in the arms' suffixes;
/// an arm that does not descend from the root contributes none.
fn merge_branch_store_separation_misses(
    execution: &mut ExecutionProofState,
    parent: &ExecutionProofState,
    arms: [&ExecutionProofState; 2],
) {
    for arm in arms {
        let Some(introduced) = arm
            .presentation
            .store_separation_misses
            .suffix_since(&parent.presentation.store_separation_misses)
        else {
            continue;
        };
        for miss in introduced {
            if execution.presentation.store_separation_misses.len()
                >= crate::surface::proof::smart_closures::MAX_RECORDED_STORE_SEPARATION_MISSES
            {
                return;
            }
            execution.presentation.store_separation_misses.push(miss);
        }
    }
}
