use super::*;
use crate::surface::proof::driver::OutcomeSplitFailure;

#[cfg(test)]
thread_local! {
    /// The deepest region depth the structural driver entered, for the
    /// depth-accounting regression tests.
    static DEEPEST_REGION_DEPTH: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Why a checked driver declined a proof. A decline is not a refusal of any
/// claim: the caller tries the next driver, and when none checks the proof
/// the terminal diagnostic is chosen by the most specific reason returned.
/// The variants are ordered from least to most specific.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(in crate::surface::proof) enum Decline {
    /// The driver does not check this proof shape.
    Shape,
    /// The structural driver reached this tactic, named with its execution
    /// index, and could not place what its arms or continuation hold there.
    Unplaced {
        tactic: &'static str,
        index: usize,
    },
    /// A C branch arm completed a loop-rule path instead of falling through.
    LoopArmTransfer,
    /// The arm that continues past a split, a `branch` or a proof `if` whose
    /// other arm returned, ran out of tactics before the function exits, so
    /// the diagnostic says the path was left open.
    ShortOfExit,
    /// The proof nests execution regions past
    /// `MAX_CHECKED_EXECUTION_REGION_DEPTH`, so the diagnostic names that
    /// bound instead of calling the shape unimplemented.
    RegionDepth,
    /// A written call split was reached after execution finished.
    OutcomesAfterExit,
    /// A terminal model match has a written continuation.
    TerminalMatchContinuation(usize),
    /// A terminal proposition split has a written continuation.
    TerminalIfContinuation(usize),
    TerminalCasesContinuation(usize),
}

/// A driver's result: the checked value, a typed decline, or a terminal
/// error.
pub(in crate::surface::proof) type Driven<T> = Result<Result<T, Decline>, ClickError>;

/// Unwraps a [`Driven`] value inside a driver, returning its decline or error
/// to the caller unchanged.
macro_rules! driven {
    ($expression:expr) => {
        match $expression? {
            Ok(value) => value,
            Err(decline) => return Ok(Err(decline)),
        }
    };
}

/// Declines the current shape.
fn decline<T>() -> Driven<T> {
    Ok(Err(Decline::Shape))
}

/// Declines the shape the structural driver reached at `tactic`.
fn decline_unplaced<T>(tactic: &'static str, index: usize) -> Driven<T> {
    Ok(Err(Decline::Unplaced { tactic, index }))
}

/// Declines because a continuing arm stopped short of the function exit.
fn decline_short_of_exit<T>() -> Driven<T> {
    Ok(Err(Decline::ShortOfExit))
}

/// Declines because the proof nests regions past the checked bound.
fn decline_region_depth<T>() -> Driven<T> {
    Ok(Err(Decline::RegionDepth))
}

/// Whether a tactic only relates facts and resources at the frontier where it
/// stands, without running C. These tactics can establish falsehood before
/// an arm closes.
fn bridges_without_executing(tactic: &ProofTactic) -> bool {
    matches!(
        tactic,
        ProofTactic::Have(_)
            | ProofTactic::UnfoldResource(_)
            | ProofTactic::DestroyResource(_)
            | ProofTactic::UnfoldWitnesses { .. }
            | ProofTactic::Reveal(_)
            | ProofTactic::ObserveResource(_)
            | ProofTactic::Instantiate { .. }
            | ProofTactic::ApplyFact(_)
            | ProofTactic::ApplyFactUsing { .. }
            | ProofTactic::ObserveSubject(_)
            | ProofTactic::ApplyTheorem(_)
            | ProofTactic::PlannedStep(_)
            | ProofTactic::UserTactic(_)
    )
}

/// A post-execution split whose written condition does not lower at the
/// function exit, reported at that split rather than at the step before it.
fn unlowered_condition(
    proof: &Proof<'_>,
    source_index: usize,
    tactic: &'static str,
    reason: &str,
) -> ClickError {
    proof.at_source_tactic(source_index).attach_step_diagnostic(
        ClickError::new(format!(
            "post-execution case split could not lower its condition: {reason}"
        ))
        .with_failed_tactic(tactic)
        .with_proof_refusal(ProofRefusal::Tactic),
    )
}

/// The refusal for a proof `if` after execution whose condition is open on
/// some outcome path while tactics follow it: its arms do not rejoin, so
/// what follows would be checked once per arm.
fn post_execution_if_forks_the_proof() -> ClickError {
    ClickError::new(
        "the arms of this proof `if` after execution do not rejoin: its condition is not decided on every outcome path, so the tactics written after the `if` would be checked once per arm. Move those tactics into the arms",
    ).with_failed_tactic("if").with_proof_refusal(ProofRefusal::Tactic)
}

/// Whether nothing is written after a split: the script ends there, or only
/// the implicit closer follows it, which each forked path runs as its own.
fn ends_after_split(continuation: &InternalProofNode) -> bool {
    match continuation {
        InternalProofNode::Done => true,
        InternalProofNode::Linear {
            tactics,
            continuation,
        } => {
            matches!(tactics.as_slice(), [only] if matches!(only.tactic, ProofTactic::ImplicitSolve))
                && matches!(continuation.as_ref(), InternalProofNode::Done)
        }
        _ => false,
    }
}

fn ends_maintenance_after_split(mut continuation: &InternalProofNode) -> bool {
    while let InternalProofNode::Linear { tactics, continuation: rest } = continuation
        && tactics.iter().all(|indexed| matches!(
            &indexed.tactic,
            ProofTactic::Synthetic(operation) if matches!(operation.as_ref(), ProofTactic::FoldResource(_))
        ))
    {
        continuation = rest;
    }
    ends_after_split(continuation)
}

/// A fact interface on an unchanged return state is a single proposition
/// proof by cases. The continuation stays on the incoming outcome and the
/// checked arm fact deltas supply additional common facts.
pub(in crate::surface::proof) fn return_interface_facts(
    assertions: &[ProofAssertion],
) -> SyntaxProposition {
    assertions
        .iter()
        .filter_map(|assertion| match assertion {
            ProofAssertion::Fact(fact) => Some(fact.clone()),
            ProofAssertion::Resource(_) => None,
        })
        .reduce(|left, right| SyntaxProposition::And(Box::new(left), Box::new(right)))
        .unwrap_or_else(|| crate::surface::bool_truth(crate::surface::bool_literal(true)))
}

fn return_interface_resource_check(assertions: &[ProofAssertion]) -> Option<PostExecutionTactic> {
    let resources: Vec<_> = assertions
        .iter()
        .filter(|assertion| matches!(assertion, ProofAssertion::Resource(_)))
        .cloned()
        .collect();
    (!resources.is_empty()).then(|| PostExecutionTactic::Ensuring(Arc::from(resources)))
}

fn push_deferred_return_interface(
    deferred: &mut Vec<DeferredPostExecutionTactic>,
    index: usize,
    source_index: usize,
    join: PostExecutionTactic,
    assertions: &[ProofAssertion],
    bindings: &DeferredValueBindings,
) {
    deferred.push(DeferredPostExecutionTactic {
        lexical_bindings: None,
        reads_deferred_binding: join.reads_deferred_binding(bindings),
        tactic_index: index,
        source_index,
        tactic: join,
    });
    if let Some(check) = return_interface_resource_check(assertions) {
        deferred.push(DeferredPostExecutionTactic {
            lexical_bindings: None,
            reads_deferred_binding: false,
            tactic_index: index,
            source_index: usize::MAX,
            tactic: check,
        });
    }
}

fn defer_return_interface_join<'a>(
    proof: &Proof<'a>,
    index: usize,
    source_index: usize,
    join: PostExecutionTactic,
    assertions: &[ProofAssertion],
    capture: Option<&mut ExpansionCapture>,
) -> Result<Proof<'a>, ClickError> {
    let proof = proof.defer_post_execution_source_tactic(index, source_index, join, capture)?;
    // Only proposition proofs ran in the arms. Every arm has the same
    // returned resource state, so check its interface once in the successor.
    if let Some(check) = return_interface_resource_check(assertions) {
        return proof.defer_post_execution_source_tactic(index, usize::MAX, check, None);
    }
    Ok(proof)
}

// Translate the logical structure into the common proposition runner at
// the outcome's fixed state. The runner checks each arm and publishes the
// intersection of its live arms' checked facts. Outcome-state operations
// and bare arms that work on the contract's goals stay with the cursor.
fn return_proposition_script(
    mut body: &InternalProofNode,
    explicit: bool,
) -> Option<Vec<ProofTactic>> {
    let mut script = Vec::new();
    loop {
        body = match body {
            InternalProofNode::Done => return Some(script),
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                for step in tactics {
                    if !SourceContext::admits_return_arm_step(&step.tactic, explicit) {
                        return None;
                    }
                    script.push(step.tactic.clone());
                }
                continuation
            }
            InternalProofNode::If {
                condition,
                ensuring,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                let ensuring = return_fact_assertions(ensuring.as_deref())?;
                script.push(ProofTactic::If(ProofIf {
                    condition: condition.clone(),
                    ensuring: ensuring.map(<[_]>::to_vec),
                    then_tactics: return_proposition_script(then_branch, ensuring.is_some())?,
                    else_tactics: return_proposition_script(else_branch, ensuring.is_some())?,
                }));
                continuation
            }
            InternalProofNode::Cases {
                disjunction,
                ensuring,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                let ensuring = return_fact_assertions(ensuring.as_deref())?;
                script.push(ProofTactic::Cases(ProofCases::from_binary_with_ensuring(
                    disjunction,
                    ensuring.map(<[_]>::to_vec),
                    return_proposition_script(then_branch, ensuring.is_some())?,
                    return_proposition_script(else_branch, ensuring.is_some())?,
                )));
                continuation
            }
            InternalProofNode::Match {
                proof_match,
                arms,
                continuation,
                ..
            } => {
                let ensuring = return_fact_assertions(proof_match.ensuring.as_deref())?;
                let arms = proof_match
                    .arms
                    .iter()
                    .zip(arms)
                    .map(|(arm, body)| {
                        Some(crate::surface::ProofInductionArm {
                            type_name: arm.type_name.clone(),
                            variant: arm.variant.clone(),
                            bindings: arm.bindings.clone(),
                            tactics: return_proposition_script(body, ensuring.is_some())?,
                        })
                    })
                    .collect::<Option<_>>()?;
                script.push(ProofTactic::Match(Arc::new(ProofMatch {
                    scrutinee: proof_match.scrutinee.clone(),
                    ensuring: ensuring.map(<[_]>::to_vec),
                    arms,
                })));
                continuation
            }
            _ => return None,
        };
    }
}

fn return_fact_assertions(
    assertions: Option<&[ProofAssertion]>,
) -> Option<Option<&[ProofAssertion]>> {
    if assertions.is_some_and(|assertions| {
        assertions
            .iter()
            .any(|assertion| matches!(assertion, ProofAssertion::Resource(_)))
    }) {
        return None;
    }
    Some(assertions)
}

fn preservation_join_prefix(body: &InternalProofNode) -> bool {
    if let Some(tactics) = linear_execution_tactics(body) {
        return tactics.iter().all(|step| {
            SourceContext::ExecutionFrontier.admits(&step.tactic)
                && !matches!(step.tactic, ProofTactic::Loop(_) | ProofTactic::Finish)
        });
    }
    preservation_fact_join_prefix(body)
}

/// A nested logical proof can rejoin without crossing a loop edge when all
/// its tactics stay at the current frontier. Nested bodies that run C use
/// the preservation driver, which retains individual break and continue leaves.
fn preservation_fact_join_prefix(mut body: &InternalProofNode) -> bool {
    loop {
        body = match body {
            InternalProofNode::Done => return true,
            InternalProofNode::Linear {
                tactics,
                continuation,
            } if tactics
                .iter()
                .all(|step| bridges_without_executing(&step.tactic)) =>
            {
                continuation
            }
            InternalProofNode::If {
                then_branch,
                else_branch,
                continuation,
                ..
            }
            | InternalProofNode::Cases {
                then_branch,
                else_branch,
                continuation,
                ..
            } if preservation_fact_join_prefix(then_branch)
                && preservation_fact_join_prefix(else_branch) =>
            {
                continuation
            }
            InternalProofNode::Match {
                arms, continuation, ..
            } if arms.iter().all(preservation_fact_join_prefix) => continuation,
            _ => return false,
        };
    }
}

fn return_fact_interface_arm(body: &InternalProofNode, explicit: bool) -> Option<Vec<ProofTactic>> {
    let mut body = return_proposition_script(body, explicit)?;
    body.push(ProofTactic::CloseByFact);
    Some(body)
}

fn return_if_fact_join(
    condition: &SyntaxProposition,
    ensuring: Option<&[ProofAssertion]>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
) -> Option<PostExecutionTactic> {
    let assertions = ensuring.unwrap_or_default();
    let proposition = return_interface_facts(assertions);
    let split = ProofTactic::If(ProofIf {
        condition: condition.clone(),
        ensuring: None,
        then_tactics: return_fact_interface_arm(then_branch, ensuring.is_some())?,
        else_tactics: return_fact_interface_arm(else_branch, ensuring.is_some())?,
    });
    Some(PostExecutionTactic::ReturnJoin {
        have: ProofHave {
            proposition,
            proof: SourceProof::Script(vec![split]),
        },
        assertions: Arc::from(assertions),
    })
}

fn return_cases_fact_arm(body: &InternalProofNode, explicit: bool) -> Option<Vec<ProofTactic>> {
    if let InternalProofNode::Cases {
        disjunction,
        source_index,
        then_branch,
        else_branch,
        continuation,
        ..
    } = body
        && *source_index >= crate::surface::proof::SYNTHETIC_CASES_SOURCE_INDEX_BASE
        && linear_execution_tactics(continuation).is_some_and(|tactics| tactics.is_empty())
    {
        return Some(vec![ProofTactic::Cases(ProofCases::from_binary(
            disjunction,
            return_cases_fact_arm(then_branch, explicit)?,
            return_cases_fact_arm(else_branch, explicit)?,
        ))]);
    }
    return_fact_interface_arm(body, explicit)
}

fn cases_ensuring_after_exit_error() -> ClickError {
    ClickError::new(
        "after function exit, the arms of `cases ensuring` must prove facts over the shared returned state",
    )
    .with_failed_tactic("cases")
    .with_proof_refusal(ProofRefusal::Tactic)
}

fn return_cases_fact_join(
    disjunction: &SyntaxProposition,
    ensuring: Option<&[ProofAssertion]>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
) -> Option<PostExecutionTactic> {
    let split = ProofCases::from_binary(
        disjunction,
        return_cases_fact_arm(then_branch, ensuring.is_some())?,
        return_cases_fact_arm(else_branch, ensuring.is_some())?,
    );
    let assertions = ensuring.unwrap_or_default();
    Some(PostExecutionTactic::ReturnJoin {
        have: ProofHave {
            proposition: return_interface_facts(assertions),
            proof: SourceProof::Script(vec![ProofTactic::Cases(split)]),
        },
        assertions: Arc::from(assertions),
    })
}

fn return_match_fact_join(
    source: &ProofMatch,
    arms: &[InternalProofNode],
) -> Option<PostExecutionTactic> {
    let assertions = source.ensuring.as_deref().unwrap_or_default();
    let proposition = return_interface_facts(assertions);
    let mut split = source.clone();
    split.ensuring = None;
    for (arm, body) in split.arms.iter_mut().zip(arms) {
        arm.tactics = return_fact_interface_arm(body, source.ensuring.is_some())?;
    }
    Some(PostExecutionTactic::ReturnJoin {
        have: ProofHave {
            proposition,
            proof: SourceProof::Script(vec![ProofTactic::Match(Arc::new(split))]),
        },
        assertions: Arc::from(assertions),
    })
}

/// Defers a proof `if` or `cases` reached at function exit onto the outcome
/// paths. Where its case is open on some path, the paths fork, one per arm;
/// a fork with tactics written after the split is refused, since they would
/// be checked once per arm.
/// The ordinary closer proves the written interface in the actual arm.
fn close_return_group_arm_interface(
    arm: &InternalProofNode,
    interface: Option<&[ProofAssertion]>,
    index: usize,
    source_index: usize,
) -> InternalProofNode {
    let Some(interface) = interface.filter(|assertions| {
        assertions
            .iter()
            .any(|assertion| matches!(assertion, ProofAssertion::Fact(_)))
    }) else {
        return arm.clone();
    };
    let mut tactics = linear_execution_tactics(arm)
        .expect("a continuing return arm has only fact tactics")
        .to_vec();
    if tactics
        .last()
        .is_some_and(|step| matches!(step.tactic, ProofTactic::Close | ProofTactic::CloseByFact))
    {
        return arm.clone();
    }
    tactics.push(IndexedTactic {
        index,
        source_index,
        tactic: ProofTactic::Have(ProofHave {
            proposition: return_interface_facts(interface),
            proof: SourceProof::Script(vec![ProofTactic::Close]),
        }),
    });
    InternalProofNode::Linear {
        tactics,
        continuation: Box::new(InternalProofNode::Done),
    }
}

/// Preserve the alternatives of a wide written `cases` while routing the
/// finishing group around the ordinary join. Cases can overlap, so the
/// two groups keep disjunctive coverage even after being reordered.
fn group_return_case_arms(
    index: usize,
    occurrence: usize,
    condition: &SyntaxProposition,
    ensuring: Option<&[ProofAssertion]>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
) -> Option<(SyntaxProposition, InternalProofNode, InternalProofNode)> {
    if occurrence >= SYNTHETIC_SOURCE_INDEX_BASE {
        return None;
    }
    let synthetic_base = SYNTHETIC_CASES_SOURCE_INDEX_BASE
        .checked_add(occurrence.checked_mul(MAX_SYNTHETIC_CASES_DEPTH)?)?;
    synthetic_base.checked_add(MAX_SYNTHETIC_CASES_DEPTH)?;
    let mut alternatives = Vec::new();
    let (mut condition, mut then_branch, mut else_branch) = (condition, then_branch, else_branch);
    loop {
        let SyntaxProposition::Or(left, right) = condition else {
            return None;
        };
        alternatives.push((right.as_ref(), else_branch));
        if let InternalProofNode::Cases {
            source_index,
            disjunction,
            then_branch: inner_left,
            else_branch: inner_right,
            continuation,
            ..
        } = then_branch
            && *source_index >= SYNTHETIC_CASES_SOURCE_INDEX_BASE
            && matches!(continuation.as_ref(), InternalProofNode::Done)
        {
            condition = disjunction;
            then_branch = inner_left;
            else_branch = inner_right;
        } else {
            alternatives.push((left.as_ref(), then_branch));
            break;
        }
    }
    if alternatives.len() <= 2 {
        return None;
    }
    alternatives.reverse();
    let (finishing, continuing): (Vec<_>, Vec<_>) = alternatives
        .into_iter()
        .enumerate()
        .partition(|(_, (_, arm))| direct_finish_site(arm).is_some());
    if finishing.is_empty()
        || continuing.is_empty()
        || continuing
            .iter()
            .any(|(_, (_, arm))| return_proposition_script(arm, ensuring.is_some()).is_none())
    {
        return None;
    }
    let single_finishing_arm = finishing.len() == 1;
    let join_group = |arms: Vec<(usize, (&SyntaxProposition, &InternalProofNode))>,
                      finishes: bool| {
        let mut arms = arms.into_iter();
        let checked_arm = |position, body: &InternalProofNode| {
            if finishes {
                return body.clone();
            }
            close_return_group_arm_interface(
                body,
                ensuring,
                index,
                SYNTHETIC_SOURCE_INDEX_BASE + occurrence + position,
            )
        };
        let (position, (first, body)) = arms.next().expect("a case group is nonempty");
        arms.fold(
            (first.clone(), checked_arm(position, body)),
            |(disjunction, left), (position, (right, body))| {
                let disjunction =
                    SyntaxProposition::Or(Box::new(disjunction), Box::new(right.clone()));
                let branch = InternalProofNode::Cases {
                    index,
                    source_index: synthetic_base + position,
                    disjunction: disjunction.clone(),
                    ensuring: ensuring.map(<[_]>::to_vec),
                    then_branch: Box::new(left),
                    else_branch: Box::new(checked_arm(position, body)),
                    continuation: Box::new(InternalProofNode::Done),
                };
                (disjunction, branch)
            },
        )
    };
    let (finishes, private) = join_group(finishing, true);
    let (continues, shared) = join_group(continuing, false);
    // A single arm already has the marker that leaves the shared suffix.
    // A group needs an outer route, but its inner arms retain the written
    // interface for tactics that precede their own finish.
    let private = if single_finishing_arm {
        private
    } else {
        InternalProofNode::Linear {
            tactics: vec![IndexedTactic {
                index,
                source_index: SYNTHETIC_SOURCE_INDEX_BASE + occurrence,
                tactic: ProofTactic::Finish,
            }],
            continuation: Box::new(private),
        }
    };
    Some((
        SyntaxProposition::Or(Box::new(finishes), Box::new(continues)),
        private,
        shared,
    ))
}

#[allow(clippy::too_many_arguments)]
fn defer_post_execution_case_split<'a>(
    proof: Proof<'a>,
    index: usize,
    source_index: usize,
    condition: &SyntaxProposition,
    disjunction: bool,
    ensuring: Option<&[ProofAssertion]>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
    continuation: &InternalProofNode,
    expansion_capture: Option<&mut ExpansionCapture>,
) -> Driven<Proof<'a>> {
    if disjunction
        && let Some((condition, finishing, continuing)) = group_return_case_arms(
            index,
            source_index,
            condition,
            ensuring,
            then_branch,
            else_branch,
        )
    {
        return defer_post_execution_case_split(
            proof,
            index,
            source_index,
            &condition,
            true,
            Some(ensuring.unwrap_or_default()),
            &finishing,
            &continuing,
            continuation,
            expansion_capture,
        );
    }
    let has_finishing_arm = [then_branch, else_branch]
        .into_iter()
        .any(|arm| direct_finish_site(arm).is_some());
    if ensuring.is_none() {
        let join = if disjunction {
            return_cases_fact_join(condition, None, then_branch, else_branch)
        } else {
            return_if_fact_join(condition, None, then_branch, else_branch)
        };
        if let Some(join) = join {
            return Ok(Ok(defer_return_interface_join(
                &proof,
                index,
                source_index,
                join,
                &[],
                expansion_capture,
            )?));
        }
    }
    if disjunction
        && !has_finishing_arm
        && let Some(assertions) = ensuring
    {
        let join = return_cases_fact_join(condition, Some(assertions), then_branch, else_branch)
            .ok_or_else(cases_ensuring_after_exit_error)?;
        return Ok(Ok(defer_return_interface_join(
            &proof,
            index,
            source_index,
            join,
            assertions,
            expansion_capture,
        )?));
    }
    let mut proof = proof;
    let bindings = &proof
        .execution()
        .expect("the case is deferred on a terminal frontier")
        .presentation
        .deferred_value_bindings;
    let then_tactics = driven!(Ok::<_, ClickError>(deferred_region_with_bindings(
        then_branch,
        bindings,
        false
    )));
    let else_tactics = driven!(Ok::<_, ClickError>(deferred_region_with_bindings(
        else_branch,
        bindings,
        false
    )));
    let nested = then_tactics
        .iter()
        .chain(else_tactics.iter())
        .any(|tactic| {
            matches!(
                tactic.tactic,
                PostExecutionTactic::If { .. } | PostExecutionTactic::Match { .. }
            )
        });
    let explicit_cursor = !disjunction
        && deferred_post_execution_if_is_explicit_path_cursor(
            condition,
            &then_tactics,
            &else_tactics,
        );
    let tactic = PostExecutionTactic::If {
        condition: condition.clone(),
        disjunction,
        execution_route: None,
        ensuring: DeferredPostExecutionTactic::interface_check(ensuring, index),
        then_tactics,
        else_tactics,
    };
    let deferred = DeferredPostExecutionTactic {
        lexical_bindings: None,
        reads_deferred_binding: tactic.reads_deferred_binding(bindings),
        tactic_index: index,
        source_index,
        tactic,
    };
    let needs_split = !deferred.reads_deferred_binding
        && (nested
            || !explicit_cursor
                && !proof.post_execution_if_is_path_decided(condition, disjunction)?);
    let split = needs_split.then(|| proof.driver().split_outcome_paths(&deferred));
    let forks_instead_of_joining = || {
        !has_finishing_arm
            && (!ends_after_split(continuation) || (!disjunction && ensuring.is_some()))
    };
    let needs_join = deferred.reads_deferred_binding
        || match &split {
            Some(Ok((_, forked))) => *forked,
            Some(Err(OutcomeSplitFailure::Partition(_) | OutcomeSplitFailure::Condition(_))) => {
                !disjunction
            }
            _ => false,
        };
    if needs_join
        && let Some(assertions) = ensuring
        && let Some(join) =
            return_if_fact_join(condition, Some(assertions), then_branch, else_branch)
    {
        return Ok(Ok(defer_return_interface_join(
            &proof,
            index,
            source_index,
            join,
            assertions,
            expansion_capture,
        )?));
    }
    if let Some(split) = split {
        match split {
            Ok((split, true)) if forks_instead_of_joining() => {
                let error = if disjunction {
                    terminal_cases_continuation_error()
                } else {
                    post_execution_if_forks_the_proof()
                };
                return Err(split
                    .at_source_tactic(source_index)
                    .attach_step_diagnostic(error));
            }
            Ok((split, _)) => proof = split,
            Err(OutcomeSplitFailure::Obligation(error)) => return Err(error),
            Err(OutcomeSplitFailure::Condition(reason)) => {
                return Err(unlowered_condition(&proof, source_index, "if", &reason));
            }
            Err(OutcomeSplitFailure::Partition(error)) if disjunction => return Err(error),
            Err(OutcomeSplitFailure::Partition(_)) => {
                check_verification_deadline()?;
                return decline();
            }
        }
    }
    Ok(Ok(proof.defer_post_execution_source_tactic(
        index,
        source_index,
        deferred.tactic,
        expansion_capture,
    )?))
}

// Group finishing constructors before joining the remaining cases. Both
// sides keep a constructor match so arm bindings stay in their own scope.
fn group_return_match_arms(
    proof: &Proof<'_>,
    index: usize,
    occurrence: usize,
    source: &Arc<ProofMatch>,
    arms: &[InternalProofNode],
) -> Option<(SyntaxProposition, InternalProofNode, InternalProofNode)> {
    if occurrence >= SYNTHETIC_SOURCE_INDEX_BASE {
        return None;
    }
    let finishes = arms
        .iter()
        .map(|arm| direct_finish_site(arm).is_some())
        .collect::<Vec<_>>();
    let finishing = finishes
        .iter()
        .enumerate()
        .filter_map(|(index, finishes)| finishes.then_some(index))
        .collect::<Vec<_>>();
    if finishing.is_empty() || arms.len() - finishing.len() < 2 {
        return None;
    }
    if arms.iter().zip(&finishes).any(|(arm, finishes)| {
        !finishes && return_proposition_script(arm, source.ensuring.is_some()).is_none()
    }) {
        return None;
    }
    let plan = proof.plan_execution_match(source).ok()?;
    let equalities = (0..arms.len())
        .map(|arm| plan.constructor_equality(arm))
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    let condition = super::super::proof_object::match_arm_group_condition(source, &finishing);
    let finish = || IndexedTactic {
        index,
        source_index: SYNTHETIC_SOURCE_INDEX_BASE + occurrence,
        tactic: ProofTactic::Finish,
    };
    let refute = |arm: usize, belongs, is_finishing_group| {
        let equality = equalities[arm].clone();
        let mut tactics = Vec::new();
        if is_finishing_group {
            tactics.push(finish());
        }
        tactics.push(IndexedTactic {
            index,
            source_index: SYNTHETIC_SOURCE_INDEX_BASE + occurrence + arm + 1,
            tactic: ProofTactic::Have(ProofHave {
                proposition: belongs,
                proof: SourceProof::Script(vec![
                    ProofTactic::Rewrite(equality),
                    ProofTactic::CloseByFact,
                ]),
            }),
        });
        InternalProofNode::Linear {
            tactics,
            continuation: Box::new(InternalProofNode::Done),
        }
    };
    let group = |is_finishing_group| InternalProofNode::Match {
        index,
        source_index: occurrence,
        proof_match: Arc::clone(source),
        arms: arms
            .iter()
            .enumerate()
            .map(|(arm, body)| {
                let finishes = finishes[arm];
                if finishes == is_finishing_group {
                    if is_finishing_group {
                        body.clone()
                    } else {
                        close_return_group_arm_interface(
                            body,
                            source.ensuring.as_deref(),
                            index,
                            SYNTHETIC_SOURCE_INDEX_BASE + occurrence + arm + 1,
                        )
                    }
                } else {
                    let belongs = if finishes {
                        condition.clone()
                    } else {
                        SyntaxProposition::Not(Box::new(condition.clone()))
                    };
                    refute(arm, belongs, is_finishing_group)
                }
            })
            .collect(),
        continuation: Box::new(InternalProofNode::Done),
    };
    Some((
        condition.clone(),
        InternalProofNode::Linear {
            tactics: vec![finish()],
            continuation: Box::new(group(true)),
        },
        group(false),
    ))
}

/// A proof `match` at function exit is decided on each outcome path, as a
/// proof `if` or `cases` there is: each path takes only the arm its own
/// constructor case selects, and only a path with more than one live case
/// forks. It declines to the frontier match when the match is not
/// deferrable or a path's scrutinee has no checked partition.
#[allow(clippy::too_many_arguments)]
fn defer_post_execution_match<'a>(
    proof: Proof<'a>,
    index: usize,
    source_index: usize,
    proof_match: &Arc<ProofMatch>,
    arms: &[InternalProofNode],
    continuation: &InternalProofNode,
    expansion_capture: Option<&mut ExpansionCapture>,
) -> Driven<Proof<'a>> {
    if let Some((condition, finishing, continuing)) =
        group_return_match_arms(&proof, index, source_index, proof_match, arms)
    {
        return defer_post_execution_case_split(
            proof,
            index,
            source_index,
            &condition,
            false,
            Some(proof_match.ensuring.as_deref().unwrap_or_default()),
            &finishing,
            &continuing,
            continuation,
            expansion_capture,
        );
    }
    if let Some(join) = return_match_fact_join(proof_match, arms) {
        let assertions = proof_match.ensuring.as_deref().unwrap_or_default();
        // Keep the execution match when exact constructor facts leave a
        // single live arm. Its excluded arms can own written bridge proofs.
        if proof_match.ensuring.is_some()
            && proof.plan_execution_match(proof_match).is_ok_and(|plan| {
                (0..arms.len())
                    .filter(|&index| !plan.arm_holds_false(index))
                    .take(2)
                    .count()
                    == 1
            })
        {
            return decline();
        }
        check_verification_deadline()?;
        return Ok(Ok(defer_return_interface_join(
            &proof,
            index,
            source_index,
            join,
            assertions,
            expansion_capture,
        )?));
    }
    let bindings = &proof
        .execution()
        .expect("the match is deferred on a terminal frontier")
        .presentation
        .deferred_value_bindings;
    let deferred = driven!(Ok::<_, ClickError>(deferred_post_execution_match(
        index,
        source_index,
        proof_match,
        arms,
        bindings,
        false,
    )));
    let proof = if deferred.reads_deferred_binding {
        proof
    } else {
        match proof.driver().split_outcome_paths(&deferred) {
            Ok((split, forked)) => {
                // A match that selects one constructor per checked outcome
                // can continue on those same outcomes. A newly forked cursor
                // cannot run a shared continuation on each of its copies.
                if forked && !arms.iter().any(|arm| direct_finish_site(arm).is_some()) {
                    check_match_continuation(&proof, proof_match, source_index, continuation)?;
                }
                split
            }
            Err(OutcomeSplitFailure::Obligation(error)) => return Err(error),
            Err(OutcomeSplitFailure::Condition(reason)) => {
                return Err(unlowered_condition(&proof, source_index, "match", &reason));
            }
            Err(OutcomeSplitFailure::Partition(_)) => {
                check_verification_deadline()?;
                return decline();
            }
        }
    };
    Ok(Ok(proof.defer_post_execution_source_tactic(
        index,
        source_index,
        deferred.tactic,
        expansion_capture,
    )?))
}

pub(in crate::surface::proof) fn terminal_match_continuation_error() -> ClickError {
    ClickError::new(
        "a proof `match` without `ensuring` finishes its proof in each arm; put the remaining tactics inside the arms or write an `ensuring` interface",
    )
    .with_failed_tactic("match")
    .with_proof_refusal(ProofRefusal::Tactic)
}

pub(in crate::surface::proof) fn terminal_if_continuation_error() -> ClickError {
    ClickError::new(
        "a proof `if` without `ensuring` finishes its proof in each arm; put the remaining tactics inside the arms or write an `ensuring` interface",
    )
    .with_failed_tactic("if")
    .with_proof_refusal(ProofRefusal::Tactic)
}

pub(in crate::surface::proof) fn terminal_cases_continuation_error() -> ClickError {
    ClickError::new(
        "a proof `cases` without `ensuring` finishes its proof in each arm; put the remaining tactics inside the arms or write an `ensuring` interface",
    )
    .with_failed_tactic("cases")
    .with_proof_refusal(ProofRefusal::Tactic)
}

fn check_preservation_split_continuation(
    proof: &Proof<'_>,
    source_index: usize,
    continuation: &InternalProofNode,
    disjunction: bool,
) -> Result<(), ClickError> {
    if !ends_after_split(continuation) {
        let error = if disjunction {
            terminal_cases_continuation_error()
        } else {
            terminal_if_continuation_error()
        };
        return Err(proof
            .clone()
            .at_source_tactic(source_index)
            .attach_step_diagnostic(error));
    }
    Ok(())
}

/// A terminal match owns the end of its region, regardless of its live cases.
fn check_match_continuation(
    proof: &Proof<'_>,
    source: &ProofMatch,
    source_index: usize,
    continuation: &InternalProofNode,
) -> Result<(), ClickError> {
    if source.ensuring.is_none() && !ends_after_split(continuation) {
        return Err(proof
            .clone()
            .at_source_tactic(source_index)
            .attach_step_diagnostic(terminal_match_continuation_error()));
    }
    Ok(())
}

/// `close_invariants()` is smart: it plans the back-edge bundle body. It has
/// no certificate step of its own, so the drivers that support it route it
/// through `apply_close_invariants_body`, which retains the checked body as a
/// `close_invariants() by` step. It stays outside the frontier's leaf admissions
/// so no driver can record a bare closure request as certificate evidence.
fn closes_loop_invariants(tactic: &ProofTactic) -> bool {
    matches!(
        tactic,
        ProofTactic::CloseInvariants | ProofTactic::CloseInvariantsBy(_)
    )
}

fn expanded_execution_arm_supported(steps: &[ProofStep]) -> bool {
    steps.is_empty()
        || (matches!(steps.first(), Some(ProofStep::Step))
            && matches!(steps.last(), Some(ProofStep::Step | ProofStep::If { .. })))
}

fn linear_execution_tactics(node: &InternalProofNode) -> Option<&[IndexedTactic]> {
    match node {
        InternalProofNode::Done => Some(&[]),
        InternalProofNode::Linear {
            tactics,
            continuation,
        } if matches!(continuation.as_ref(), InternalProofNode::Done) => Some(tactics),
        _ => None,
    }
}

pub(in crate::surface::proof) fn internal_proof_first_index(
    node: &InternalProofNode,
) -> Option<usize> {
    match node {
        InternalProofNode::Done => None,
        InternalProofNode::Linear {
            tactics,
            continuation,
        } => match tactics.first() {
            Some(indexed) => Some(indexed.index),
            None => internal_proof_first_index(continuation),
        },
        InternalProofNode::Open { index, .. }
        | InternalProofNode::Match { index, .. }
        | InternalProofNode::If { index, .. }
        | InternalProofNode::Cases { index, .. }
        | InternalProofNode::Branch { index, .. }
        | InternalProofNode::SwitchBranch { index, .. }
        | InternalProofNode::CallOutcomes { index, .. } => Some(*index),
    }
}

// The source interpreter applies the same bound below. The direct structural
// driver enforces it before recursive descent so nested explicit branches do
// not reserve an unbounded Rust stack either.
//
// Bound active recursive proof regions, excluding linear runs and sibling
// continuations, which the drivers walk iteratively. A completed first `if`
// case also leaves only a retained join record: its remaining else case runs
// in the same cursor. Written nesting therefore is not a recursion bound.
// Other arm, case, call-outcome, and open-body descents still charge a level,
// including a shared continuation run inside a continuing arm. Constructor
// family splits have their own independent bound below.
const MAX_CHECKED_EXECUTION_REGION_DEPTH: usize = 12;

/// The deepest active recursive region the checked drivers accept. Written
/// else nesting may be deeper because terminal cases run iteratively.
pub(in crate::surface::proof) const MAX_CHECKED_PROOF_REGION_RECURSION: usize =
    MAX_CHECKED_EXECUTION_REGION_DEPTH - 1;

/// How deep the binary frontier split that selects one live constructor arm
/// may recurse. The split halves the arm list, so this admits `2^12` arms —
/// far beyond any declared constructor family, and unrelated to how deeply
/// the proof's regions nest.
const MAX_CHECKED_EXECUTION_SPLIT_DEPTH: usize = 12;

/// Bound recursion through written arms, including arms lowered for deferred
/// post-return checking. The checked cursor determines each region's endpoint.
fn check_execution_region_depth(mut node: &InternalProofNode, depth: usize) -> Result<(), Decline> {
    if depth >= MAX_CHECKED_EXECUTION_REGION_DEPTH {
        return Err(Decline::RegionDepth);
    }
    loop {
        node = match node {
            InternalProofNode::Done => return Ok(()),
            InternalProofNode::Linear { continuation, .. }
            | InternalProofNode::SwitchBranch { continuation, .. } => continuation,
            InternalProofNode::Open {
                body, continuation, ..
            } => {
                check_execution_region_depth(body, depth + 1)?;
                continuation
            }
            InternalProofNode::Match {
                arms, continuation, ..
            } => {
                for arm in arms {
                    check_execution_region_depth(arm, depth + 1)?;
                }
                continuation
            }
            InternalProofNode::If {
                then_branch,
                else_branch,
                continuation,
                ..
            }
            | InternalProofNode::Cases {
                then_branch,
                else_branch,
                continuation,
                ..
            }
            | InternalProofNode::Branch {
                then_branch,
                else_branch,
                continuation,
                ..
            }
            | InternalProofNode::CallOutcomes {
                returned_branch: then_branch,
                threw_branch: else_branch,
                continuation,
                ..
            } => {
                check_execution_region_depth(then_branch, depth + 1)?;
                check_execution_region_depth(else_branch, depth + 1)?;
                continuation
            }
        };
    }
}

fn checked_execution_region_is_empty(node: &InternalProofNode) -> bool {
    match node {
        InternalProofNode::Done => true,
        InternalProofNode::Linear {
            tactics,
            continuation,
        } => tactics.is_empty() && checked_execution_region_is_empty(continuation),
        _ => false,
    }
}

fn checked_execution_region_contains_source(node: &InternalProofNode, source_index: usize) -> bool {
    checked_execution_region_contains_source_at(node, source_index, 0)
}

/// Records that a dropped execution region held the selected source tactic.
/// The work is bounded by the region the driver just skipped: it walks only
/// that arm, and only while a tactic is actually selected for this site.
fn note_dropped_execution_region(
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    region: &InternalProofNode,
) {
    let Some(site) = proof_site else {
        return;
    };
    if let Some(capture) = expansion_capture.as_ref()
        && capture.site == *site
        && let Some(batch) = &capture.batch
    {
        let mut dropped = Vec::new();
        let mut pending = vec![region];
        while let Some(node) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let mut mark = |start: usize, count: usize| {
                dropped.extend(
                    batch
                        .targets
                        .range(start..start.saturating_add(count))
                        .map(|(index, _)| *index),
                );
            };
            match node {
                InternalProofNode::Done => {}
                InternalProofNode::Linear {
                    tactics,
                    continuation,
                } => {
                    for indexed in tactics {
                        mark(
                            indexed.source_index,
                            source_tactic_count(std::slice::from_ref(&indexed.tactic)),
                        );
                    }
                    pending.push(continuation);
                }
                InternalProofNode::SwitchBranch {
                    source_index,
                    branch,
                    continuation,
                    ..
                } => {
                    mark(*source_index, switch_branch_width(branch));
                    pending.push(continuation);
                }
                InternalProofNode::Match {
                    source_index,
                    arms,
                    continuation,
                    ..
                } => {
                    mark(*source_index, 1);
                    pending.extend(arms);
                    pending.push(continuation);
                }
                InternalProofNode::Open {
                    source_index,
                    body,
                    continuation,
                    ..
                } => {
                    mark(*source_index, 1);
                    pending.extend([body.as_ref(), continuation.as_ref()]);
                }
                InternalProofNode::Branch {
                    source_index,
                    then_branch: first,
                    else_branch: second,
                    continuation,
                    ..
                }
                | InternalProofNode::If {
                    source_index,
                    then_branch: first,
                    else_branch: second,
                    continuation,
                    ..
                }
                | InternalProofNode::Cases {
                    source_index,
                    then_branch: first,
                    else_branch: second,
                    continuation,
                    ..
                }
                | InternalProofNode::CallOutcomes {
                    source_index,
                    returned_branch: first,
                    threw_branch: second,
                    continuation,
                    ..
                } => {
                    mark(*source_index, 1);
                    pending.extend([first.as_ref(), second.as_ref(), continuation.as_ref()]);
                }
            }
        }
        if let Some(capture) = expansion_capture {
            for index in dropped {
                note_dropped_path_tactic_occurrence(capture.target_mut(index));
            }
        }
        return;
    }
    let Some(wanted) = selected_tactic_index_for_site(expansion_capture.as_deref(), site) else {
        return;
    };
    if checked_execution_region_contains_source(region, wanted) {
        note_dropped_path_tactic_occurrence(expansion_capture);
    }
}

/// Walks nested regions one level deeper and continuations at the same
/// level, iteratively, exactly as `check_execution_region_depth` does.
fn checked_execution_region_contains_source_at(
    node: &InternalProofNode,
    source_index: usize,
    depth: usize,
) -> bool {
    if depth >= MAX_CHECKED_EXECUTION_REGION_DEPTH {
        return false;
    }
    let nested = |region: &InternalProofNode| {
        checked_execution_region_contains_source_at(region, source_index, depth + 1)
    };
    let mut node = node;
    loop {
        node = match node {
            InternalProofNode::Done => return false,
            InternalProofNode::SwitchBranch {
                source_index: own,
                branch,
                continuation,
                ..
            } => {
                if source_index
                    .checked_sub(*own)
                    .is_some_and(|offset| offset < switch_branch_width(branch))
                {
                    return true;
                }
                continuation
            }
            InternalProofNode::Match {
                source_index: own,
                arms,
                continuation,
                ..
            } => {
                if *own == source_index || arms.iter().any(&nested) {
                    return true;
                }
                continuation
            }
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                if tactics
                    .iter()
                    .any(|indexed| indexed_tactic_contains_source_index(indexed, source_index))
                {
                    return true;
                }
                continuation
            }
            InternalProofNode::Branch {
                source_index: own,
                then_branch: first,
                else_branch: second,
                continuation,
                ..
            }
            | InternalProofNode::CallOutcomes {
                source_index: own,
                returned_branch: first,
                threw_branch: second,
                continuation,
                ..
            }
            | InternalProofNode::If {
                source_index: own,
                then_branch: first,
                else_branch: second,
                continuation,
                ..
            }
            | InternalProofNode::Cases {
                source_index: own,
                then_branch: first,
                else_branch: second,
                continuation,
                ..
            } => {
                if *own == source_index || nested(first) || nested(second) {
                    return true;
                }
                continuation
            }
            InternalProofNode::Open {
                source_index: own,
                body,
                continuation,
                ..
            } => {
                if *own == source_index || nested(body) {
                    return true;
                }
                continuation
            }
        };
    }
}

/// Checks a written `step` with proofs of its open obligations: each body is
/// read by the source `have` driver, so it may use smart tactics, and the
/// step's certificate keeps what they expanded to.
pub(in crate::surface::proof) fn apply_source_step_proofs<'a>(
    proof: &Proof<'a>,
    step: &ProofTactic,
    step_proof: &StepProof,
    tactic_index: usize,
) -> Result<Proof<'a>, ClickError> {
    let Some(step) = SourceContext::ExecutionFrontier.leaf_step(step) else {
        return Err(proof.step_error("obligation proofs follow a `step` form"));
    };
    let solve = |proof: &Proof<'a>, have: &ProofHave| -> Result<Proof<'a>, ClickError> {
        let nested = proof.driver().open_source_have(have)?;
        let goal = nested.goal().cloned();
        let mut failed_check = None;
        let selected = solve_nested_have(nested, have, &mut failed_check)
            .map_err(|error| {
                source_have_error(proof, have, tactic_index, goal.as_ref(), Some(error), false)
            })?
            .ok_or_else(|| {
                source_have_error(
                    proof,
                    have,
                    tactic_index,
                    goal.as_ref(),
                    failed_check.take(),
                    true,
                )
            })?;
        selected.join()
    };
    match step_proof {
        StepProof::By(body) => proof.driver().apply_step_with_obligation_proofs(
            step,
            None,
            &mut |proof, proposition, _| {
                solve(
                    proof,
                    &ProofHave {
                        proposition,
                        proof: SourceProof::Script(body.clone()),
                    },
                )
            },
        ),
        StepProof::Requires(entries) => {
            let written = entries
                .iter()
                .map(|entry| (entry.label.clone(), entry.have.proposition.clone()))
                .collect::<Vec<_>>();
            proof.driver().apply_step_with_obligation_proofs(
                step,
                Some(&written),
                &mut |proof, _, index| {
                    solve(proof, &entries[index.expect("a `requires` entry")].have)
                },
            )
        }
    }
}

/// The written fact proved at an execution frontier.
fn frontier_have(tactic: &ProofTactic) -> Option<&ProofHave> {
    match tactic {
        ProofTactic::Have(have) => Some(have),
        _ => None,
    }
}

/// A written `apply`, in any context that admits it. It is a commitment,
/// not a speculative search: its refusal is the premise it was missing,
/// named with the `apply` as written, not a declined shape.
pub(in crate::surface::proof) fn apply_written_theorem<'a>(
    proof: &Proof<'a>,
    application: &TheoremApplication,
) -> Result<Proof<'a>, ClickError> {
    proof
        .driver()
        .apply_theorem_application(application)
        .map_err(|error| {
            if crate::instrumentation::deadline_exceeded() {
                return error;
            }
            let written = crate::surface::printing::format_partial_tactic_sequence(
                std::slice::from_ref(&ProofTactic::ApplyTheorem(application.clone())),
            );
            error.with_context(format!(
                "`{}` was refused",
                written.trim().trim_end_matches(';')
            ))
        })
}

fn flat_post_execution_tactic(tactic: &ProofTactic) -> Option<PostExecutionTactic> {
    if SourceContext::PostExecution.leaf_step(tactic).is_some() {
        return Some(PostExecutionTactic::Leaf(tactic.clone()));
    }
    match tactic {
        ProofTactic::Synthetic(operation)
            if matches!(operation.as_ref(), ProofTactic::FoldResource(_)) =>
        {
            Some(PostExecutionTactic::Leaf(tactic.clone()))
        }
        ProofTactic::StepProved { step, .. }
            if matches!(
                step.as_ref(),
                ProofTactic::FoldResource(_)
                    | ProofTactic::CreateResource(_)
                    | ProofTactic::UserTactic(_)
            ) =>
        {
            Some(PostExecutionTactic::ResourceStepProved(tactic.clone()))
        }
        ProofTactic::ApplyFact(fact) => Some(PostExecutionTactic::Have(ProofHave {
            proposition: crate::surface::proof::driver::fact_application_parts(fact).1,
            proof: SourceProof::Script(vec![
                ProofTactic::ApplyFact(fact.clone()),
                ProofTactic::CloseByFact,
            ]),
        })),
        ProofTactic::ApplyTheorem(application) => {
            Some(PostExecutionTactic::Apply(application.clone()))
        }
        ProofTactic::Have(have) => Some(PostExecutionTactic::Have(have.clone())),
        ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT)
        | ProofTactic::IntroBlock { .. }
        | ProofTactic::Close
        | ProofTactic::Finish => Some(PostExecutionTactic::Leaf(tactic.clone())),
        ProofTactic::Both(_) | ProofTactic::All(_) => {
            Some(PostExecutionTactic::Both(tactic.clone()))
        }
        ProofTactic::Solve => Some(PostExecutionTactic::Solve),
        ProofTactic::ImplicitSolve => Some(PostExecutionTactic::ImplicitSolve),
        ProofTactic::Deduce(deduce) => Some(PostExecutionTactic::Deduce(deduce.clone())),
        _ => None,
    }
}

fn deferred_post_execution_region(node: &InternalProofNode) -> Result<DeferredArm, Decline> {
    deferred_region_with_bindings(node, &DeferredValueBindings::default(), false)
}

/// Converts a supported post-execution syntax region into cursor metadata.
/// This performs no proof transition and stores no semantic state; each leaf
/// operation is checked later against the focused outcome `Proof`. A region's
/// sequential nodes are walked in a loop; only written nesting recurses.
fn deferred_region_with_bindings(
    node: &InternalProofNode,
    bindings: &DeferredValueBindings,
    in_open_scope: bool,
) -> Result<DeferredArm, Decline> {
    let mut bindings = bindings.clone();
    let mut deferred = Vec::new();
    let mut node = node;
    loop {
        node = match node {
            InternalProofNode::Done => return Ok(Arc::new(deferred)),
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                for indexed in tactics {
                    let tactic = flat_post_execution_tactic(&indexed.tactic)
                        .or_else(|| {
                            // Keep the site of a step written in an outcome
                            // arm. The checked driver refuses it if reached.
                            post_exit_execution_tactic_error(&indexed.tactic)
                                .map(|_| PostExecutionTactic::Leaf(indexed.tactic.clone()))
                        })
                        .ok_or(Decline::Shape)?;
                    deferred.push(DeferredPostExecutionTactic {
                        lexical_bindings: None,
                        reads_deferred_binding: tactic.reads_deferred_binding(&bindings),
                        tactic_index: indexed.index,
                        source_index: indexed.source_index,
                        tactic,
                    });
                    bindings.record(&indexed.tactic);
                }
                continuation
            }
            InternalProofNode::If {
                index,
                source_index,
                condition,
                ensuring,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                if let Some(join) =
                    return_if_fact_join(condition, ensuring.as_deref(), then_branch, else_branch)
                {
                    let assertions = ensuring.as_deref().unwrap_or_default();
                    push_deferred_return_interface(
                        &mut deferred,
                        *index,
                        *source_index,
                        join,
                        assertions,
                        &bindings,
                    );
                    node = continuation;
                    continue;
                }
                if ensuring.is_none()
                    && !ends_after_split(continuation)
                    && [then_branch.as_ref(), else_branch.as_ref()]
                        .into_iter()
                        .all(|arm| direct_finish_site(arm).is_none())
                {
                    return Err(Decline::TerminalIfContinuation(*source_index));
                }
                let tactic = PostExecutionTactic::If {
                    condition: condition.clone(),
                    disjunction: false,
                    execution_route: None,
                    ensuring: DeferredPostExecutionTactic::interface_check(
                        ensuring.as_deref(),
                        *index,
                    ),
                    then_tactics: deferred_region_with_bindings(
                        then_branch,
                        &bindings,
                        in_open_scope,
                    )?,
                    else_tactics: deferred_region_with_bindings(
                        else_branch,
                        &bindings,
                        in_open_scope,
                    )?,
                };
                deferred.push(DeferredPostExecutionTactic {
                    lexical_bindings: None,
                    reads_deferred_binding: tactic.reads_deferred_binding(&bindings),
                    tactic_index: *index,
                    source_index: *source_index,
                    tactic,
                });
                continuation
            }
            InternalProofNode::CallOutcomes { .. } => return Err(Decline::OutcomesAfterExit),
            InternalProofNode::Cases {
                index,
                source_index,
                disjunction,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            } => {
                if let Some(join) = return_cases_fact_join(
                    disjunction,
                    ensuring.as_deref(),
                    then_branch,
                    else_branch,
                ) {
                    let assertions = ensuring.as_deref().unwrap_or_default();
                    push_deferred_return_interface(
                        &mut deferred,
                        *index,
                        *source_index,
                        join,
                        assertions,
                        &bindings,
                    );
                    node = continuation;
                    continue;
                }
                let has_finishing_arm = [then_branch.as_ref(), else_branch.as_ref()]
                    .into_iter()
                    .any(|arm| direct_finish_site(arm).is_some());
                if !has_finishing_arm && ensuring.is_some() {
                    return Err(Decline::Shape);
                }
                if !has_finishing_arm && !ends_after_split(continuation) {
                    return Err(Decline::TerminalCasesContinuation(*source_index));
                }
                deferred.push(DeferredPostExecutionTactic {
                    lexical_bindings: None,
                    reads_deferred_binding: false,
                    tactic_index: *index,
                    source_index: *source_index,
                    tactic: PostExecutionTactic::If {
                        condition: disjunction.clone(),
                        disjunction: true,
                        execution_route: None,
                        ensuring: DeferredPostExecutionTactic::interface_check(
                            ensuring.as_deref(),
                            *index,
                        ),
                        then_tactics: deferred_region_with_bindings(
                            then_branch,
                            &bindings,
                            in_open_scope,
                        )?,
                        else_tactics: deferred_region_with_bindings(
                            else_branch,
                            &bindings,
                            in_open_scope,
                        )?,
                    },
                });
                continuation
            }
            InternalProofNode::Match {
                index,
                source_index,
                proof_match,
                arms,
                continuation,
            } => {
                if let Some(join) = return_match_fact_join(proof_match, arms) {
                    let assertions = proof_match.ensuring.as_deref().unwrap_or_default();
                    push_deferred_return_interface(
                        &mut deferred,
                        *index,
                        *source_index,
                        join,
                        assertions,
                        &bindings,
                    );
                    node = continuation;
                    continue;
                }
                if !in_open_scope
                    && proof_match.ensuring.is_none()
                    && !arms.iter().any(|arm| direct_finish_site(arm).is_some())
                    && !ends_after_split(continuation)
                {
                    return Err(Decline::TerminalMatchContinuation(*source_index));
                }
                deferred.push(deferred_post_execution_match(
                    *index,
                    *source_index,
                    proof_match,
                    arms,
                    &bindings,
                    in_open_scope,
                )?);
                continuation
            }
            InternalProofNode::Open {
                index,
                source_index,
                resource,
                body,
                continuation,
            } => {
                deferred.push(deferred_post_execution_open(
                    *index,
                    *source_index,
                    resource,
                    body,
                    &bindings,
                )?);
                continuation
            }
            InternalProofNode::Branch { .. } | InternalProofNode::SwitchBranch { .. } => {
                return Err(Decline::Shape);
            }
        };
    }
}

fn deferred_post_execution_open(
    index: usize,
    source_index: usize,
    resource: &OpenTarget,
    body: &InternalProofNode,
    bindings: &DeferredValueBindings,
) -> Result<DeferredPostExecutionTactic, Decline> {
    let close = DeferredPostExecutionTactic {
        lexical_bindings: None,
        reads_deferred_binding: false,
        tactic_index: index,
        source_index,
        tactic: PostExecutionTactic::CloseOpen {
            resource: resource.clone(),
            restoration: None,
            retain_deferred_body: false,
            emit_fold: false,
        },
    };
    Ok(DeferredPostExecutionTactic {
        lexical_bindings: None,
        reads_deferred_binding: false,
        tactic_index: index,
        source_index,
        tactic: PostExecutionTactic::Open {
            resource: Arc::new(resource.clone()),
            body: deferred_region_with_bindings(body, bindings, true)?,
            close: Arc::new(close),
        },
    })
}

fn post_execution_open(
    proof: &Proof<'_>,
    index: usize,
    source_index: usize,
    resource: &OpenTarget,
    body: &InternalProofNode,
) -> Result<PostExecutionTactic, ClickError> {
    let execution = proof
        .execution()
        .expect("a terminal frontier retains execution");
    deferred_post_execution_open(
        index,
        source_index,
        resource,
        body,
        &execution.presentation.deferred_value_bindings,
    )
    .map(|open| open.tactic)
    .map_err(|reason| match reason {
        Decline::TerminalIfContinuation(site) => proof
            .clone()
            .at_source_tactic(site)
            .attach_step_diagnostic(terminal_if_continuation_error()),
        Decline::TerminalCasesContinuation(site) => proof
            .clone()
            .at_source_tactic(site)
            .attach_step_diagnostic(terminal_cases_continuation_error()),
        Decline::TerminalMatchContinuation(site) => proof
            .clone()
            .at_source_tactic(site)
            .attach_step_diagnostic(terminal_match_continuation_error()),
        _ => proof
            .clone()
            .at_source_tactic(source_index)
            .step_error("unsupported proof structure inside a `with` block after function exit"),
    })
}

/// A proof `match` after execution, deferred so that each outcome path
/// takes the arm its constructor case selects. A match with `ensuring`
/// rejoins at the frontier and stays with the frontier driver.
fn deferred_post_execution_match(
    tactic_index: usize,
    source_index: usize,
    proof_match: &Arc<ProofMatch>,
    arms: &[InternalProofNode],
    bindings: &DeferredValueBindings,
    in_open_scope: bool,
) -> Result<DeferredPostExecutionTactic, Decline> {
    let continuing_arms = arms
        .iter()
        .filter(|arm| direct_finish_site(arm).is_none())
        .count();
    let routes_finish = continuing_arms < arms.len();
    if routes_finish && continuing_arms > 1 {
        return Err(Decline::Shape);
    }
    if proof_match.ensuring.is_some() && !in_open_scope && !routes_finish {
        return Err(Decline::Shape);
    }
    let tactic = PostExecutionTactic::Match {
        source: Arc::clone(proof_match),
        routes_finish,
        arms: arms
            .iter()
            .map(|arm| deferred_region_with_bindings(arm, bindings, in_open_scope))
            .collect::<Result<_, _>>()?,
    };
    Ok(DeferredPostExecutionTactic {
        lexical_bindings: None,
        reads_deferred_binding: tactic.reads_deferred_binding(bindings),
        tactic_index,
        source_index,
        tactic,
    })
}

fn deferred_post_execution_if_is_explicit_path_cursor(
    condition: &SyntaxProposition,
    then_tactics: &[DeferredPostExecutionTactic],
    else_tactics: &[DeferredPostExecutionTactic],
) -> bool {
    fn explicit_tree(tactics: &[DeferredPostExecutionTactic], depth: usize) -> bool {
        depth < MAX_CHECKED_EXECUTION_REGION_DEPTH
            && tactics.iter().all(|deferred| match &deferred.tactic {
                PostExecutionTactic::Solve
                | PostExecutionTactic::ImplicitSolve
                | PostExecutionTactic::Match { .. } => false,
                PostExecutionTactic::Open { body, .. } => explicit_tree(body, depth + 1),
                PostExecutionTactic::If {
                    condition,
                    then_tactics,
                    else_tactics,
                    ..
                } => {
                    proof_case_is_stable_program_point_condition(condition)
                        && explicit_tree(then_tactics, depth + 1)
                        && explicit_tree(else_tactics, depth + 1)
                }
                _ => true,
            })
    }
    proof_case_is_stable_program_point_condition(condition)
        && explicit_tree(then_tactics, 0)
        && explicit_tree(else_tactics, 0)
}

/// Both frontiers apply facts and theorems on the current proof. The
/// enclosing driver supplies its existing theorem refusal context.
fn source_application<'a>(
    proof: &Proof<'a>,
    tactic: &ProofTactic,
    theorem: impl FnOnce(&Proof<'a>, &TheoremApplication) -> Result<Proof<'a>, ClickError>,
) -> Option<Result<Proof<'a>, ClickError>> {
    match tactic {
        ProofTactic::ApplyFact(fact) => Some(proof.driver().apply_fact_application(fact)),
        ProofTactic::ApplyTheorem(application) => Some(theorem(proof, application)),
        _ => None,
    }
}

/// Applies one written tactic at an execution frontier that has not reached
/// the function exit. The linear continuation, a focused execution arm and a
/// loop's `maintain` body all run their frontier tactics through this one
/// function, so a tactic means the same thing in each; the contexts differ
/// only in which tactics they admit (`SourceContext::ExecutionFrontier`) and in what they do
/// at the function exit. `Ok(None)` declines the proof shape.
fn apply_frontier_source_tactic<'a>(
    proof: Proof<'a>,
    indexed: &IndexedTactic,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    timing_claim_label: Option<&str>,
) -> Driven<Proof<'a>> {
    // Each tactic is its own source operation: time it under its source site
    // so the profiler charges its work to the tactic rather than to shared
    // verifier work.
    let statement_index = proof.execution_frontier_index().unwrap_or_default();
    let _timing = timing_claim_label.and_then(|claim_label| {
        TacticTiming::new(
            claim_label,
            indexed.index,
            indexed.source_index,
            &indexed.tactic,
            statement_index,
        )
    });
    let _origin = crate::surface::proof::timing::trace_origin(&indexed.tactic);
    let checkpoint = proof.checkpoint();
    let next = if matches!(indexed.tactic, ProofTactic::CloseInvariants) {
        proof
            .driver()
            .apply_close_invariants_body(&[ProofTactic::Solve], None, true)?
    } else if let Some(step) = SourceContext::ExecutionFrontier.leaf_step(&indexed.tactic) {
        proof.driver().apply_step_at(step, indexed.source_index)?
    } else if let ProofTactic::StepProved {
        step,
        proof: step_proof,
    } = &indexed.tactic
    {
        apply_source_step_proofs(&proof, step, step_proof, indexed.index)?
    } else if let ProofTactic::CloseInvariantsBy(body) = &indexed.tactic {
        proof
            .driver()
            .apply_close_invariants_body(body, None, true)?
    } else if let ProofTactic::Choose(choice) = &indexed.tactic {
        proof
            .driver()
            .apply_step_at(ProofStep::Choose(choice.clone()), indexed.source_index)?
    } else if let ProofTactic::LetSatisfy(binding) = &indexed.tactic {
        proof
            .driver()
            .apply_step_at(ProofStep::LetSatisfy(binding.clone()), indexed.source_index)?
    } else if let Some(applied) = source_application(&proof, &indexed.tactic, apply_written_theorem)
    {
        applied?
    } else if let Some(have) = frontier_have(&indexed.tactic) {
        let check = || {
            let nested = proof.driver().open_source_have(have)?;
            let goal = nested.goal().cloned();
            let mut failed_check = None;
            let selected = solve_nested_have(nested, have, &mut failed_check)
                .map_err(|error| {
                    source_have_error(
                        &proof,
                        have,
                        indexed.index,
                        goal.as_ref(),
                        Some(error),
                        false,
                    )
                })?
                .ok_or_else(|| {
                    source_have_error(
                        &proof,
                        have,
                        indexed.index,
                        goal.as_ref(),
                        failed_check.take(),
                        true,
                    )
                })?;
            selected.join()
        };
        if matches!(have.proposition, SyntaxProposition::Implies(..))
            && proof.facts().assumptions().has_guarded_read_watches()
        {
            let (result, skipped) = crate::kernel::with_guarded_read_selection(check);
            if result.is_err() && skipped && !crate::instrumentation::deadline_exceeded() {
                // The proof may use an unselected equality implicitly. Check its
                // original body from the same parent with ordinary propagation.
                check()?
            } else {
                result?
            }
        } else {
            check()?
        }
    } else if let ProofTactic::ExecuteUntil(point) = &indexed.tactic {
        match crate::surface::proof::smart_execution::execute_until(&proof, point)? {
            Some((executed, _)) => executed,
            None => {
                // An arm of `branch` that does not return ends at the C
                // `if`'s shared continuation; the code after the `if` runs
                // after the arms join, so no target past it is in reach.
                let message = if proof.execution().is_some_and(|execution| {
                    execution.core.frontier.region == ExecutionRegionKind::BranchArm
                }) {
                    "`step_until` cannot step past the end of this `branch` arm: an arm that does not return stops at the C `if`'s shared continuation; write the steps after the `branch`, or split with a proof `if` before the C when each path needs its own work"
                } else {
                    "`step_until` found no checked step from this frontier"
                };
                return Err(proof.step_error(message));
            }
        }
    } else if matches!(indexed.tactic, ProofTactic::SmartExecute) {
        match crate::kernel::search::ProofSearch::try_execute_to_exit(&(proof))? {
            Some(executed) => executed,
            None => {
                // Terminal arms can succeed above. A continuing arm cannot
                // consume its parent's continuation to reach function exit.
                let message = if !proof.is_at_function_exit()
                    && proof.execution().is_some_and(|execution| {
                        execution.core.frontier.region == ExecutionRegionKind::BranchArm
                    }) {
                    "the implicit tail cannot reach function exit from a continuing branch arm; an arm of `branch` must stop at the shared continuation"
                } else {
                    "the implicit tail found no checked path from this frontier to function exit"
                };
                return Err(proof.step_error(message));
            }
        }
    } else if let ProofTactic::Loop(clause) = &indexed.tactic {
        // A frontier-local loop is one checked operation; its expansion
        // capture and surface record are handled inside the operation.
        proof.apply_frontier_local_loop(
            expansion_capture.as_deref_mut(),
            clause,
            indexed.index,
            indexed.source_index,
        )?
    } else {
        return decline();
    };
    // Observe the source tactic's limit before its timing scope ends, so a
    // completed checked operation cannot hand control to a later tactic after
    // exhausting its own budget. The stopped tactic has no accepted successor;
    // retain its checked predecessor just as an operation refusal does.
    check_verification_deadline().map_err(|error| proof.attach_step_diagnostic(error))?;
    // Generated certificates retain the source index of the smart operation
    // that produced them. Their nested steps are part of that operation's
    // already-recorded branch certificate, not independent expansions of the
    // same source occurrence.
    if indexed.source_index != owning_source_index
        && !matches!(indexed.tactic, ProofTactic::Loop(_))
        && let Some(site) = proof_site
        && capture_selects_source(expansion_capture.as_deref(), site, indexed.source_index)
    {
        let certificate = next.certificate_since(&checkpoint)?;
        record_proof_site_tactic_expansion(
            expansion_capture,
            site,
            indexed.source_index,
            &certificate.to_proof_tactics(),
        );
    }
    Ok(Ok(next))
}

/// With the implicit closer off, as an expanded proof is checked cold, the
/// implicit tail runs no C: a script that stops with C left is refused.
fn refuse_implicit_tail_when_disabled(proof: &Proof<'_>) -> Result<(), ClickError> {
    if crate::surface::proof::proof_object::implicit_solve_disabled() {
        return Err(proof.step_error(
            "the script stops with C left to run, and the implicit tail is off: write the remaining steps",
        ));
    }
    Ok(())
}

/// A written closer may finish an impossible path at its current frontier.
fn close_refuted_execution_path<'a>(
    proof: &Proof<'a>,
    indexed: &IndexedTactic,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Result<Option<Proof<'a>>, ClickError> {
    if !matches!(
        indexed.tactic,
        ProofTactic::Close | ProofTactic::CloseUnreachable
    ) {
        return Ok(None);
    }
    let Some(closed) = proof.try_close_refuted_frontier(indexed.source_index)? else {
        return Ok(None);
    };
    if indexed.source_index != owning_source_index
        && let Some(site) = proof_site
        && capture_selects_source(expansion_capture.as_deref(), site, indexed.source_index)
    {
        record_proof_site_tactic_expansion(
            expansion_capture,
            site,
            indexed.source_index,
            &[ProofTactic::CloseUnreachable],
        );
    }
    Ok(Some(closed))
}

/// Advances the checked linear prefix following a structural branch. Every
/// accepted explicit or smart operation returns the next Proof directly; the
/// first unsupported tactic and its suffix remain untouched for the
/// compatibility driver. A smart miss rejects the whole candidate path, so
/// the caller can fall back from its unchanged root context.
fn advance_checked_linear_continuation<'a>(
    mut proof: Proof<'a>,
    continuation: &InternalProofNode,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    timing_claim_label: Option<&str>,
) -> Driven<(Proof<'a>, Vec<IndexedTactic>)> {
    let Some(tactics) = linear_execution_tactics(continuation) else {
        return decline();
    };
    for (offset, indexed) in tactics.iter().enumerate() {
        if !matches!(indexed.tactic, ProofTactic::ImplicitSolve)
            && let Some(tactic) = proof
                .execution()
                .and_then(|execution| execution.presentation.finished_execution_split)
        {
            return Err(proof
                .at_source_tactic(indexed.source_index)
                .no_split_continuation(tactic));
        }
        if !matches!(indexed.tactic, ProofTactic::ImplicitSolve)
            && proof
                .execution()
                .is_some_and(|execution| execution.presentation.finished_by_loop_guard)
        {
            return Err(proof
                .at_source_tactic(indexed.source_index)
                .step_error("the loop's finishing guard leaves no continuation for this tactic"));
        }
        if let Some(closed) = close_refuted_execution_path(
            &proof,
            indexed,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        )? {
            return Ok(Ok((closed, Vec::new())));
        }
        // The implicit tail runs the remaining C before closing outcome goals.
        if matches!(indexed.tactic, ProofTactic::ImplicitSolve) && !proof.is_at_function_exit() {
            check_verification_deadline()?;
            proof = proof.start_source_tactic(indexed.source_index)?;
            refuse_implicit_tail_when_disabled(&proof)?;
            let execute = IndexedTactic {
                index: indexed.index,
                source_index: indexed.source_index,
                tactic: ProofTactic::SmartExecute,
            };
            proof = driven!(apply_frontier_source_tactic(
                proof,
                &execute,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                timing_claim_label,
            ));
            return Ok(Ok((proof, tactics[offset..].to_vec())));
        }
        if !SourceContext::ExecutionFrontier.admits(&indexed.tactic) {
            return Ok(Ok((proof, tactics[offset..].to_vec())));
        }
        check_verification_deadline()?;
        // Every source driver starts a tactic with an empty step delta.
        proof = proof.start_source_tactic(indexed.source_index)?;
        // Once the common execution has returned, proposition and resource
        // operations are interpreted once per concrete outcome. In
        // particular, `result` has no single value on this joined Proof.
        if proof.is_at_function_exit() {
            return Ok(Ok((proof, tactics[offset..].to_vec())));
        }
        let next = driven!(apply_frontier_source_tactic(
            proof,
            indexed,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            timing_claim_label,
        ));
        proof = next;
        // A checked function frame closes the execution-frontier portion of
        // this continuation. Later tactics are ordered outcome operations:
        // in particular, a `have` may name the path-local `result`, which has
        // no single lowering on the joined execution Proof. Return that suffix
        // to the post-execution driver instead of treating it as another
        // execution-frontier transition.
    }
    Ok(Ok((proof, Vec::new())))
}

/// Checks one flat function proof on a single persistent `Proof` lineage.
/// The source shape excludes structural proof branches, resource scopes, and
/// loop regions. Execution operations advance the frontier immediately;
/// result-aware suffix operations are retained only as source-order metadata
/// and are applied to the typed outcome goals during finalization. The exact
/// empty-frame transport segment owns its continuation transactionally, so
/// its smart statement steps may use the indexed selector without exporting a
/// partial descendant; other direct and compatibility callers retain the
/// narrower standalone-step policy.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface::proof) fn try_check_flat_function_proof<'a>(
    execution: &ExecutionProofState,
    pure_facts: &PureFactList,
    constants: &ExecutionProofConstants,
    program: &InternalProofNode,
    generated_by_source_index: Option<usize>,
    expansion_capture: Option<&mut ExpansionCapture>,
    function_block: &'a FunctionBlock,
    parsed_function: &'a crate::languages::interface::ImportedFunction,
    claim_label: &'a crate::surface::ClaimId,
    function_environment: &'a ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'a>,
    resource_environment: &'a ResourceEnvironment,
    theorem_environment: &'a TheoremEnvironment,
    function: &'a ProgramFunction,
    arguments: &'a [ProgramExpression],
) -> Driven<Proof<'a>> {
    // A retained proof or a terminal error publishes what the driver
    // captured; only a decline (`Ok(None)`) leaves the cursor untouched.
    let mut staged = expansion_capture.as_deref().cloned();
    let result = try_check_flat_function_proof_inner(
        execution,
        pure_facts,
        constants,
        program,
        generated_by_source_index,
        &mut staged,
        function_block,
        parsed_function,
        claim_label,
        function_environment,
        spec_definitions,
        resource_environment,
        theorem_environment,
        function,
        arguments,
    );
    if !matches!(result, Ok(Err(_)))
        && let (Some(expansion_capture), Some(staged)) = (expansion_capture, staged)
    {
        *expansion_capture = staged;
    }
    result
}

#[allow(clippy::too_many_arguments)]
fn try_check_flat_function_proof_inner<'a>(
    execution: &ExecutionProofState,
    pure_facts: &PureFactList,
    constants: &ExecutionProofConstants,
    program: &InternalProofNode,
    generated_by_source_index: Option<usize>,
    staged_expansion_capture: &mut Option<ExpansionCapture>,
    function_block: &'a FunctionBlock,
    parsed_function: &'a crate::languages::interface::ImportedFunction,
    claim_label: &'a crate::surface::ClaimId,
    function_environment: &'a ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'a>,
    resource_environment: &'a ResourceEnvironment,
    theorem_environment: &'a TheoremEnvironment,
    function: &'a ProgramFunction,
    arguments: &'a [ProgramExpression],
) -> Driven<Proof<'a>> {
    let Some(tactics) = linear_execution_tactics(program) else {
        return decline();
    };
    if tactics.is_empty() {
        return decline();
    }
    let root = Proof::for_execution_frontier(
        claim_label,
        tactics[0].index,
        execution.clone(),
        pure_facts.clone(),
        constants.clone(),
        function_block,
        function,
        parsed_function,
        arguments,
        function_environment,
        resource_environment,
        spec_definitions,
        theorem_environment,
    );
    let (mut proof, remaining) = driven!(advance_checked_linear_continuation(
        root,
        program,
        staged_expansion_capture.as_mut(),
        constants.proof_site.as_ref(),
        generated_by_source_index.unwrap_or(usize::MAX),
        Some(claim_label.as_str()),
    ));
    check_verification_deadline()?;
    if !proof.is_at_function_exit() {
        if remaining.is_empty()
            && let Some(error) = proof.unfinished_callback_script_error()
        {
            return Err(error);
        }
        if let Some((indexed, reason)) = remaining.first().and_then(|indexed| {
            pre_exit_outcome_tactic_error(&proof, &indexed.tactic).map(|reason| (indexed, reason))
        }) {
            return Err(proof
                .at_source_tactic(indexed.source_index)
                .step_error(reason)
                .with_failed_tactic(tactic_name(&indexed.tactic)));
        }
        return decline();
    }
    for indexed in remaining {
        check_verification_deadline()?;
        let next = driven!(defer_post_exit_outcome_tactic(
            proof,
            &indexed,
            staged_expansion_capture.as_mut()
        ));
        proof = next;
    }
    Ok(Ok(proof))
}

/// Checks one function proof containing supported top-level resource scopes
/// and execution branches without exporting any checked structure back into
/// parallel semantic state. Linear prefixes, structural bodies and joins,
/// intervening continuations, the frame, and the outcome suffix remain one
/// persistent Proof lineage; a miss publishes neither semantic state nor
/// expansion metadata.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface::proof) fn try_check_structural_function_proof<'a>(
    execution: &ExecutionProofState,
    pure_facts: &PureFactList,
    constants: &ExecutionProofConstants,
    program: &InternalProofNode,
    generated_by_source_index: Option<usize>,
    expansion_capture: Option<&mut ExpansionCapture>,
    function_block: &'a FunctionBlock,
    parsed_function: &'a crate::languages::interface::ImportedFunction,
    claim_label: &'a crate::surface::ClaimId,
    function_environment: &'a ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'a>,
    resource_environment: &'a ResourceEnvironment,
    theorem_environment: &'a TheoremEnvironment,
    function: &'a ProgramFunction,
    arguments: &'a [ProgramExpression],
) -> Driven<Proof<'a>> {
    // The linear driver owns these scripts. Running them here would execute
    // their entire prefix only to decline for lack of structural tactics,
    // forcing the caller to check the same execution again in the linear driver.
    if linear_execution_tactics(program).is_some() {
        return decline();
    }
    // A retained proof or a terminal error publishes what the driver
    // captured; only a decline (`Ok(None)`) leaves the cursor untouched.
    let mut staged = expansion_capture.as_deref().cloned();
    let result = try_check_structural_function_proof_inner(
        execution,
        pure_facts,
        constants,
        program,
        generated_by_source_index,
        &mut staged,
        function_block,
        parsed_function,
        claim_label,
        function_environment,
        spec_definitions,
        resource_environment,
        theorem_environment,
        function,
        arguments,
    );
    if !matches!(result, Ok(Err(_)))
        && let (Some(expansion_capture), Some(staged)) = (expansion_capture, staged)
    {
        *expansion_capture = staged;
    }
    result
}

/// A terminal closer after a proof-only prefix can refute its case at the
/// split's program point. Check the arm on its own frontier before running
/// the surviving sibling.
#[allow(clippy::too_many_arguments)]
fn try_advance_refuted_case_split<'a>(
    split: &Proof<'a>,
    record: &ExecutionProofCaseSplit<'a>,
    branches: [&InternalProofNode; 2],
    ensuring: Option<&[ProofAssertion]>,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<Option<Proof<'a>>> {
    for (index, arm) in branches.iter().enumerate() {
        let written = refuting_arm_prefix(arm);
        let Some((bridge, last)) = written else {
            continue;
        };
        let scoped = split.focus_execution_if_arm(record, index == 0)?;
        let mut staged = expansion_capture.as_deref().cloned();
        let refuted = driven!(advance_refuting_bridge(
            scoped,
            bridge,
            staged.as_mut(),
            proof_site,
            owning_source_index,
        ));
        let source_index = last.source_index;
        if !refuted.facts().holds_false() || refuted.is_at_function_exit() {
            continue;
        }
        let closed = close_refuted_arm(&refuted, source_index)?;
        if source_index != owning_source_index
            && let Some(site) = proof_site
            && capture_selects_source(staged.as_ref(), site, source_index)
        {
            record_proof_site_tactic_expansion(
                staged.as_mut(),
                site,
                source_index,
                &[ProofTactic::CloseUnreachable],
            );
        }
        let live = closed
            .focus_execution_if_arm(record, index != 0)?
            .retain_case_after_sibling_refutation(record, &refuted)?;
        if let (Some(capture), Some(staged)) = (expansion_capture.as_deref_mut(), staged) {
            *capture = staged;
        }
        let advanced = driven!(advance_focused_execution_region_with_branch_continuation(
            live,
            enclosing_record,
            branches[1 - index],
            expansion_capture,
            proof_site,
            owning_source_index,
            depth + 1,
            None,
        ));
        return Ok(Ok(Some(advanced.join_after_case_refutation(
            record,
            ensuring.map(<[_]>::to_vec),
        )?)));
    }
    Ok(Ok(None))
}

/// A terminal logical arm has its own implicit execution tail.
fn finish_terminal_if_arm(proof: Proof<'_>) -> Driven<Proof<'_>> {
    if proof.is_at_function_exit() {
        return Ok(Ok(proof));
    }
    refuse_implicit_tail_when_disabled(&proof)?;
    let execute = IndexedTactic {
        index: 0,
        source_index: 0,
        tactic: ProofTactic::SmartExecute,
    };
    apply_frontier_source_tactic(proof, &execute, None, None, 0, None)
}

/// Read the arm's own sequence. A marker in a nested arm belongs to that
/// split, while a marker after a completed scope still belongs to this arm.
fn direct_finish_site(mut region: &InternalProofNode) -> Option<usize> {
    loop {
        if let InternalProofNode::Linear { tactics, .. } = region
            && let Some(step) = tactics
                .iter()
                .find(|step| matches!(step.tactic, ProofTactic::Finish))
        {
            return Some(step.source_index);
        }
        region = region.continuation()?;
    }
}

fn edit_direct_finish(
    mut region: &mut InternalProofNode,
    site: usize,
    edit: impl FnOnce(&mut Vec<IndexedTactic>, &mut Box<InternalProofNode>, usize),
) {
    loop {
        if let InternalProofNode::Linear {
            tactics,
            continuation,
        } = region
            && let Some(position) = tactics.iter().position(|step| {
                step.source_index == site && matches!(step.tactic, ProofTactic::Finish)
            })
        {
            edit(tactics, continuation, position);
            return;
        }
        region = region
            .continuation_mut()
            .expect("the arm owns this finish marker");
    }
}

/// Whether no path through `arm` reaches its split's join: it writes
/// `finish()`, or it ends in a split with nothing after it whose arms all
/// finish in turn.
fn every_path_finishes(arm: &InternalProofNode) -> bool {
    if direct_finish_site(arm).is_some() {
        return true;
    }
    let mut node = arm;
    loop {
        node = match node {
            InternalProofNode::Linear { continuation, .. }
            | InternalProofNode::Open { continuation, .. } => continuation,
            InternalProofNode::If {
                then_branch,
                else_branch,
                continuation,
                ..
            }
            | InternalProofNode::Cases {
                then_branch,
                else_branch,
                continuation,
                ..
            }
            | InternalProofNode::Branch {
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                return ends_after_split(continuation)
                    && every_path_finishes(then_branch)
                    && every_path_finishes(else_branch);
            }
            InternalProofNode::Match {
                arms, continuation, ..
            } => {
                return ends_after_split(continuation) && arms.iter().all(every_path_finishes);
            }
            InternalProofNode::Done
            | InternalProofNode::CallOutcomes { .. }
            | InternalProofNode::SwitchBranch { .. } => return false,
        };
    }
}

fn split_direct_finish(
    region: &InternalProofNode,
    site: usize,
    skip: usize,
) -> (InternalProofNode, InternalProofNode) {
    let mut prefix = region.clone();
    if skip != 0 {
        let InternalProofNode::Linear { tactics, .. } = &mut prefix else {
            unreachable!("only a leading linear tactic can already be checked");
        };
        tactics.drain(..skip);
    }
    let mut suffix = InternalProofNode::Done;
    edit_direct_finish(&mut prefix, site, |tactics, continuation, position| {
        let after = tactics.split_off(position + 1);
        tactics.pop();
        suffix = InternalProofNode::Linear {
            tactics: after,
            continuation: std::mem::replace(continuation, Box::new(InternalProofNode::Done)),
        };
    });
    (prefix, suffix)
}

enum FinishRoute<'r, 'a> {
    Branch(&'r ExecutionSplit<'a>),
    Dispatch,
    Scoped,
}

/// A direct finishing arm runs its own tactics, then uses the ordinary
/// proof tail to prove the enclosing function's goals.
fn advance_finishing_function_arm<'a>(
    proof: Proof<'a>,
    route: FinishRoute<'_, 'a>,
    region: &InternalProofNode,
    finish: usize,
    skip: usize,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<Proof<'a>> {
    let (prefix, suffix) = split_direct_finish(region, finish, skip);
    let proof = driven!(advance_focused_execution_region(
        proof,
        match route {
            FinishRoute::Branch(record) => Some(record),
            _ => None,
        },
        &prefix,
        expansion_capture.as_deref_mut(),
        proof_site,
        owning_source_index,
        depth,
    ));
    let proof = match route {
        FinishRoute::Branch(record) => proof
            .at_source_tactic(finish)
            .finish_source_branch_arm(record)?,
        FinishRoute::Dispatch => proof.retain_proposition_arm_finish(),
        // The resource scope already routes the private continuation.
        FinishRoute::Scoped => proof,
    };
    let proof = driven!(advance_focused_execution_region(
        proof,
        None,
        &suffix,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
    ));
    finish_terminal_if_arm(proof)
}

/// The false-guard cursor already left the loop. Run the private suffix
/// from that point using ordinary execution and deferred contract checking.
pub(in crate::surface::proof) fn advance_finishing_loop_guard<'a>(
    proof: Proof<'a>,
    tactics: &[ProofTactic],
    source_index: usize,
    capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
) -> Result<Proof<'a>, ClickError> {
    let region = build_internal_proof_from_source_index(tactics, source_index)?;
    let declined = || {
        ClickError::new("`otherwise` did not advance its finishing arm to an enclosing proof goal")
    };
    let proof = advance_focused_execution_region(
        proof,
        None,
        &region,
        capture,
        proof_site,
        source_index,
        0,
    )?
    .map_err(|_| declined())?;
    finish_terminal_if_arm(proof)?.map_err(|_| declined())
}

/// An implicit interface can join two arms at the same live frontier.
fn same_live_execution_point(left: &Proof<'_>, right: &Proof<'_>) -> bool {
    !left.is_at_function_exit()
        && !right.is_at_function_exit()
        && left
            .execution()
            .zip(right.execution())
            .is_some_and(|(left, right)| {
                left.core
                    .frontier
                    .at_same_program_point(&right.core.frontier)
            })
}

/// Runs a logical split and joins its live arms at their checked program
/// point. A returned or explicitly finished arm completes its own proof.
#[allow(clippy::too_many_arguments)]
fn advance_case_split_arms<'a>(
    split: Proof<'a>,
    record: &ExecutionProofCaseSplit<'a>,
    ensuring: Option<&[ProofAssertion]>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
    consumed_leading_steps: bool,
    function_continuation: Option<&InternalProofNode>,
    require_join: bool,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool)> {
    let arms = [then_branch, else_branch];
    let finishes = if function_continuation.is_some() {
        arms.map(direct_finish_site)
    } else {
        [None; 2]
    };
    if !consumed_leading_steps && finishes == [None; 2] {
        let refuted = driven!(try_advance_refuted_case_split(
            &split,
            record,
            [then_branch, else_branch],
            ensuring,
            enclosing_record,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            depth,
        ));
        if let Some(proof) = refuted {
            if !split.is_at_function_exit() && proof.is_at_function_exit() {
                let tactic = if record.is_cases() { "cases" } else { "if" };
                if function_continuation.is_some_and(|tail| !ends_after_split(tail)) {
                    return Err(split.no_split_continuation(tactic));
                }
                return Ok(Ok((proof.finish_execution_split(tactic)?, true)));
            }
            return Ok(Ok((proof, false)));
        }
    }

    let parent = split.clone();
    let mut advanced = split;
    let mut first_arm = None;
    for ((take_then, branch), finish) in [(true, then_branch), (false, else_branch)]
        .into_iter()
        .zip(finishes)
    {
        let focused = advanced.focus_execution_if_arm(record, take_then)?;
        let next = if let Some(finish) = finish {
            advance_finishing_function_arm(
                focused,
                FinishRoute::Dispatch,
                branch,
                finish,
                usize::from(consumed_leading_steps),
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
            )?
        } else if consumed_leading_steps {
            advance_focused_execution_region_after_leading_tactic(
                focused,
                enclosing_record,
                branch,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
            )?
        } else {
            advance_focused_execution_region(
                focused,
                enclosing_record,
                branch,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
            )?
        };
        let next = match next {
            Ok(next) => next,
            Err(decline) => return Ok(Err(decline)),
        };
        if take_then {
            first_arm = Some(next.clone());
        }
        advanced = next;
    }

    let first_arm = first_arm.expect("a logical split checks its first arm");
    if require_join
        && (first_arm.is_at_region_boundary()
            || advanced.is_at_region_boundary()
            || !same_live_execution_point(&first_arm, &advanced))
    {
        // A completed iteration is already a checked loop-rule leaf.
        // It cannot be consumed by a second frontier join.
        return decline();
    }
    let live = ContinuingArms::after_exits(
        first_arm.is_at_function_exit(),
        advanced.is_at_function_exit(),
    );
    if let Some(continuation) = function_continuation
        && !parent.is_at_function_exit()
        && live != ContinuingArms::Both
    {
        if let ContinuingArms::Only(first) = live {
            let mut continuing = advanced
                .focus_execution_if_arm(record, first)?
                .restore_branch_local_scope_from(&parent);
            if let Some(assertions) = ensuring {
                continuing = continuing.check_sole_arm_interface(assertions)?;
            }
            advanced = driven!(advance_focused_execution_region(
                continuing,
                None,
                continuation,
                expansion_capture,
                proof_site,
                owning_source_index,
                depth + 1,
            ));
            if !advanced.is_at_function_exit() {
                return decline_short_of_exit();
            }
        }
        let tactic = if record.is_cases() { "cases" } else { "if" };
        if live == ContinuingArms::Neither && !ends_after_split(continuation) {
            return Err(parent.no_split_continuation(tactic));
        }
        let joined = advanced
            .join_focused_execution_if_terminal(record)?
            .finish_execution_split(tactic)?;
        if let ContinuingArms::Only(first) = live {
            joined.note_trace_join_continuation_arm(Some(usize::from(!first)));
        }
        return Ok(Ok((joined, true)));
    }
    let joined = driven!(join_execution_case_arms(
        &parent, first_arm, advanced, record, ensuring
    ));
    Ok(Ok((joined, false)))
}

fn join_execution_case_arms<'a>(
    owner: &Proof<'a>,
    first_arm: Proof<'a>,
    advanced: Proof<'a>,
    record: &ExecutionProofCaseSplit<'a>,
    ensuring: Option<&[ProofAssertion]>,
) -> Driven<Proof<'a>> {
    if same_live_execution_point(&first_arm, &advanced) {
        return Ok(Ok(advanced.join_focused_execution_if_interface(
            record,
            ensuring.unwrap_or_default().to_vec(),
        )?));
    }
    let tactic = if record.is_cases() { "cases" } else { "if" };
    if first_arm.is_at_function_exit() && advanced.is_at_function_exit() {
        return Ok(Ok(advanced
            .join_focused_execution_if_terminal(record)?
            .finish_execution_split(tactic)?));
    }
    Err(owner
        .step_error(format!(
            "the arms of this proof `{tactic}` end at different program points, so they cannot rejoin"
        ))
        .with_failed_tactic(tactic)
        .with_proof_refusal(ProofRefusal::Tactic))
}

#[allow(clippy::too_many_arguments)]
fn try_check_structural_function_proof_inner<'a>(
    execution: &ExecutionProofState,
    pure_facts: &PureFactList,
    constants: &ExecutionProofConstants,
    program: &InternalProofNode,
    generated_by_source_index: Option<usize>,
    staged_expansion_capture: &mut Option<ExpansionCapture>,
    function_block: &'a FunctionBlock,
    parsed_function: &'a crate::languages::interface::ImportedFunction,
    claim_label: &'a crate::surface::ClaimId,
    function_environment: &'a ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'a>,
    resource_environment: &'a ResourceEnvironment,
    theorem_environment: &'a TheoremEnvironment,
    function: &'a ProgramFunction,
    arguments: &'a [ProgramExpression],
) -> Driven<Proof<'a>> {
    let proof_site = constants.proof_site.clone();
    let owning_source_index = generated_by_source_index.unwrap_or(usize::MAX);
    let mut proof = Proof::for_execution_frontier(
        claim_label,
        internal_proof_first_index(program).ok_or_else(|| {
            ClickError::new(format!("`{claim_label}` has no structural proof tactics"))
        })?,
        execution.clone(),
        pure_facts.clone(),
        constants.clone(),
        function_block,
        function,
        parsed_function,
        arguments,
        function_environment,
        resource_environment,
        spec_definitions,
        theorem_environment,
    );
    let mut current = program;
    let mut remaining = Vec::new();
    let mut saw_structure = false;
    loop {
        if proof.ends_with_frontier_close() {
            saw_structure = true;
            break;
        }
        // A written `match`, `if`, `cases`, or `branch` is a control tactic:
        // its own planning and joins charge its budget, not the enclosing one.
        let _node_scope = TacticTiming::structural_node(
            proof.claim_label().as_str(),
            current,
            proof.execution_frontier_index().unwrap_or_default(),
        );
        match current {
            InternalProofNode::Match {
                index,
                source_index,
                proof_match,
                arms,
                continuation,
                ..
            } => {
                if proof.is_at_function_exit()
                    && let Ok(deferred) = defer_post_execution_match(
                        proof.clone(),
                        *index,
                        *source_index,
                        proof_match,
                        arms,
                        continuation,
                        staged_expansion_capture.as_mut(),
                    )?
                {
                    proof = deferred;
                    saw_structure = true;
                    current = continuation;
                    continue;
                }
                proof = proof.with_execution_tactic_index(*index)?;
                let (next, used_continuation) = driven!(advance_prepared_execution_match(
                    proof.prepare_execution_match(
                        proof_match.ensuring.is_some()
                            || arms.iter().any(|arm| direct_finish_site(arm).is_some()),
                        *source_index,
                    )?,
                    proof_match,
                    arms,
                    Some(continuation),
                    false,
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    owning_source_index,
                    0,
                ));
                proof = next;
                saw_structure = true;
                current = if used_continuation {
                    &DONE_PROOF
                } else {
                    continuation
                };
            }
            InternalProofNode::Cases {
                index,
                source_index,
                disjunction,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            } => {
                if proof.is_at_function_exit() {
                    proof = driven!(defer_post_execution_case_split(
                        proof,
                        *index,
                        *source_index,
                        disjunction,
                        true,
                        ensuring.as_deref(),
                        then_branch,
                        else_branch,
                        continuation,
                        staged_expansion_capture.as_mut(),
                    ));
                    saw_structure = true;
                    current = continuation;
                    continue;
                }
                proof = proof.with_execution_tactic_index(*index)?;
                proof = proof.prepare_entry_interface()?;
                proof = prove_execution_disjunction(&proof, disjunction)?;
                let (joined, consumed) = driven!(advance_execution_cases(
                    proof,
                    disjunction,
                    ensuring.as_deref(),
                    then_branch,
                    else_branch,
                    Some(continuation),
                    None,
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    owning_source_index,
                    0,
                ));
                proof = joined;
                saw_structure = true;
                current = if consumed { &DONE_PROOF } else { continuation };
            }
            InternalProofNode::Done => break,
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                let linear = InternalProofNode::Linear {
                    tactics: tactics.clone(),
                    continuation: Box::new(InternalProofNode::Done),
                };
                let (advanced, unconsumed) = driven!(advance_checked_linear_continuation(
                    proof,
                    &linear,
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    generated_by_source_index.unwrap_or(usize::MAX),
                    Some(claim_label.as_str()),
                ));
                proof = advanced;
                if !unconsumed.is_empty() {
                    if matches!(continuation.as_ref(), InternalProofNode::Done) {
                        remaining = unconsumed;
                        break;
                    }
                    // Post-exit outcome tactics from this linear run precede
                    // more structure (a post-execution `if`). Defer them onto
                    // the exit Proof in order, then process the continuation.
                    for indexed in &unconsumed {
                        let next = driven!(defer_post_exit_outcome_tactic(
                            proof,
                            indexed,
                            staged_expansion_capture.as_mut(),
                        ));
                        proof = next;
                    }
                    saw_structure = true;
                }
                current = continuation;
            }
            InternalProofNode::Open {
                index,
                source_index,
                resource,
                body,
                continuation,
            } => {
                saw_structure = true;
                if proof.is_at_function_exit() {
                    let open = post_execution_open(&proof, *index, *source_index, resource, body)?;
                    proof = proof.defer_post_execution_source_tactic(
                        *index,
                        *source_index,
                        open,
                        staged_expansion_capture.as_mut(),
                    )?;
                    current = continuation;
                    continue;
                }
                proof = proof.with_execution_tactic_index(*index)?;
                let scope = proof.begin_open(resource.clone(), *source_index)?;
                let scope = match driven!(advance_named_open_split(
                    &scope,
                    body,
                    continuation,
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    owning_source_index,
                )) {
                    Some(ScopedSplitAdvance::Terminal(terminal)) => {
                        proof = terminal;
                        current = &DONE_PROOF;
                        continue;
                    }
                    Some(ScopedSplitAdvance::Scope(scope)) => scope,
                    None => driven!(advance_checked_open_scope(
                        scope,
                        body,
                        staged_expansion_capture.as_mut(),
                        proof_site.as_ref(),
                        owning_source_index,
                    )),
                };
                proof = scope.driver().complete_scope()?;
                current = continuation;
            }
            InternalProofNode::Branch {
                index,
                source_index,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            } => {
                let selected_source_index = proof_site.as_ref().and_then(|site| {
                    selected_tactic_index_for_site(staged_expansion_capture.as_ref(), site)
                });
                let capture_in_continuation = selected_source_index.is_some_and(|wanted| {
                    internal_proof_contains_source_index(continuation, wanted)
                });
                let capture_in_nested_branch = selected_source_index.is_some_and(|wanted| {
                    checked_execution_region_contains_source(then_branch, wanted)
                        || checked_execution_region_contains_source(else_branch, wanted)
                });
                if !selected_source_index.is_none_or(|wanted| {
                    wanted <= *source_index || capture_in_continuation || capture_in_nested_branch
                }) {
                    return decline();
                }
                if let Err(decline) = check_execution_region_depth(then_branch, 0)
                    .and_then(|()| check_execution_region_depth(else_branch, 0))
                {
                    return Ok(Err(decline));
                }
                let (advanced, _, certificate, consumed_continuation) =
                    driven!(try_advance_checked_execution_branch(
                        proof.at_source_tactic(*source_index),
                        *index,
                        ensuring,
                        then_branch,
                        else_branch,
                        continuation,
                        staged_expansion_capture.as_mut(),
                        proof_site.as_ref(),
                        owning_source_index,
                        0,
                    ));
                proof = advanced;
                saw_structure = true;
                if !capture_in_continuation
                    && !capture_in_nested_branch
                    && let Some(site) = proof_site.as_ref()
                {
                    record_proof_site_tactic_expansion(
                        staged_expansion_capture.as_mut(),
                        site,
                        *source_index,
                        &certificate
                            .expect("an expansion request retains the branch certificate")
                            .to_proof_tactics(),
                    );
                }
                current = if consumed_continuation {
                    &DONE_PROOF
                } else {
                    continuation
                };
            }
            InternalProofNode::SwitchBranch {
                index,
                source_index,
                branch,
                continuation,
            } => {
                let (advanced, consumed) = driven!(advance_switch_branch(
                    proof,
                    branch,
                    *index,
                    *source_index,
                    continuation,
                    None,
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    owning_source_index,
                    0,
                ));
                proof = advanced;
                saw_structure = true;
                current = if consumed { &DONE_PROOF } else { continuation };
            }
            InternalProofNode::CallOutcomes {
                index,
                ensuring,
                payload_bindings,
                returned_branch,
                threw_branch,
                continuation,
                ..
            } => {
                if proof.is_at_function_exit() {
                    return Err(proof.with_execution_tactic_index(*index)?.step_error(
                        "`outcomes` requires a maybe-throwing call at the execution frontier",
                    ));
                }
                let owner = proof.clone();
                let proof_at_call = proof.with_execution_tactic_index(*index)?;
                let Some((split, record)) =
                    proof_at_call.split_focused_call_outcomes(payload_bindings.clone())?
                else {
                    return decline();
                };
                let [returned, mut advanced] = driven!(advance_call_outcome_arms(
                    &owner,
                    split,
                    &record,
                    [returned_branch, threw_branch],
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    owning_source_index,
                    0,
                ));
                if same_live_execution_point(&returned, &advanced) {
                    proof = advanced
                        .join_focused_call_outcomes_interface(
                            &record,
                            ensuring.clone().unwrap_or_default(),
                        )?
                        .restore_execution_tactic_attribution(&owner)?;
                    saw_structure = true;
                    current = continuation;
                    continue;
                }
                let live = ContinuingArms::for_split(&advanced, &record);
                if let ContinuingArms::Only(first) = live {
                    // The arm that has left the function owes its own exit
                    // claims. Run the following proof on the sole continuing
                    // arm, where its facts remain available.
                    let mut continuing = advanced
                        .focus_split_arm(&record, first)?
                        .restore_branch_local_scope_from(&owner);
                    if let Some(assertions) = ensuring {
                        continuing = continuing
                            .check_named_sole_arm_interface("outcomes ensuring", assertions)?;
                    }
                    advanced = driven!(advance_focused_execution_region(
                        continuing,
                        None,
                        continuation,
                        staged_expansion_capture.as_mut(),
                        proof_site.as_ref(),
                        owning_source_index,
                        1,
                    ));
                }
                if !advanced.is_at_function_exit() {
                    return decline();
                }
                if live == ContinuingArms::Neither && !ends_after_split(continuation) {
                    return Err(owner.no_split_continuation("outcomes"));
                }
                proof = advanced
                    .join_focused_call_outcomes_terminal(&record)?
                    .finish_execution_split("outcomes")?
                    .restore_execution_tactic_attribution(&owner)?;
                saw_structure = true;
                current = &DONE_PROOF;
            }
            InternalProofNode::If {
                index,
                source_index,
                condition,
                ensuring,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                if proof.is_at_function_exit() {
                    proof = driven!(defer_post_execution_case_split(
                        proof,
                        *index,
                        *source_index,
                        condition,
                        false,
                        ensuring.as_deref(),
                        then_branch,
                        else_branch,
                        continuation,
                        staged_expansion_capture.as_mut(),
                    ));
                    saw_structure = true;
                    current = continuation;
                    continue;
                }
                proof = proof
                    .with_execution_tactic_index(*index)?
                    // The split's trace and refusals name the `if` itself, so
                    // `--trace-to` a line in one arm finds that arm.
                    .at_source_tactic(*source_index);
                // A following proof `if` can be the continuing arm of an
                // earlier return. Keep that continuation in this cursor:
                // the C branch route would recurse once per finished case.
                let branch_prefix = expanded_execution_if_has_branch_prefix(
                    then_branch,
                    else_branch,
                    ensuring.is_none(),
                );
                let expanded_steps = if branch_prefix || ensuring.is_none() {
                    match expanded_execution_if_steps(then_branch, else_branch) {
                        Ok(steps) => steps,
                        Err(decline) => return Ok(Err(decline)),
                    }
                } else {
                    None
                };
                if branch_prefix
                    && expanded_steps.is_none()
                    && proof.frontier_is_execution_branch(condition)?
                {
                    let owner = proof.clone();
                    let (split, record) = proof.split_focused_execution_branch()?;
                    if ensuring.is_none()
                        && matches!(continuation.as_ref(), InternalProofNode::Done)
                        && let Some(take_then) = record.sole_feasible_arm()
                    {
                        let arm = if take_then { then_branch } else { else_branch };
                        let (focused, remaining, arm_continuation) =
                            checked_expanded_execution_arm_prefix(
                                &split, &record, take_then, condition, arm,
                            )?;
                        if focused.is_at_region_boundary() {
                            let joined = focused
                                .join_focused_execution_split(&record, false, None)?
                                .restore_execution_tactic_attribution(&owner)?;
                            let next = driven!(advance_focused_execution_arm(
                                joined,
                                remaining,
                                staged_expansion_capture.as_mut(),
                                proof_site.as_ref(),
                                owning_source_index,
                            ));
                            proof = next;
                            saw_structure = true;
                            current = arm_continuation;
                            continue;
                        }
                    }
                    let arms = driven!(advance_checked_branch_arms(
                        split,
                        &record,
                        Some(condition),
                        ensuring,
                        then_branch,
                        else_branch,
                        continuation,
                        staged_expansion_capture.as_mut(),
                        proof_site.as_ref(),
                        owning_source_index,
                        0,
                    ));
                    proof = arms
                        .advanced
                        .join_focused_execution_split(&record, arms.empty, arms.join_interface)?
                        .restore_execution_tactic_attribution(&owner)?;
                    proof.note_trace_join_continuation_arm(arms.continuation_arm);
                    saw_structure = true;
                    current = if arms.consumed_continuation {
                        &DONE_PROOF
                    } else {
                        continuation
                    };
                    continue;
                }
                if ensuring.is_none()
                    && let Some((then_steps, else_steps)) = expanded_steps
                    && proof.frontier_is_execution_branch(condition)?
                {
                    proof = proof.driver().apply_expanded_execution_if(
                        condition,
                        &then_steps,
                        &else_steps,
                    )?;
                    saw_structure = true;
                    current = continuation;
                    continue;
                }
                proof = proof.prepare_entry_interface()?;
                let arm_steps = match (
                    execution_region_leading_tactic(then_branch),
                    execution_region_leading_tactic(else_branch),
                ) {
                    (Some(then_tactic), Some(else_tactic)) => match (
                        source_successor_if_arm_step(then_tactic),
                        source_successor_if_arm_step(else_tactic),
                    ) {
                        (Some(then_step), Some(else_step)) => Some([then_step, else_step]),
                        _ => None,
                    },
                    _ => None,
                };
                // An `ensuring` interface joins the arms where they end, so
                // their leading steps are not folded into the split.
                let arm_steps = arm_steps.filter(|_| ensuring.is_none());
                let product = if let Some(arm_steps) = arm_steps.as_ref() {
                    let exact = proof.driver().try_split_source_successor_if(
                        condition,
                        [
                            (arm_steps[0].0, arm_steps[0].1),
                            (arm_steps[1].0, arm_steps[1].1),
                        ],
                    )?;
                    if exact.is_some() {
                        record_source_successor_smart_expansions(
                            arm_steps,
                            staged_expansion_capture.as_mut(),
                            proof_site.as_ref(),
                            owning_source_index,
                        );
                    }
                    exact
                } else {
                    None
                };
                let consumed_leading_steps = product.is_some();
                let (split, record) = if let Some(split) = product {
                    split
                } else {
                    proof.split_focused_execution_if(condition.clone())?
                };
                let (joined, consumed) = driven!(advance_case_split_arms(
                    split,
                    &record,
                    ensuring.as_deref(),
                    then_branch,
                    else_branch,
                    consumed_leading_steps,
                    Some(continuation),
                    false,
                    None,
                    staged_expansion_capture.as_mut(),
                    proof_site.as_ref(),
                    owning_source_index,
                    0,
                ));
                proof = joined;
                saw_structure = true;
                current = if consumed { &DONE_PROOF } else { continuation };
            }
        }
    }
    check_verification_deadline()?;
    if !proof.is_at_function_exit() {
        if remaining.is_empty()
            && let Some(error) = proof.unfinished_callback_script_error()
        {
            return Err(error);
        }
        if let Some((indexed, reason)) = remaining.first().and_then(|indexed| {
            pre_exit_outcome_tactic_error(&proof, &indexed.tactic).map(|reason| (indexed, reason))
        }) {
            return Err(proof
                .at_source_tactic(indexed.source_index)
                .step_error(reason)
                .with_failed_tactic(tactic_name(&indexed.tactic)));
        }
        return decline();
    }
    if !saw_structure {
        return decline();
    }
    for indexed in remaining {
        check_verification_deadline()?;
        let next = driven!(defer_post_exit_outcome_tactic(
            proof,
            &indexed,
            staged_expansion_capture.as_mut()
        ));
        proof = next;
    }
    Ok(Ok(proof))
}

/// Defers one ordered outcome operation, written after the checked
/// execution reached function exit, onto the exit `Proof`. Outcome tactics
/// are deferred by their post-execution kind. `Ok(None)` declines; `Err` is a
/// terminal diagnostic.
fn defer_post_exit_outcome_tactic<'a>(
    proof: Proof<'a>,
    indexed: &IndexedTactic,
    expansion_capture: Option<&mut ExpansionCapture>,
) -> Driven<Proof<'a>> {
    if let Some(reason) = post_exit_execution_tactic_error(&indexed.tactic) {
        return Err(proof
            .at_source_tactic(indexed.source_index)
            .step_error(reason)
            .with_failed_tactic(tactic_name(&indexed.tactic)));
    }
    let Some(post_tactic) = flat_post_execution_tactic(&indexed.tactic) else {
        return decline();
    };
    Ok(Ok(proof.defer_post_execution_source_tactic(
        indexed.index,
        indexed.source_index,
        post_tactic,
        expansion_capture,
    )?))
}

pub(in crate::surface::proof) fn source_have_error(
    proof: &Proof<'_>,
    have: &ProofHave,
    index: usize,
    goal: Option<&Proposition>,
    cause: Option<ClickError>,
    root_failure: bool,
) -> ClickError {
    // Search failures belong to the written solve goal, rather than the last
    // candidate's nested proof step. Resource exhaustion still takes priority.
    if matches!(
        have.checking_proof().as_ref(),
        SourceProof::Tactic(SmartTactic::ImplicitTail)
    ) {
        if let Err(error) = check_verification_deadline() {
            // A budget stop keeps its own text; a goal that reads a cell a
            // store has since changed also says so.
            let history = goal_version_mismatch(proof, goal);
            if history.is_empty() {
                return error;
            }
            return error.with_context(format!(
                "`{}` tactic {index}: `have` failed for `{}`{history}",
                proof.claim_label(),
                crate::surface::diagnostics::describe_click_proposition(&have.proposition)
            ));
        }
        if cause
            .as_ref()
            .is_none_or(|error| error.kind() == crate::surface::ClickErrorKind::Proof)
        {
            if root_failure && let Some(error) = cause {
                return error.with_context(format!(
                    "`{}` tactic {index}: `close()` could not prove `{}`",
                    proof.claim_label(),
                    crate::surface::diagnostics::describe_click_proposition(&have.proposition)
                ));
            }
            // Keep the checked predecessor's diagnostic context, just as
            // the other source-have failures do. Search candidates are not
            // the environment in which this written goal failed.
            return proof.attach_step_diagnostic(
                ClickError::new(format!(
                    "`{}` tactic {index}: `close()` could not prove `{}`",
                    proof.claim_label(),
                    crate::surface::diagnostics::describe_click_proposition(&have.proposition)
                ))
                .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch),
            );
        }
    }
    if let Some(error) = cause {
        // A search that ran out of budget still says why its goal differs
        // from the fact it resembles, as a refused search does: the goal
        // reads a version a store has since changed.
        let history = if error.verification_stopped()
            && error.kind() == crate::surface::ClickErrorKind::Proof
        {
            goal_version_mismatch(proof, goal)
        } else {
            String::new()
        };
        return proof.attach_step_diagnostic(error).with_context(format!(
            "`{}` tactic {index}: `have` failed for `{}`{history}",
            proof.claim_label(),
            crate::surface::diagnostics::describe_click_proposition(&have.proposition)
        ));
    }
    let pointer_equality = matches!(&goal, Some(condition_source_0 @ Proposition::ConditionIs(
            _,
            true
        )) if condition_source_0.written_address_equality().is_some());
    let detail = if pointer_equality {
        "missing pure fact: pointer equality is true".to_string()
    } else {
        // A nested goal that matches an available fact except for which
        // version it reads gets the one explanation for that.
        let mismatch = goal_version_mismatch(proof, goal);
        format!(
            "`have {}` did not close its checked nested goal{mismatch}",
            crate::surface::diagnostics::describe_click_proposition(&have.proposition)
        )
    };
    ClickError::new(format!(
        "`{}` tactic {index}: `have` failed: {detail}",
        proof.claim_label()
    ))
}

/// The explanation, as an indented line, for a goal that matches an
/// available fact except for which version of memory it reads; empty when
/// the goal has none. Computed only on a failure path.
fn goal_version_mismatch(proof: &Proof<'_>, goal: Option<&Proposition>) -> String {
    let Some(goal) = goal else {
        return String::new();
    };
    let premises = proof.facts().propositions().collect::<Vec<_>>();
    crate::surface::diagnostics::describe_proposition_version_mismatch(
        goal,
        &premises,
        "the available fact was stated",
        ParameterBinding::default(),
        &proof.scope_names(),
    )
    .map(|mismatch| format!("\n  {mismatch}"))
    .unwrap_or_default()
}

pub(in crate::surface::proof) fn solve_nested_have<'a>(
    nested: ProofScope<'a>,
    have: &ProofHave,
    failed_check: &mut Option<ClickError>,
) -> Result<Option<ProofScope<'a>>, ClickError> {
    use crate::surface::proof::smart_closures::LinearScriptDecline;
    let body = nested.body().clone();
    let source_proof = have.checking_proof();
    let _origin = source_proof
        .uses_implicit_tail()
        .then(|| crate::surface::proof_trace::TraceOrigin::enter_implicit("implicit solve"));
    let (selected, checks) = crate::surface::proof_diagnostics::capture_check_observations(
        || -> Result<_, ClickError> {
            Ok(match source_proof.as_ref() {
                SourceProof::Tactic(SmartTactic::ImplicitTail) => {
                    nested.driver().try_solve_closure()?
                }
                SourceProof::Default | SourceProof::Tactic(SmartTactic::Solve) => {
                    (nested).driver().try_solve_closure()?
                }
                SourceProof::Script(body) => {
                    // A refused written step is final. The tail runs only
                    // after the written body has reached an open goal.
                    let mut declined = None;
                    let mut unfinished = None;
                    let selected = nested.driver().try_authoritative_linear_script_reporting(
                        body,
                        &mut declined,
                        &mut unfinished,
                        true,
                    )?;
                    if selected.is_none() {
                        let detail = match declined {
                            Some(
                                LinearScriptDecline::Step(index)
                                | LinearScriptDecline::UnsuccessfulSearch(index),
                            ) => match body.get(index) {
                                Some(tactic) => format!(
                                    "step {} of its body, `{}`, declined",
                                    index + 1,
                                    tactic_name(tactic)
                                ),
                                None => format!("step {} of its body declined", index + 1),
                            },
                            Some(LinearScriptDecline::Shape) => {
                                "its body is not a shape the checked driver runs".to_string()
                            }
                            None => "its body ran to the end with the goal still open".to_string(),
                        };
                        let goal = crate::surface::diagnostics::describe_click_proposition(
                            &have.proposition,
                        );
                        check_verification_deadline()?;
                        // Preserve the body's checked prefix and remaining goal,
                        // rather than attaching the enclosing execution state.
                        return Err(unfinished
                            .as_ref()
                            .unwrap_or(nested.body())
                            .step_error(format!("`have {goal}` was not proved: {detail}"))
                            .with_proof_refusal(match declined {
                                None => crate::surface::ProofRefusal::IncompleteProof,
                                Some(LinearScriptDecline::UnsuccessfulSearch(_)) => {
                                    crate::surface::ProofRefusal::UnsuccessfulSearch
                                }
                                Some(_) => crate::surface::ProofRefusal::Tactic,
                            }));
                    }
                    selected
                }
            })
        },
    );
    let selected = selected.map_err(|error| error.with_check_observations(checks.clone()))?;
    // A surface `have` may lower to more than the currently focused
    // proposition goal (for example, a loadability assertion can carry an
    // additional resource obligation). The linear body above advances only
    // its focused goal, while joining requires the entire nested scope to be
    // complete. Treat that unsupported multi-goal shape as a transactional
    // miss so the enclosing checked driver can try another law or report the
    // unsupported shape.
    let selected = selected.filter(ProofScope::is_complete);
    if selected.is_none() {
        check_verification_deadline()?;
        *failed_check = Some(
            match source_proof.as_ref() {
                SourceProof::Script(_) => body
                    .step_error("the nested proof ended with an unproved obligation")
                    .with_proof_refusal(crate::surface::ProofRefusal::IncompleteProof),
                _ => body.solve_failure(),
            }
            .with_check_observations(checks),
        );
    }
    Ok(selected)
}

/// One smart statement step on a preservation-region descendant, with the
/// checked certificate delta pushed into the path's surface record. Shared
/// by the preservation driver and the automatic-preservation search. A
/// frontier the step declines (an undecided C `if`, a loop, a call's
/// outcomes) is refused with the bare step's own diagnostic.
pub(in crate::surface::proof) fn preservation_smart_step<'a>(
    proof: &Proof<'a>,
) -> Result<Proof<'a>, ClickError> {
    let _origin = crate::surface::proof_trace::TraceOrigin::enter_implicit("loop preservation");
    let mut retried_requirements = std::collections::BTreeSet::new();
    match crate::kernel::search::ProofSearch::try_smart_statement_step(
        proof,
        ProofStep::Step,
        &mut retried_requirements,
    )? {
        Some(stepped) => Ok(stepped),
        None => proof.driver().apply_step(ProofStep::Step),
    }
}

thread_local! {
    /// The continuation nodes the preservation proof under way has entered
    /// from a finished arm, by address, each with the program points paths
    /// entered it at. See [`enter_preservation_continuation`].
    static PRESERVATION_CONTINUATIONS: std::cell::RefCell<
        Vec<(usize, crate::kernel::proof::ExecutionFrontier)>,
    > = const { std::cell::RefCell::new(Vec::new()) };
}

/// Records that a path which finished a split's arm is entering the tactics
/// written after the split at `frontier`, and returns whether it is the
/// first to enter them at that program point.
///
/// Paths that reach those tactics at different program points are different
/// paths of the C: one arm stepped to a `break` and another to the body's
/// end, say, and each has to be finished its own way. Two that reach them at
/// one program point are one path of the C split in two by the proof, which
/// is the case that would check the rest of the body twice. The record holds
/// one entry per path of the body, so the scan is over the body's own paths.
fn enter_preservation_continuation(
    node: &InternalProofNode,
    frontier: &crate::kernel::proof::ExecutionFrontier,
) -> bool {
    let node = std::ptr::from_ref(node) as usize;
    PRESERVATION_CONTINUATIONS.with(|entered| {
        let mut entered = entered.borrow_mut();
        if entered
            .iter()
            .any(|(other, at)| *other == node && at.at_same_program_point(frontier))
        {
            return false;
        }
        entered.push((node, frontier.clone()));
        true
    })
}

/// Runs one loop's preservation proof with its own record of the
/// continuations its paths enter, so a loop proved inside another loop's
/// body neither sees nor disturbs the outer record.
pub(in crate::surface::proof) fn with_preservation_continuation_record<R>(
    operation: impl FnOnce() -> R,
) -> R {
    let outer =
        PRESERVATION_CONTINUATIONS.with(|entered| std::mem::take(&mut *entered.borrow_mut()));
    let result = operation();
    PRESERVATION_CONTINUATIONS.with(|entered| *entered.borrow_mut() = outer);
    result
}

/// Runs the feasible arms of a terminal split to their separate loop boundaries.
#[allow(clippy::too_many_arguments)]
fn advance_terminal_preservation_arms<'a>(
    mut proof: Proof<'a>,
    arms: [&InternalProofNode; 2],
    joining: Option<(Option<&[ProofAssertion]>, &InternalProofNode)>,
    split_tactic: (usize, &'static str),
    focus: impl Fn(&Proof<'a>, bool) -> Result<Option<Proof<'a>>, ClickError>,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    claim_label: &crate::surface::ClaimId,
    leaves: &mut Vec<Proof<'a>>,
    refuted_case_paths: &mut Vec<(ExecutionProofState, ProofCertificate)>,
    unfinished: &mut Vec<UnfinishedPreservationPath<'a>>,
) -> Result<Proof<'a>, ClickError> {
    let parent = proof.clone();
    for (value, arm) in [true, false].into_iter().zip(arms) {
        let Some(focused) = focus(&proof, value)? else {
            continue;
        };
        proof = advance_preservation_arm(
            focused.restore_branch_local_scope_from(&parent),
            arm,
            &[],
            joining,
            |proof| Ok(proof.restore_branch_local_scope_from(&parent)),
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            claim_label,
            leaves,
            refuted_case_paths,
            unfinished,
            Some(split_tactic),
        )?;
    }
    Ok(proof)
}

/// Check one split arm against the enclosing iteration. An explicitly
/// finishing arm takes its own path to the boundary. The continuing arm
/// drops its lexical bindings before checking the interface and suffix.
#[allow(clippy::too_many_arguments)]
fn advance_preservation_arm<'a>(
    mut proof: Proof<'a>,
    arm: &InternalProofNode,
    pending: &[&InternalProofNode],
    joining: Option<(Option<&[ProofAssertion]>, &InternalProofNode)>,
    leave_arm: impl FnOnce(Proof<'a>) -> Result<Proof<'a>, ClickError>,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    claim_label: &crate::surface::ClaimId,
    leaves: &mut Vec<Proof<'a>>,
    refuted_case_paths: &mut Vec<(ExecutionProofState, ProofCertificate)>,
    unfinished: &mut Vec<UnfinishedPreservationPath<'a>>,
    last_tactic: Option<(usize, &'static str)>,
) -> Result<Proof<'a>, ClickError> {
    let finish_site = direct_finish_site(arm);
    let (region, pending) = if let Some((ensuring, continuation)) =
        joining.filter(|_| finish_site.is_none() && !every_path_finishes(arm))
    {
        let Ok(advanced) = advance_focused_execution_region(
            proof,
            None,
            arm,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            0,
        )?
        else {
            return Err(ClickError::new(format!(
                "`{claim_label}`: the continuing arm did not reach the join",
            )));
        };
        if advanced.is_at_function_exit() {
            leaves.push(advanced.clone());
            return Ok(advanced);
        }
        proof = leave_arm(advanced)?;
        if let Some(assertions) = ensuring {
            proof = proof.check_sole_arm_interface(assertions)?;
        }
        (continuation, pending)
    } else {
        (arm, pending)
    };
    advance_preservation_region(
        proof,
        region,
        pending,
        finish_site,
        expansion_capture,
        proof_site,
        owning_source_index,
        claim_label,
        leaves,
        refuted_case_paths,
        unfinished,
        last_tactic,
    )
}

/// Expose a resource scope at the split and restore it on every arm that
/// explicitly leaves it, as well as on the path through its normal end.
/// The resulting certificate uses the ordinary checked unfold and fold
/// operations, so preservation leaves need no extra scope interpreter.
pub(in crate::surface::proof) fn expand_finishing_maintenance_scopes(
    mut node: &mut InternalProofNode,
) {
    fn append(node: &mut InternalProofNode, tail: InternalProofNode) {
        let mut end = node;
        while !matches!(end, InternalProofNode::Done) {
            end = end.continuation_mut().expect("nonterminal node");
        }
        *end = tail;
    }

    fn operation(tactic: ProofTactic, continuation: InternalProofNode) -> InternalProofNode {
        InternalProofNode::Linear {
            tactics: vec![IndexedTactic {
                index: 0,
                source_index: usize::MAX,
                tactic: ProofTactic::Synthetic(Box::new(tactic)),
            }],
            continuation: Box::new(continuation),
        }
    }

    fn arms(node: &mut InternalProofNode) -> &mut [InternalProofNode] {
        match node {
            InternalProofNode::Match { arms, .. } => arms,
            _ => &mut [],
        }
    }

    fn restore_finishing_arms(mut node: &mut InternalProofNode, resource: &ResourceClause) -> bool {
        let mut finishes = false;
        let mut restore = |arm: &mut InternalProofNode| {
            if direct_finish_site(arm).is_some() {
                append(
                    arm,
                    operation(
                        ProofTactic::FoldResource(resource.clone()),
                        InternalProofNode::Done,
                    ),
                );
                finishes = true;
            }
            finishes |= restore_finishing_arms(arm, resource);
        };
        loop {
            match node {
                InternalProofNode::If {
                    then_branch,
                    else_branch,
                    ..
                }
                | InternalProofNode::Cases {
                    then_branch,
                    else_branch,
                    ..
                }
                | InternalProofNode::Branch {
                    then_branch,
                    else_branch,
                    ..
                } => {
                    restore(then_branch);
                    restore(else_branch);
                }
                InternalProofNode::CallOutcomes {
                    returned_branch,
                    threw_branch,
                    ..
                } => {
                    restore(returned_branch);
                    restore(threw_branch);
                }
                _ => arms(node).iter_mut().for_each(&mut restore),
            }
            if matches!(node, InternalProofNode::Done) {
                return finishes;
            }
            node = node.continuation_mut().expect("nonterminal node");
        }
    }

    loop {
        match node {
            InternalProofNode::Open {
                resource,
                body,
                continuation,
                ..
            } => {
                expand_finishing_maintenance_scopes(body);
                if let OpenTarget::Composite(resource) = resource
                    && restore_finishing_arms(body, resource)
                {
                    let mut body = std::mem::replace(body.as_mut(), InternalProofNode::Done);
                    let continuation =
                        std::mem::replace(continuation.as_mut(), InternalProofNode::Done);
                    append(
                        &mut body,
                        operation(ProofTactic::FoldResource(resource.clone()), continuation),
                    );
                    *node = operation(ProofTactic::UnfoldResource(resource.clone()), body);
                }
            }
            InternalProofNode::If {
                then_branch,
                else_branch,
                ..
            }
            | InternalProofNode::Cases {
                then_branch,
                else_branch,
                ..
            }
            | InternalProofNode::Branch {
                then_branch,
                else_branch,
                ..
            } => {
                expand_finishing_maintenance_scopes(then_branch);
                expand_finishing_maintenance_scopes(else_branch);
            }
            InternalProofNode::CallOutcomes {
                returned_branch,
                threw_branch,
                ..
            } => {
                expand_finishing_maintenance_scopes(returned_branch);
                expand_finishing_maintenance_scopes(threw_branch);
            }
            _ => arms(node)
                .iter_mut()
                .for_each(expand_finishing_maintenance_scopes),
        }
        if matches!(node, InternalProofNode::Done) {
            return;
        }
        node = node.continuation_mut().expect("nonterminal node");
    }
}

/// Drives one preservation program region on the typed boundary `Proof`.
/// `pending` is the stack of continuation nodes still owed to the current
/// path, innermost first. A proof-level split without `ensuring` keeps its
/// arms separate to the loop's typed boundary, where every leaf is collected
/// for the caller's per-path bundle, certificate, and effect processing.
/// That is allowed only while at most one of its arms goes on into the
/// tactics written after it: a second arm reaching them is refused, because
/// it would check the rest of the body once per arm. There is no
/// secondary interpreter: a tactic outside the checked operations is a
/// prompt failure naming the tactic.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface::proof) fn advance_preservation_region<'a, 'node>(
    mut proof: Proof<'a>,
    mut node: &'node InternalProofNode,
    mut pending: &[&'node InternalProofNode],
    finish_site: Option<usize>,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    claim_label: &crate::surface::ClaimId,
    leaves: &mut Vec<Proof<'a>>,
    refuted_case_paths: &mut Vec<(ExecutionProofState, ProofCertificate)>,
    unfinished: &mut Vec<UnfinishedPreservationPath<'a>>,
    mut last_tactic: Option<(usize, &'static str)>,
) -> Result<Proof<'a>, ClickError> {
    // Sibling continuations stay in one preservation region. Walking them
    // here keeps the native stack bounded by actual proof nesting.
    loop {
        check_verification_deadline()?;
        if proof.is_at_function_exit() && !matches!(node, InternalProofNode::Done) {
            let tactics = deferred_post_execution_region(node).map_err(|reason| {
                if let Decline::TerminalIfContinuation(site) = reason {
                    proof
                        .clone()
                        .at_source_tactic(site)
                        .attach_step_diagnostic(terminal_if_continuation_error())
                } else if let Decline::TerminalCasesContinuation(site) = reason {
                    proof
                        .clone()
                        .at_source_tactic(site)
                        .attach_step_diagnostic(terminal_cases_continuation_error())
                } else if let Decline::TerminalMatchContinuation(site) = reason {
                    proof
                        .clone()
                        .at_source_tactic(site)
                        .attach_step_diagnostic(terminal_match_continuation_error())
                } else if reason == Decline::OutcomesAfterExit {
                    proof.step_error(
                        "`outcomes` requires a maybe-throwing call at the execution frontier",
                    )
                } else {
                    proof.step_error("unsupported proof structure after a loop-body return")
                }
            })?;
            for deferred in Arc::unwrap_or_clone(tactics) {
                if let PostExecutionTactic::Leaf(ProofTactic::Synthetic(operation)) =
                    &deferred.tactic
                    && let ProofTactic::FoldResource(resource) = operation.as_ref()
                {
                    proof = proof.leave_maintenance_resource_scope(Some(resource))?;
                    continue;
                }
                proof = proof.defer_post_execution_source_tactic(
                    deferred.tactic_index,
                    deferred.source_index,
                    deferred.tactic,
                    expansion_capture.as_deref_mut(),
                )?;
            }
            leaves.push(proof.clone());
            return Ok(proof);
        }
        // A written `match`, `if`, `cases`, or `branch` is a control tactic:
        // its own planning and joins charge its budget, not the enclosing one.
        let _node_scope = TacticTiming::structural_node(
            proof.claim_label().as_str(),
            node,
            proof.execution_frontier_index().unwrap_or_default(),
        );
        return match node {
            InternalProofNode::Match {
                index,
                source_index,
                proof_match,
                arms,
                continuation,
                ..
            } => {
                proof = proof.with_execution_tactic_index(*index)?;
                if arms.iter().any(|arm| direct_finish_site(arm).is_some()) {
                    let mut terminal_source = (**proof_match).clone();
                    terminal_source.ensuring = None;
                    let plan = proof.plan_execution_match(&Arc::new(terminal_source))?;
                    let live = plan.live_cases();
                    let (continuing, finishing): (Vec<_>, Vec<_>) = live
                        .iter()
                        .copied()
                        .partition(|&arm| direct_finish_site(&arms[arm]).is_none());
                    if !finishing.is_empty() {
                        if continuing.len() > 1 {
                            let plan = proof.plan_execution_match(proof_match)?;
                            let (split, record) =
                                proof.split_execution_match_group(plan.condition(&finishing))?;
                            let checked = advance_preservation_match_group(
                                split.focus_execution_if_arm(&record, true)?,
                                &plan,
                                arms,
                                &finishing,
                                &[],
                                None,
                                expansion_capture.as_deref_mut(),
                                proof_site,
                                owning_source_index,
                                claim_label,
                                leaves,
                                refuted_case_paths,
                                unfinished,
                                1,
                                Some((*index, "match")),
                            )?;
                            let mut certificates = vec![None; arms.len()];
                            let joined = advance_execution_match_group(
                                checked.focus_execution_if_arm(&record, false)?,
                                &plan,
                                arms,
                                &continuing,
                                &mut certificates,
                                expansion_capture.as_deref_mut(),
                                proof_site,
                                owning_source_index,
                                0,
                                1,
                                proof_match.ensuring.as_deref(),
                                false,
                                true,
                            )?;
                            let Ok(joined) = joined else {
                                return Err(proof.step_error(
                                    "continuing match constructors must reach a shared live loop frontier",
                                ));
                            };
                            proof = joined.retain_preservation_match_continuation(
                                &record,
                                &plan,
                                &continuing,
                                certificates,
                                *source_index,
                            )?;
                            node = continuation;
                            last_tactic = Some((*index, "match"));
                            continue;
                        }
                        if continuing.is_empty() && !ends_maintenance_after_split(continuation) {
                            return Err(proof.step_error(
                                "every live `match` arm finishes this iteration; move the following tactics into the arms",
                            ));
                        }
                        return advance_preservation_match_group(
                            proof,
                            &plan,
                            arms,
                            &live,
                            &[],
                            Some((proof_match.ensuring.as_deref(), continuation)),
                            expansion_capture,
                            proof_site,
                            owning_source_index,
                            claim_label,
                            leaves,
                            refuted_case_paths,
                            unfinished,
                            0,
                            Some((*index, "match")),
                        );
                    }
                }
                let explicit = proof_match.ensuring.is_some();
                // A final empty arm owns its unfinished path, so report that
                // arm's frontier instead of joining it into the match frontier.
                let empty_final_arm = ends_maintenance_after_split(continuation)
                    && arms
                        .iter()
                        .any(|arm| matches!(arm, InternalProofNode::Done));
                let has_continuation = !ends_after_split(continuation)
                    || pending.iter().any(|tail| !ends_after_split(tail));
                // Only rejoin bare `match` arms when a continuation follows; a
                // terminal `match` drives each arm directly to its boundary
                // without speculatively running every arm twice.
                if explicit
                    || (!empty_final_arm
                        && has_continuation
                        && arms.iter().all(preservation_join_prefix))
                {
                    let mut captured = expansion_capture.as_deref().cloned();
                    let joined = advance_execution_match(
                        proof.clone(),
                        proof_match,
                        *source_index,
                        arms,
                        None,
                        !explicit,
                        captured.as_mut(),
                        proof_site,
                        owning_source_index,
                        0,
                    )?;
                    if let Ok((joined, refuted)) = joined {
                        if let (Some(capture), Some(updated)) =
                            (expansion_capture.as_deref_mut(), captured)
                        {
                            *capture = updated;
                        }
                        if refuted {
                            let execution = joined.execution_view()?.execution.clone();
                            refuted_case_paths.push((execution, joined.path_certificate()?));
                            return Ok(joined);
                        }
                        proof = joined;
                        node = continuation;
                        last_tactic = Some((*index, "match"));
                        continue;
                    }
                    if explicit {
                        return Err(ClickError::new(format!(
                            "`{claim_label}` tactic {index}: proof `match` did not rejoin as a checked preservation operation"
                        )));
                    }
                }
                check_match_continuation(&proof, proof_match, *source_index, continuation)?;
                let plan = proof.plan_execution_match(proof_match)?;
                advance_preservation_match_group(
                    proof,
                    &plan,
                    arms,
                    &plan.live_cases(),
                    &[],
                    None,
                    expansion_capture,
                    proof_site,
                    owning_source_index,
                    claim_label,
                    leaves,
                    refuted_case_paths,
                    unfinished,
                    0,
                    Some((*index, "match")),
                )
            }
            InternalProofNode::Done => {
                // A `return` completes this preservation path immediately.  The
                // syntactic continuation belongs only to paths that remained in
                // the loop body; attempting to drive it after function exit
                // misattributes the first continuation tactic as a post-return
                // operation and, more importantly, loses the terminal loop exit.
                let terminal_return = proof
                    .execution_view()
                    .is_ok_and(|view| view.frontier.is_at_function_exit());
                if terminal_return {
                    leaves.push(proof.clone());
                    return Ok(proof);
                }
                let Some((next, rest)) = pending.split_first() else {
                    if !proof.is_at_region_boundary() {
                        // One certified iteration is a path that reaches the
                        // body's end, a `continue`, or a `break`. A path that
                        // stops anywhere else has not been proved at all. A
                        // script still being written stops inside the body; it
                        // is set aside so the region's other paths still run
                        // and the finished ones still close their back edges,
                        // and the frontier it reached is reported after that
                        // (`describe_unfinished_preservation`). Anything else is
                        // a complete-but-wrong body.
                        if proof.execution_view().is_ok_and(|view| {
                            matches!(
                                view.frontier.position,
                                FrontierPosition::StatementEntry { .. }
                            )
                        }) {
                            // The script ran out before the body did: the rest
                            // of the body runs as the automatic closer runs a
                            // whole one, and each path it reaches closes its
                            // back edge like a written one. A rest that does not
                            // run reports the frontier the script reached.
                            match walk_loop_body(proof.clone()) {
                                Ok(completed) => leaves.extend(completed),
                                Err(error) => unfinished.push(UnfinishedPreservationPath {
                                    proof: proof.clone(),
                                    last_tactic,
                                    walk_failure: Some(error.raw_summary().to_string()),
                                }),
                            }
                            return Ok(proof);
                        }
                        return Err(ClickError::new(format!(
                            "`{claim_label}` must execute exactly one complete loop-body iteration, ending at the body's end, a `continue`, a `break`, or the loop's test when it is false"
                        )));
                    }
                    leaves.push(proof.clone());
                    return Ok(proof);
                };
                // The tactics after a split belong to one path. A second path
                // reaching them means two arms of that split, or of a split
                // nested in one of its arms, are both still live: running them
                // again would check the rest of the body once per arm.
                //
                // Tactics a smart tactic generated are not held to this. The
                // automatic closer walks each path of the C on its own and its
                // search has its own budget; its certificate writes each path's
                // tail inside the arm that reaches it, which is the shape this
                // rule asks a written proof for.
                let generated = execution_region_leading_tactic(next)
                    .is_some_and(|tactic| tactic.source_index == usize::MAX);
                if !matches!(next, InternalProofNode::Done)
                    && !generated
                    && proof
                        .execution_view()
                        .is_ok_and(|view| !enter_preservation_continuation(next, view.frontier))
                {
                    let after = execution_region_leading_tactic(next)
                        .map(|tactic| format!(" (tactic {})", tactic.index))
                        .unwrap_or_default();
                    return Err(ClickError::new(format!(
                        "`{claim_label}`: the tactics after a proof split in this loop body{after} are reached by more than one of its arms at the same program point, so they would be checked once per arm. Rejoin the arms where they end with `match value ensuring {{ ... }} {{ ... }}` or `if P ensuring {{ ... }} then {{ ... }} else {{ ... }}`, or move those tactics into each arm"
                    )).with_proof_refusal(ProofRefusal::Tactic));
                }
                node = next;
                pending = rest;
                continue;
            }
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                for (offset, indexed) in tactics.iter().enumerate() {
                    if matches!(indexed.tactic, ProofTactic::Finish) {
                        if finish_site != Some(indexed.source_index) {
                            return Err(proof
                                .at_source_tactic(indexed.source_index)
                                .step_error("`finish()` requires a split arm")
                                .with_failed_tactic("finish"));
                        }
                        pending = &[];
                        continue;
                    }
                    if let ProofTactic::Synthetic(operation) = &indexed.tactic {
                        match operation.as_ref() {
                            ProofTactic::UnfoldResource(resource) => {
                                proof = proof.enter_maintenance_resource_scope(resource.clone())?;
                                continue;
                            }
                            ProofTactic::FoldResource(resource) => {
                                proof = proof.leave_maintenance_resource_scope(Some(resource))?;
                                continue;
                            }
                            _ => {}
                        }
                    }
                    // A refuted path owes no invariant or measure and contributes
                    // no back edge or exit. Retain its terminal step for replay.
                    let refutation = match &indexed.tactic {
                        ProofTactic::Close if proof.facts().holds_false() => {
                            Some(ProofStep::CloseUnreachable)
                        }
                        ProofTactic::CloseUnreachable => Some(ProofStep::CloseUnreachable),
                        _ => None,
                    };
                    if let Some(step) = refutation {
                        // A selected closer here expands as the refutation
                        // it checked, as `close_refuted_execution_path`'s does.
                        if indexed.source_index != owning_source_index
                            && let Some(site) = proof_site
                            && capture_selects_source(
                                expansion_capture.as_deref(),
                                site,
                                indexed.source_index,
                            )
                        {
                            record_proof_site_tactic_expansion(
                                expansion_capture.as_deref_mut(),
                                site,
                                indexed.source_index,
                                &[ProofTactic::CloseUnreachable],
                            );
                        }
                        let execution = proof.execution_view()?.execution.clone();
                        // A surviving sibling can depend on its case assumption.
                        // Keep the refuted arm's proof so expansion can replay the split.
                        let inside_case = !execution.presentation.case_assumptions.is_empty();
                        let proof = proof.start_source_tactic(indexed.source_index)?;
                        let proof = proof.driver().apply_step_at(step, indexed.source_index)?;
                        if inside_case {
                            refuted_case_paths.push((execution, proof.path_certificate()?));
                        }
                        return Ok(proof);
                    }
                    if proof.is_at_function_exit() {
                        if let Some(reason) = post_exit_execution_tactic_error(&indexed.tactic) {
                            return Err(proof
                                .at_source_tactic(indexed.source_index)
                                .step_error(reason));
                        }
                        let post_tactic =
                            flat_post_execution_tactic(&indexed.tactic).ok_or_else(|| {
                                proof.step_error("unsupported loop return closing tactic")
                            })?;
                        proof = proof.defer_post_execution_source_tactic(
                            indexed.index,
                            indexed.source_index,
                            post_tactic,
                            expansion_capture.as_deref_mut(),
                        )?;
                        continue;
                    }
                    let handled_by_linear_driver = !matches!(
                        indexed.tactic,
                        ProofTactic::Loop(_)
                            | ProofTactic::Close
                            | ProofTactic::Solve
                            | ProofTactic::Step
                    );
                    if handled_by_linear_driver {
                        let segment = InternalProofNode::Linear {
                            tactics: vec![indexed.clone()],
                            continuation: Box::new(InternalProofNode::Done),
                        };
                        let advanced = advance_checked_linear_continuation(
                            proof.clone(),
                            &segment,
                            expansion_capture.as_deref_mut(),
                            proof_site,
                            owning_source_index,
                            Some(claim_label.as_str()),
                        )?;
                        let advanced = match advanced {
                            Ok((advanced, remaining)) if remaining.is_empty() => advanced,
                            declined => {
                                let diagnostic = ClickError::new(format!(
                                "`{claim_label}` tactic {}: `{}` did not verify as a checked preservation operation",
                                indexed.index,
                                tactic_name(&indexed.tactic)
                                )).with_failed_tactic(tactic_name(&indexed.tactic));
                                let diagnostic = match declined {
                                    Err(Decline::OutcomesAfterExit) => diagnostic
                                        .with_context("`outcomes` requires a maybe-throwing call at the execution frontier"),
                                    Err(Decline::ShortOfExit) => diagnostic
                                        .with_proof_refusal(ProofRefusal::IncompleteProof),
                                    Err(Decline::RegionDepth) => diagnostic
                                        .with_context(format!(
                                            "the checked execution region nesting limit is {MAX_CHECKED_EXECUTION_REGION_DEPTH}",
                                        ))
                                        .with_kind(ClickErrorKind::Unsupported),
                                    Err(Decline::TerminalIfContinuation(site)) => proof.clone()
                                        .at_source_tactic(site)
                                        .attach_step_diagnostic(terminal_if_continuation_error()),
                                    Err(Decline::TerminalCasesContinuation(site)) => proof.clone()
                                        .at_source_tactic(site)
                                        .attach_step_diagnostic(terminal_cases_continuation_error()),
                                    Err(Decline::TerminalMatchContinuation(site)) => proof.clone()
                                        .at_source_tactic(site)
                                        .attach_step_diagnostic(terminal_match_continuation_error()),
                                    Err(Decline::LoopArmTransfer) => diagnostic
                                        .with_context("loop control leaves this checked tactic region")
                                        .with_kind(ClickErrorKind::Unsupported),
                                    Ok(_) | Err(Decline::Shape | Decline::Unplaced { .. }) => {
                                        diagnostic.with_kind(ClickErrorKind::Internal)
                                    }
                                };
                                return Err(diagnostic);
                            }
                        };
                        proof = advanced;
                        if matches!(
                            indexed.tactic,
                            ProofTactic::CloseInvariants | ProofTactic::CloseInvariantsBy(_)
                        ) {
                            proof = proof
                                .record_invariant_closer(indexed.index, indexed.source_index)?;
                        }
                        last_tactic = Some((indexed.index, tactic_name(&indexed.tactic)));
                        continue;
                    }
                    match &indexed.tactic {
                        ProofTactic::Step => {
                            // The checked step is recorded, timed, and traced
                            // under this tactic's own index, not the last one
                            // the linear driver set.
                            proof = proof
                                .with_execution_tactic_index(indexed.index)?
                                .at_source_tactic(indexed.source_index);
                            let statement_index =
                                proof.execution_frontier_index().unwrap_or_default();
                            let _timing = TacticTiming::new(
                                claim_label.as_str(),
                                indexed.index,
                                indexed.source_index,
                                &indexed.tactic,
                                statement_index,
                            );
                            let _origin =
                                crate::surface::proof::timing::trace_origin(&indexed.tactic);
                            let checkpoint = proof.checkpoint();
                            proof = proof.driver().apply_step(ProofStep::Step)?;
                            if indexed.source_index != owning_source_index
                                && let Some(site) = proof_site
                                && capture_selects_source(
                                    expansion_capture.as_deref(),
                                    site,
                                    indexed.source_index,
                                )
                            {
                                let certificate = proof.certificate_since(&checkpoint)?;
                                record_proof_site_tactic_expansion(
                                    expansion_capture.as_deref_mut(),
                                    site,
                                    indexed.source_index,
                                    &certificate.to_proof_tactics(),
                                );
                            }
                        }
                        ProofTactic::Loop(clause) => {
                            let (next, guard) = proof.apply_maintenance_loop(
                                expansion_capture.as_deref_mut(),
                                clause,
                                indexed.index,
                                indexed.source_index,
                            )?;
                            proof = next;
                            if let Some(guard) = guard {
                                if !guard.continues
                                    && (tactics[offset + 1..].iter().any(|step| {
                                        !matches!(step.tactic, ProofTactic::ImplicitSolve)
                                    }) || !ends_maintenance_after_split(continuation))
                                {
                                    return Err(proof.step_error(
                                        "the loop's finishing guard leaves no continuation for this tactic",
                                    ));
                                }
                                let region = build_internal_proof_from_source_index(
                                    &guard.suffix,
                                    guard.source_index,
                                )?;
                                let first_leaf = leaves.len();
                                let finished = advance_preservation_region(
                                    guard.proof,
                                    &region,
                                    &[],
                                    None,
                                    expansion_capture.as_deref_mut(),
                                    proof_site,
                                    owning_source_index,
                                    claim_label,
                                    leaves,
                                    refuted_case_paths,
                                    unfinished,
                                    Some((indexed.index, "loop")),
                                )?;
                                if !guard.continues {
                                    return Ok(finished);
                                }
                                proof = proof
                                    .reserve_maintenance_guard_identities(&leaves[first_leaf..])?;
                            }
                        }
                        ProofTactic::Close => {
                            // At the back edge, first try the whole bundle as
                            // an explicit check. A miss can use the existing
                            // deferred region solver.
                            match proof.driver().apply_close_invariants_body(
                                &[ProofTactic::CloseByFact], None, false,
                            ) {
                                Ok(closed) => {
                                    proof = closed.record_invariant_closer(indexed.index, indexed.source_index)?;
                                }
                                Err(error) if error.verification_stopped()
                                    || crate::surface::proof::implicit_solve_scope::checked_only() =>
                                {
                                    return Err(error.with_failed_tactic("close"));
                                }
                                Err(_) => {
                                    proof = proof.defer_region_solve(indexed.index, indexed.source_index)?;
                                }
                            }
                        }
                        ProofTactic::Solve => {
                            // The region solve's semantic content is the bundle
                            // closer certified at the boundary; its capture
                            // completes with that closer.
                            proof =
                                proof.defer_region_solve(indexed.index, indexed.source_index)?;
                        }
                        tactic => {
                            return Err(ClickError::new(format!(
                                "`{claim_label}` tactic {}: `{}` is not a checked preservation operation",
                                indexed.index,
                                tactic_name(tactic)
                            )));
                        }
                    }
                    last_tactic = Some((indexed.index, tactic_name(&indexed.tactic)));
                }
                node = continuation;
                continue;
            }
            InternalProofNode::If {
                index,
                source_index,
                condition,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            }
            | InternalProofNode::Cases {
                index,
                source_index,
                disjunction: condition,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            } => {
                let disjunction = matches!(node, InternalProofNode::Cases { .. });
                let tactic = if disjunction { "cases" } else { "if" };
                proof = proof
                    .with_execution_tactic_index(*index)?
                    .at_source_tactic(*source_index);
                let finishes = [then_branch.as_ref(), else_branch.as_ref()]
                    .map(|arm| direct_finish_site(arm).is_some());
                if finishes == [true, true] && !ends_maintenance_after_split(continuation) {
                    return Err(proof.step_error(
                        "every live arm finishes this iteration; move the following tactics into the arms",
                    ));
                }
                if finishes == [false, false] && ensuring.is_some() {
                    let alone = if disjunction {
                        InternalProofNode::Cases {
                            index: *index,
                            source_index: *source_index,
                            disjunction: condition.clone(),
                            ensuring: ensuring.clone(),
                            then_branch: then_branch.clone(),
                            else_branch: else_branch.clone(),
                            continuation: Box::new(InternalProofNode::Done),
                        }
                    } else {
                        InternalProofNode::If {
                            index: *index,
                            source_index: *source_index,
                            condition: condition.clone(),
                            ensuring: ensuring.clone(),
                            then_branch: then_branch.clone(),
                            else_branch: else_branch.clone(),
                            continuation: Box::new(InternalProofNode::Done),
                        }
                    };
                    let Ok(joined) = advance_focused_execution_region(
                        proof,
                        None,
                        &alone,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        0,
                    )?
                    else {
                        return Err(ClickError::new(format!(
                            "`{claim_label}` tactic {index}: proof `{tactic}` did not rejoin as a checked preservation operation"
                        )));
                    };
                    proof = joined;
                    if disjunction {
                        crate::surface::proof::note_preservation_cases_rejoined(*index);
                    }
                    node = continuation;
                    last_tactic = Some((*index, tactic));
                    continue;
                }
                let driver = proof.driver();
                // The expanded C branch keeps its infeasible arm empty.
                // Only proof `if` can spell this checked C split.
                if !disjunction
                    && let Some((then_steps, else_steps)) =
                        expanded_execution_if_steps(then_branch, else_branch).map_err(|_| {
                            ClickError::new(format!(
                                "`{claim_label}` tactic {index}: proof `if` nests past the checked execution region depth"
                            ))
                            .with_context(format!(
                                "the checked execution region nesting limit is {MAX_CHECKED_EXECUTION_REGION_DEPTH}",
                            ))
                            .with_failed_tactic(tactic)
                            .with_kind(ClickErrorKind::Unsupported)
                        })?
                    && proof.frontier_is_execution_branch(condition)?
                {
                    proof =
                        driver.apply_expanded_execution_if(condition, &then_steps, &else_steps)?;
                    node = continuation;
                    last_tactic = Some((*index, tactic));
                    continue;
                }
                let has_continuation = !ends_after_split(continuation)
                    || pending.iter().any(|tail| !ends_after_split(tail));
                if finishes == [false, false]
                    && has_continuation
                    && preservation_join_prefix(then_branch)
                    && preservation_join_prefix(else_branch)
                {
                    let prepared = if disjunction {
                        driver.prove_cases_disjunction(condition)?
                    } else {
                        proof.clone()
                    };
                    let (split, record) = if disjunction {
                        prepared.split_preservation_disjunction(condition.clone(), *source_index)?
                    } else {
                        prepared.split_focused_execution_if(condition.clone())?
                    };
                    let mut captured = expansion_capture.as_deref().cloned();
                    if let Ok((joined, _)) = advance_case_split_arms(
                        split,
                        &record,
                        None,
                        then_branch,
                        else_branch,
                        false,
                        None,
                        true,
                        None,
                        captured.as_mut(),
                        proof_site,
                        owning_source_index,
                        0,
                    )? {
                        if let (Some(capture), Some(updated)) =
                            (expansion_capture.as_deref_mut(), captured)
                        {
                            *capture = updated;
                        }
                        proof = joined;
                        if disjunction {
                            crate::surface::proof::note_preservation_cases_rejoined(*index);
                        }
                        node = continuation;
                        last_tactic = Some((*index, tactic));
                        continue;
                    }
                }
                let joining = if finishes == [false, false] {
                    check_preservation_split_continuation(
                        &proof,
                        *source_index,
                        continuation,
                        disjunction,
                    )?;
                    None
                } else {
                    Some((ensuring.as_deref(), continuation.as_ref()))
                };
                if disjunction {
                    let prepared = driver.prove_cases_disjunction(condition)?;
                    let (split, record) = prepared
                        .split_preservation_disjunction(condition.clone(), *source_index)?;
                    advance_terminal_preservation_arms(
                        split,
                        [then_branch, else_branch],
                        joining,
                        (*index, tactic),
                        |proof, value| proof.focus_execution_if_arm(&record, value).map(Some),
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        claim_label,
                        leaves,
                        refuted_case_paths,
                        unfinished,
                    )
                } else {
                    let (split, ids) = proof.split_preservation_case(condition, *index)?;
                    advance_terminal_preservation_arms(
                        split,
                        [then_branch, else_branch],
                        joining,
                        (*index, tactic),
                        |proof, value| {
                            ids[usize::from(!value)]
                                .map(|id| proof.focus_branch(id))
                                .transpose()
                        },
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        claim_label,
                        leaves,
                        refuted_case_paths,
                        unfinished,
                    )
                }
            }
            InternalProofNode::SwitchBranch {
                index,
                source_index,
                branch,
                continuation,
            } => {
                let (advanced, consumed) = advance_switch_branch(
                    proof,
                    branch,
                    *index,
                    *source_index,
                    continuation,
                    None,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    0,
                )?
                .map_err(|_| {
                    ClickError::new("switch `branch` arms did not complete their loop proof")
                })?;
                proof = advanced;
                if consumed {
                    leaves.push(proof.clone());
                    return Ok(proof);
                }
                node = continuation;
                last_tactic = Some((*index, "branch"));
                continue;
            }
            InternalProofNode::Branch {
                index,
                source_index,
                ensuring,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                proof = proof
                    .with_execution_tactic_index(*index)?
                    .at_source_tactic(*source_index);
                let arms = [then_branch.as_ref(), else_branch.as_ref()];
                if !arms.iter().any(|arm| direct_finish_site(arm).is_some()) {
                    let mut captured = expansion_capture.as_deref().cloned();
                    match try_advance_checked_execution_branch(
                        proof.clone(),
                        *index,
                        ensuring,
                        then_branch,
                        else_branch,
                        continuation,
                        captured.as_mut(),
                        proof_site,
                        owning_source_index,
                        0,
                    )? {
                        Ok((advanced, _, _, consumed_continuation)) => {
                            if let (Some(capture), Some(updated)) =
                                (expansion_capture.as_deref_mut(), captured)
                            {
                                *capture = updated;
                            }
                            proof = advanced;
                            node = if consumed_continuation {
                                &DONE_PROOF
                            } else {
                                continuation
                            };
                            last_tactic = Some((*index, "branch"));
                            continue;
                        }
                        Err(Decline::LoopArmTransfer) => {}
                        Err(_) => {
                            return Err(ClickError::new(format!(
                                "`{claim_label}` tactic {index}: `branch` did not verify as a checked preservation operation"
                            )));
                        }
                    }
                }
                return advance_detached_maintenance_branch(
                    proof,
                    *index,
                    *source_index,
                    ensuring.as_deref(),
                    arms,
                    continuation,
                    pending,
                    expansion_capture,
                    proof_site,
                    owning_source_index,
                    claim_label,
                    leaves,
                    refuted_case_paths,
                    unfinished,
                );
            }
            InternalProofNode::CallOutcomes {
                index,
                source_index,
                ensuring,
                payload_bindings,
                returned_branch,
                threw_branch,
                continuation,
            } => {
                let owner = proof.clone();
                let at_call = proof
                    .with_execution_tactic_index(*index)?
                    .at_source_tactic(*source_index);
                let Some((split, record)) =
                    at_call.split_focused_call_outcomes(payload_bindings.clone())?
                else {
                    return Err(at_call.step_error(
                        "`outcomes` requires a maybe-throwing call at the execution frontier",
                    ));
                };
                let Ok([returned, threw]) = advance_call_outcome_arms(
                    &at_call,
                    split,
                    &record,
                    [returned_branch, threw_branch],
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    0,
                )?
                else {
                    return Err(at_call
                        .step_error("an `outcomes` arm did not reach its checked continuation"));
                };
                let live = ContinuingArms::after_exits(
                    returned.is_at_function_exit(),
                    threw.is_at_function_exit(),
                );
                if live != ContinuingArms::Both {
                    let returned_exit = live != ContinuingArms::Only(true);
                    let presentation = &owner.execution_view()?.execution.presentation;
                    let start = presentation
                        .surface_record
                        .path_choices
                        .last()
                        .map_or(0, |choice| choice.tactic_offset);
                    let offset = owner
                        .path_step_count()?
                        .checked_sub(start)
                        .ok_or_else(|| owner.step_error("loop call precedes its enclosing arm"))?;
                    let exited = threw
                        .focus_split_arm(&record, returned_exit)?
                        .edit_execution_presentation(|presentation| {
                            presentation.call_exit = Some(MaintenanceCallExit {
                                offset,
                                returned: returned_exit,
                                certified_in_sibling: true,
                            });
                        })?
                        .0;
                    leaves.push(exited);
                    proof = threw
                        .retain_preservation_outcomes(&record, ensuring.clone(), !returned_exit)?
                        .restore_branch_local_scope_from(&owner);
                    if live == ContinuingArms::Neither {
                        if !ends_maintenance_after_split(continuation) {
                            return Err(owner.no_split_continuation("outcomes"));
                        }
                        proof = proof
                            .edit_execution_presentation(|presentation| {
                                presentation.call_exit = Some(MaintenanceCallExit {
                                    offset,
                                    returned: false,
                                    certified_in_sibling: false,
                                });
                            })?
                            .0;
                        leaves.push(proof.clone());
                        return Ok(proof);
                    }
                    if let Some(assertions) = ensuring {
                        proof = proof
                            .check_named_sole_arm_interface("outcomes ensuring", assertions)?;
                    }
                } else if same_live_execution_point(&returned, &threw) {
                    proof = threw
                        .join_focused_call_outcomes_interface(
                            &record,
                            ensuring.clone().unwrap_or_default(),
                        )?
                        .restore_execution_tactic_attribution(&owner)?;
                } else {
                    return Err(at_call.step_error(
                        "the live arms of `outcomes` end at different program points, so they cannot rejoin",
                    ));
                }
                node = continuation;
                last_tactic = Some((*index, "outcomes"));
                continue;
            }
            InternalProofNode::Open {
                index,
                source_index,
                resource,
                body,
                continuation,
            } => {
                proof = proof.with_execution_tactic_index(*index)?;
                let scope = proof.begin_open(resource.clone(), *source_index)?;
                let Ok(scope) = advance_checked_open_scope(
                    scope,
                    body,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                )?
                else {
                    return Err(ClickError::new(format!(
                        "`{claim_label}` tactic {index}: `with` did not verify as a checked preservation operation"
                    )));
                };
                proof = scope.driver().complete_scope()?;
                node = continuation;
                last_tactic = Some((*index, "with"));
                continue;
            }
        };
    }
}

/// Retain a separate certificate for each path of a C branch whose arms
/// leave through different loop-rule or function destinations.
#[allow(clippy::too_many_arguments)]
fn advance_detached_maintenance_branch<'a>(
    proof: Proof<'a>,
    index: usize,
    source_index: usize,
    ensuring: Option<&[ProofAssertion]>,
    arms: [&InternalProofNode; 2],
    continuation: &InternalProofNode,
    pending: &[&InternalProofNode],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    claim_label: &crate::surface::ClaimId,
    leaves: &mut Vec<Proof<'a>>,
    refuted_case_paths: &mut Vec<(ExecutionProofState, ProofCertificate)>,
    unfinished: &mut Vec<UnfinishedPreservationPath<'a>>,
) -> Result<Proof<'a>, ClickError> {
    let (mut fork, record) = proof.split_focused_execution_branch()?;
    let mut any_continuing = false;
    for (take_then, arm) in [true, false].into_iter().zip(arms) {
        if record.arm_id(take_then).is_none() {
            note_dropped_execution_region(expansion_capture.as_deref_mut(), proof_site, arm);
            continue;
        }
        let focused = fork
            .focus_split_arm(&record, take_then)?
            .restore_branch_local_scope_from(&proof)
            .retain_preservation_branch_entry(&record, take_then, source_index)?;
        let finishing;
        let (prefix, region, finish_site) = if let Some(site) = direct_finish_site(arm) {
            let (before, after) = split_direct_finish(arm, site, 0);
            finishing = after;
            let prefix = advance_focused_execution_region(
                focused,
                Some(&record),
                &before,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                0,
            )?;
            (prefix, &finishing, Some(site))
        } else {
            let prefix = advance_focused_execution_region(
                focused,
                Some(&record),
                arm,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                0,
            )?;
            (prefix, continuation, None)
        };
        let Ok(mut prefix) = prefix else {
            return Err(proof.step_error("a `branch` arm did not complete its checked body"));
        };
        if let Some(site) = finish_site {
            prefix = prefix
                .at_source_tactic(site)
                .finish_source_branch_arm(&record)?;
        } else if prefix.is_at_function_exit()
            || prefix.execution_view()?.frontier.loop_control != LoopControlExit::BodyEnd
        {
            prefix = prefix.finish_source_branch_arm(&record)?;
        } else if prefix.is_at_region_boundary() {
            prefix = prefix.continue_arm_into_parent_frontier(&record)?;
        } else {
            return Err(prefix.step_error("`branch` arm must reach its boundary before continuing"));
        }
        if finish_site.is_none() {
            prefix = prefix.restore_branch_local_scope_from(&proof);
            if prefix.is_at_function_exit()
                || prefix.execution_view()?.frontier.loop_control != LoopControlExit::BodyEnd
            {
                leaves.push(prefix.clone());
                fork = prefix;
                continue;
            }
            any_continuing = true;
            if let Some(assertions) = ensuring {
                prefix = prefix.check_sole_arm_interface(assertions)?;
            }
        }
        fork = advance_preservation_region(
            prefix,
            region,
            if finish_site.is_some() { &[] } else { pending },
            None,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            claim_label,
            leaves,
            refuted_case_paths,
            unfinished,
            Some((index, "branch")),
        )?;
    }
    if !any_continuing && !ends_maintenance_after_split(continuation) {
        return Err(proof.step_error(
            "every live `branch` arm leaves this iteration; move the following tactics into the arms",
        ));
    }
    Ok(fork)
}

/// A `maintain` path that stopped inside the loop body because its script
/// ran out of tactics. The region keeps traversing its other paths after
/// meeting one, so a finished arm's back edge is still checked, and the
/// first of these is reported once those checks pass.
pub(in crate::surface::proof) struct UnfinishedPreservationPath<'a> {
    pub(in crate::surface::proof) proof: Proof<'a>,
    pub(in crate::surface::proof) last_tactic: Option<(usize, &'static str)>,
    /// Why the rest of the body did not run from where the script stopped.
    pub(in crate::surface::proof) walk_failure: Option<String>,
}

impl UnfinishedPreservationPath<'_> {
    /// The frontier report for this path, counting the paths in `leaves`
    /// as the ones already complete.
    pub(in crate::surface::proof) fn report(
        &self,
        claim_label: &str,
        leaves: &[Proof<'_>],
    ) -> ClickError {
        let error = match describe_unfinished_preservation(
            claim_label,
            &self.proof,
            leaves,
            self.last_tactic,
        ) {
            Some(frontier) => ClickError::new(match &self.walk_failure {
                Some(failure) => {
                    format!("{frontier}; the rest of the body did not run from there: {failure}")
                }
                None => frontier,
            }),
            None => ClickError::new(format!(
                "`{claim_label}` must execute exactly one complete loop-body iteration, ending at the body's end, a `continue`, a `break`, or the loop's test when it is false"
            )),
        };
        self.proof.attach_step_diagnostic(error)
    }
}

/// The report an unfinished `maintain` gets in place of the one-iteration
/// refusal: where in the loop body this path stopped, which tactic left it
/// there, what the body still holds ahead of it, and what the script's other
/// paths have already closed.
///
/// `None` means the path did not stop *inside* the body — it left through a
/// `return`, or ran past the body altogether — and the caller's refusal of a
/// complete-but-wrong iteration is the right diagnostic. A proof with no
/// execution frontier at all reports nothing here for the same reason: this is
/// a diagnostic, and it never replaces the caller's refusal with a complaint
/// of its own.
fn describe_unfinished_preservation(
    claim_label: &str,
    proof: &Proof<'_>,
    leaves: &[Proof<'_>],
    last_tactic: Option<(usize, &'static str)>,
) -> Option<String> {
    let view = proof.execution_view().ok()?;
    let FrontierPosition::StatementEntry { remaining } = &view.frontier.position else {
        return None;
    };
    let statement_index = view.frontier.next_statement_index;
    let head = match frontier_head_statement(remaining) {
        Some(statement) => format!("`{}`", describe_statement_head(statement)),
        // Only block ends are left: a `Skip` is a block the path has not
        // stepped out of, not a statement anyone wrote, and spelling it
        // `skip` in a diagnostic reads as an internal detail.
        None => "at the end of a block".to_string(),
    };
    let mut message = format!(
        "`{claim_label}` stopped inside the loop body: the frontier is at statement {statement_index}, {head}"
    );
    if let Some((index, name)) = last_tactic {
        message.push_str(&format!(", after tactic {index} `{name}`"));
    } else {
        message.push_str(", before any tactic ran");
    }
    let (breaks, continues) = remaining_body_exits(remaining);
    let mut ahead = vec!["the body's end".to_string()];
    if breaks > 0 {
        ahead.push(plural_exits(breaks, "break"));
    }
    if continues > 0 {
        ahead.push(plural_exits(continues, "continue"));
    }
    message.push_str(&format!(
        "; still ahead on this path: {}",
        join_list(&ahead)
    ));
    let mut closed = Vec::new();
    for (count, label) in [
        (
            count_leaves(leaves, LoopControlExit::BodyEnd),
            "the body's end",
        ),
        (count_leaves(leaves, LoopControlExit::Break), "a `break`"),
        (
            count_leaves(leaves, LoopControlExit::TestFalse),
            "the loop's test, false",
        ),
        (
            count_leaves(leaves, LoopControlExit::Continue),
            "a `continue`",
        ),
    ] {
        if count > 0 {
            closed.push(format!("{count} at {label}"));
        }
    }
    if closed.is_empty() {
        message.push_str(". No path of this `maintain` is complete yet");
    } else {
        message.push_str(&format!(". Already complete: {}", join_list(&closed)));
    }
    message.push_str(
        ". Every path a `maintain` opens must end at the body's end, a `continue`, a `break`, or the loop's test when it is false",
    );
    Some(message)
}

/// The next statement the path would actually execute: the leading `Skip`s a
/// block end leaves in the remaining program are not statements the author
/// wrote, so they are skipped. `None` when nothing but block ends remains.
fn frontier_head_statement(statement: &ProgramStatement) -> Option<&ProgramStatement> {
    match statement {
        ProgramStatement::Skip => None,
        ProgramStatement::Seq(statements) => statements
            .iter()
            .find_map(|statement| frontier_head_statement(statement)),
        other => Some(other),
    }
}

/// How many of the collected leaves left the body the given way.
fn count_leaves(leaves: &[Proof<'_>], control: LoopControlExit) -> usize {
    leaves
        .iter()
        .filter(|leaf| {
            leaf.execution_view()
                .is_ok_and(|view| view.frontier.loop_control == control)
        })
        .count()
}

/// The `break`s and `continue`s the rest of the body still contains, counting
/// only those that belong to this loop: a nested loop or `switch` owns its
/// own, so this does not descend into one.
fn remaining_body_exits(statement: &ProgramStatement) -> (usize, usize) {
    match statement {
        ProgramStatement::Break => (1, 0),
        ProgramStatement::Continue => (0, 1),
        ProgramStatement::Seq(statements) => {
            statements
                .iter()
                .fold((0, 0), |(breaks, continues), statement| {
                    let (statement_breaks, statement_continues) = remaining_body_exits(statement);
                    (breaks + statement_breaks, continues + statement_continues)
                })
        }
        ProgramStatement::If {
            then_branch,
            else_branch,
            ..
        } => {
            let (then_breaks, then_continues) = remaining_body_exits(then_branch);
            let (else_breaks, else_continues) = remaining_body_exits(else_branch);
            (then_breaks + else_breaks, then_continues + else_continues)
        }
        _ => (0, 0),
    }
}

/// `1 `break`` or `2 `break`s`, for a diagnostic list.
fn plural_exits(count: usize, keyword: &str) -> String {
    if count == 1 {
        format!("1 `{keyword}`")
    } else {
        format!("{count} `{keyword}`s")
    }
}

/// `a`, `a and b`, `a, b, and c`.
fn join_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [first, second] => format!("{first} and {second}"),
        [rest @ .., last] => format!("{}, and {last}", rest.join(", ")),
    }
}

/// Runs one group of a preservation `match`'s live constructor arms, halving
/// the group with the same frontier split the entry-time driver uses until a
/// single arm remains.
///
/// Nothing joins: each arm's path reaches the loop's typed boundary as its own
/// leaf, keeping the resource state that arm folded before the back edge. The
/// certificate is reassembled from those leaves by path-aligned merging, which
/// rebuilds this `match` from the arm case each leaf recorded.
#[allow(clippy::too_many_arguments)]
fn advance_preservation_match_group<'a>(
    proof: Proof<'a>,
    plan: &super::super::proof_object::ExecutionMatchPlan,
    arms: &[InternalProofNode],
    live: &[usize],
    pending: &[&InternalProofNode],
    joining: Option<(Option<&[ProofAssertion]>, &InternalProofNode)>,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    claim_label: &crate::surface::ClaimId,
    leaves: &mut Vec<Proof<'a>>,
    refuted_case_paths: &mut Vec<(ExecutionProofState, ProofCertificate)>,
    unfinished: &mut Vec<UnfinishedPreservationPath<'a>>,
    split_depth: usize,
    last_tactic: Option<(usize, &'static str)>,
) -> Result<Proof<'a>, ClickError> {
    if split_depth >= MAX_CHECKED_EXECUTION_SPLIT_DEPTH {
        return Err(ClickError::new(format!(
            "`{claim_label}`: proof `match` splits deeper than the checked split bound of {MAX_CHECKED_EXECUTION_SPLIT_DEPTH}"
        )));
    }
    let [index] = live else {
        let (left, right) = live.split_at(live.len() / 2);
        if left.is_empty() {
            return Err(ClickError::new(format!(
                "`{claim_label}`: proof `match` needs at least one live constructor arm"
            )));
        }
        let (mut proof, record) = proof.split_execution_match_group(plan.condition(left))?;
        for (take_left, group) in [(true, left), (false, right)] {
            let focused = proof.focus_execution_if_arm(&record, take_left)?;
            proof = advance_preservation_match_group(
                focused,
                plan,
                arms,
                group,
                pending,
                joining,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                claim_label,
                leaves,
                refuted_case_paths,
                unfinished,
                split_depth + 1,
                last_tactic,
            )?;
        }
        return Ok(proof);
    };
    let index = *index;
    let proof = proof.enter_execution_match_arm(plan, index)?;
    // An arm with no tactics reaches the region's end at once. Say so in a
    // frontier report, rather than "after tactic N `match`", which reads as
    // if the `match` itself were the last thing that ran.
    let last_tactic = if matches!(arms[index], InternalProofNode::Done) {
        last_tactic.map(|(tactic_index, _)| (tactic_index, "match, inside an arm with no tactics"))
    } else {
        last_tactic
    };
    advance_preservation_arm(
        proof,
        &arms[index],
        pending,
        joining,
        |proof| proof.leave_execution_match_arm(plan),
        expansion_capture,
        proof_site,
        owning_source_index,
        claim_label,
        leaves,
        refuted_case_paths,
        unfinished,
        last_tactic,
    )
}

/// Advances one sibling arm of an in-`Proof` execution split through its
/// linear source tactics, on a proof focused at that arm's recorded goal.
/// Every operation is the ordinary focused `Proof` form; the bounded arm
/// frontier itself refuses source steps past the arm's typed region
/// boundary, so a source `branch` arm must stop at its shared
/// continuation. Only expanded and smart step layers may continue past a
/// boundary, through their own split records.
fn advance_focused_execution_arm<'a>(
    proof: Proof<'a>,
    tactics: &[IndexedTactic],
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<Proof<'a>> {
    advance_focused_execution_arm_in_branch(
        proof,
        tactics,
        expansion_capture,
        proof_site,
        owning_source_index,
        None,
    )
}

fn advance_focused_execution_arm_in_branch<'a>(
    mut proof: Proof<'a>,
    tactics: &[IndexedTactic],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    enclosing_branch: Option<&ExecutionSplit<'a>>,
) -> Driven<Proof<'a>> {
    for indexed in tactics {
        if let Some(closed) = close_refuted_execution_path(
            &proof,
            indexed,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        )? {
            return Ok(Ok(closed));
        }
        proof = proof.at_source_tactic(indexed.source_index);
        // The implicit closer at a live frontier first runs the C that
        // remains, as in a linear continuation, then closes at exit.
        if matches!(indexed.tactic, ProofTactic::ImplicitSolve) && !proof.is_at_function_exit() {
            refuse_implicit_tail_when_disabled(&proof)?;
            let execute = IndexedTactic {
                index: indexed.index,
                source_index: indexed.source_index,
                tactic: ProofTactic::SmartExecute,
            };
            let claim_label = proof.claim_label().as_str().to_string();
            proof = driven!(apply_frontier_source_tactic(
                proof,
                &execute,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                Some(&claim_label),
            ));
        }
        if proof.is_at_function_exit() {
            if let Some(reason) = post_exit_execution_tactic_error(&indexed.tactic) {
                return Err(proof
                    .at_source_tactic(indexed.source_index)
                    .step_error(reason)
                    .with_failed_tactic(tactic_name(&indexed.tactic)));
            }
            let Some(post_tactic) = flat_post_execution_tactic(&indexed.tactic) else {
                return decline();
            };
            proof = proof.defer_post_execution_source_tactic(
                indexed.index,
                indexed.source_index,
                post_tactic,
                expansion_capture.as_deref_mut(),
            )?;
            continue;
        }
        if !SourceContext::ExecutionFrontier.admits(&indexed.tactic) {
            if matches!(indexed.tactic, ProofTactic::Close | ProofTactic::Solve) {
                let name = tactic_name(&indexed.tactic);
                return Err(proof
                    .at_source_tactic(indexed.source_index)
                    .step_error(closer_before_exit_reason(&proof, name))
                    .with_failed_tactic(name));
            }
            return decline();
        }
        if let (Some(branch), ProofTactic::Loop(clause)) = (enclosing_branch, &indexed.tactic) {
            proof = proof.apply_frontier_local_loop_in_branch(
                expansion_capture.as_deref_mut(),
                clause,
                indexed.index,
                indexed.source_index,
                branch,
            )?;
            continue;
        }
        let claim_label = proof.claim_label().as_str().to_string();
        let next = driven!(apply_frontier_source_tactic(
            proof,
            indexed,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            Some(&claim_label),
        ));
        proof = next;
    }
    Ok(Ok(proof))
}

/// Checks the proof prefix of a match arm that ends by refuting itself.
/// Unlike [`advance_focused_execution_arm`], it never defers a tactic to the
/// post-execution phase at function exit: the refuted arm has no outcome
/// path for a deferred tactic to run on. Each prefix tactic is checked in
/// the arm's own state without executing C.
fn advance_refuting_bridge<'a>(
    mut proof: Proof<'a>,
    tactics: &[IndexedTactic],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<Proof<'a>> {
    if !tactics.is_empty() && proof.is_at_function_exit() {
        (proof, ()) = proof.edit_execution_presentation(|presentation| {
            presentation.refuting_exit_match_arm = true;
        })?;
    }
    for indexed in tactics {
        proof = proof.at_source_tactic(indexed.source_index);
        let claim_label = proof.claim_label().as_str().to_string();
        proof = driven!(apply_frontier_source_tactic(
            proof,
            indexed,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            Some(&claim_label),
        ));
    }
    Ok(Ok(proof))
}

fn execution_region_leading_tactic(region: &InternalProofNode) -> Option<&IndexedTactic> {
    let InternalProofNode::Linear { tactics, .. } = region else {
        return None;
    };
    tactics.first()
}

fn source_successor_if_arm_step(indexed: &IndexedTactic) -> Option<(usize, usize, bool)> {
    match &indexed.tactic {
        ProofTactic::Step => Some((indexed.index, indexed.source_index, true)),
        _ => None,
    }
}

fn record_source_successor_smart_expansions(
    arm_steps: &[(usize, usize, bool); 2],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) {
    let Some(site) = proof_site else {
        return;
    };
    for (_, source_index, smart) in arm_steps {
        if *smart
            && *source_index != owning_source_index
            && capture_selects_source(expansion_capture.as_deref(), site, *source_index)
        {
            record_proof_site_tactic_expansion(
                expansion_capture.as_deref_mut(),
                site,
                *source_index,
                &[ProofTactic::Step],
            );
        }
    }
}

/// Advances a structural source region after its first linear tactic was
/// already consumed by the operation that created the focused Proof arms.
/// The untouched continuation is borrowed directly, so this cursor retains
/// no semantic state and does not clone the proof tree.
fn advance_focused_execution_region_after_leading_tactic<'a>(
    proof: Proof<'a>,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    region: &InternalProofNode,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<Proof<'a>> {
    let InternalProofNode::Linear {
        tactics,
        continuation,
    } = region
    else {
        return decline();
    };
    let Some(_) = tactics.first() else {
        return decline();
    };
    let proof = driven!(advance_focused_execution_arm(
        proof,
        &tactics[1..],
        expansion_capture.as_deref_mut(),
        proof_site,
        owning_source_index,
    ));
    // The rest of the arm continues the arm's own region: `depth` already
    // charges this arm, so the continuation is not a level of its own.
    advance_focused_execution_region(
        proof,
        enclosing_record,
        continuation,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
    )
}

/// Advances the supported structural grammar of one checked execution arm.
/// Nested branches recurse through the same typed split/arm/join helper; the
/// enclosing split record remains only the checked stop boundary for linear
/// source steps.
fn advance_execution_match<'a>(
    proof: Proof<'a>,
    source: &Arc<ProofMatch>,
    source_index: usize,
    arms: &[InternalProofNode],
    function_continuation: Option<&InternalProofNode>,
    require_join: bool,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool)> {
    let proof = proof.prepare_execution_match(
        source.ensuring.is_some() || function_continuation.is_some(),
        source_index,
    )?;
    advance_prepared_execution_match(
        proof,
        source,
        arms,
        function_continuation,
        require_join,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
    )
}

fn close_refuted_arm<'a>(proof: &Proof<'a>, source_index: usize) -> Result<Proof<'a>, ClickError> {
    proof
        .driver()
        .apply_step_at(ProofStep::CloseUnreachable, source_index)
}

fn refuting_arm_prefix(arm: &InternalProofNode) -> Option<(&[IndexedTactic], &IndexedTactic)> {
    let InternalProofNode::Linear {
        tactics,
        continuation,
    } = arm
    else {
        return None;
    };
    let (last, prefix) = tactics.split_last()?;
    (matches!(
        last.tactic,
        ProofTactic::Close | ProofTactic::CloseUnreachable
    ) && matches!(continuation.as_ref(), InternalProofNode::Done)
        && prefix
            .iter()
            .all(|indexed| bridges_without_executing(&indexed.tactic)))
    .then_some((prefix, last))
}

/// Checks the existing model-match rule from its exact prepared marker.
/// Both ordinary execution and resource scopes use this same driver.
fn advance_prepared_execution_match<'a>(
    proof: Proof<'a>,
    source: &Arc<ProofMatch>,
    arms: &[InternalProofNode],
    function_continuation: Option<&InternalProofNode>,
    require_join: bool,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool)> {
    let starts_at_exit = proof.is_at_function_exit();
    let marker = proof.checkpoint();
    let mut plan = proof.plan_execution_match(source)?;
    // A terminal closer can exclude a constructor before executing C.
    // Run the arm's proof prefix so it can establish the refutation in
    // the arm's own state. Publish its capture only if the arm is excluded.
    for (index, arm) in arms.iter().enumerate() {
        if plan.excluded_certificate(index).is_some() {
            continue;
        }
        let Some((bridge, last)) = refuting_arm_prefix(arm) else {
            continue;
        };
        let probe = matches!(last.tactic, ProofTactic::Close)
            && proof.is_at_function_exit()
            && !plan.arm_holds_false(index);
        if probe && bridge.is_empty() {
            continue;
        }
        let scoped = proof.enter_execution_match_arm(&plan, index)?;
        let entered = scoped.checkpoint();
        // The bridge records into a copy of the expansion capture: a bridge
        // that fails leaves the arm to the live driver below, which runs the
        // same tactics again and must find the capture as it was.
        let mut bridge_capture = expansion_capture.as_deref().cloned();
        let advanced = advance_refuting_bridge(
            scoped,
            bridge,
            bridge_capture.as_mut(),
            proof_site,
            owning_source_index,
        );
        // At function exit a live arm can depend on the outcome. If its
        // frontier bridge fails, keep it for the normal outcome driver.
        let advanced = if probe {
            attempt::candidate_outcome(advanced)?
        } else {
            Some(advanced?)
        };
        let Some(Ok(scoped)) = advanced else {
            continue;
        };
        let scoped = scoped.at_source_tactic(last.source_index);
        let Some(partition) = scoped.execution_match_arm_unreachable(&plan, index) else {
            continue;
        };
        if let (Some(capture), Some(bridged)) = (expansion_capture.as_deref_mut(), bridge_capture) {
            *capture = bridged;
        }
        let closed = close_refuted_arm(&scoped, last.source_index)?;
        closed.finish_execution_match_arm_exclusion(&mut plan, index, &entered, partition)?;
        if last.source_index != owning_source_index
            && let Some(site) = proof_site
            && capture_selects_source(expansion_capture.as_deref(), site, last.source_index)
        {
            record_proof_site_tactic_expansion(
                expansion_capture.as_deref_mut(),
                site,
                last.source_index,
                &[ProofTactic::CloseUnreachable],
            );
        }
    }
    // A checked refutation covers its dead constructor without a C outcome,
    // so only the live arms are executed and joined. Certificates are placed by
    // constructor index, not by the order the live arms are visited.
    let mut certificates: Vec<Option<ProofCertificate>> = (0..arms.len())
        .map(|index| plan.excluded_certificate(index).cloned())
        .collect();
    let live = plan.live_cases();
    if live.is_empty() {
        let certificates = certificates
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| proof.step_error("match lost a checked constructor refutation"))?;
        let proof = proof.finish_refuted_execution_match(&plan)?;
        let proof =
            proof.finish_execution_match(&marker, source, certificates, plan.take_trace())?;
        return Ok(Ok((proof, true)));
    }
    if !starts_at_exit && !require_join {
        let mut checked = Vec::with_capacity(live.len());
        let mut finished = Vec::new();
        for &index in &live {
            let finish = direct_finish_site(&arms[index]).is_some();
            let advanced = driven!(advance_execution_match_group(
                proof.clone(),
                &plan,
                arms,
                &[index],
                &mut certificates,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth,
                0,
                None,
                finish,
                false,
            ));
            if advanced.is_at_function_exit() {
                finished.push(index);
            }
            checked.push(CheckedCaseGroup {
                indices: vec![index],
                proof: advanced,
            });
        }
        let (joined, suffix) = driven!(join_checked_cases(
            &proof,
            checked,
            "match",
            |indices| plan.condition(indices),
            source.ensuring.as_deref(),
            function_continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
            depth,
        ));
        let certificates = certificates
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| joined.step_error("match lost a checked constructor arm"))?;
        let terminal = joined.is_at_function_exit();
        let mut written = (**source).clone();
        if terminal && suffix.is_none() {
            written.ensuring = None;
        }
        let joined = joined.finish_execution_match_with_continuation(
            &marker,
            &written,
            certificates,
            plan.take_trace(),
            suffix,
            &finished,
        )?;
        return if terminal {
            Ok(Ok((joined.finish_execution_split("match")?, true)))
        } else {
            Ok(Ok((joined, false)))
        };
    }
    let proof = driven!(advance_execution_match_group(
        proof,
        &plan,
        arms,
        &live,
        &mut certificates,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
        0,
        source.ensuring.as_deref(),
        false,
        require_join,
    ));
    let Some(certificates) = certificates.into_iter().collect::<Option<Vec<_>>>() else {
        return Err(ClickError::new(
            "proof `match` left a constructor without a checked arm certificate",
        ));
    };
    let returns = !starts_at_exit && proof.is_at_function_exit();
    if returns
        && let Some(continuation) = function_continuation
        && !ends_after_split(continuation)
    {
        return Err(proof.no_split_continuation("match"));
    }
    let mut terminal_source;
    let source = if returns {
        terminal_source = (**source).clone();
        terminal_source.ensuring = None;
        &terminal_source
    } else {
        source
    };
    let proof = proof.finish_execution_match(&marker, source, certificates, plan.take_trace())?;
    if returns {
        return Ok(Ok((proof.finish_execution_split("match")?, true)));
    }
    if plan.has_sole_live_case()
        && let Some(assertions) = source.ensuring.as_deref()
    {
        return Ok(Ok((proof.check_sole_arm_interface(assertions)?, false)));
    }
    Ok(Ok((proof, false)))
}

#[allow(clippy::too_many_arguments)]
fn advance_execution_match_group<'a>(
    proof: Proof<'a>,
    plan: &super::super::proof_object::ExecutionMatchPlan,
    arms: &[InternalProofNode],
    live: &[usize],
    certificates: &mut [Option<ProofCertificate>],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
    split_depth: usize,
    ensuring: Option<&[ProofAssertion]>,
    finishing: bool,
    require_join: bool,
) -> Driven<Proof<'a>> {
    if depth >= MAX_CHECKED_EXECUTION_REGION_DEPTH {
        return decline_region_depth();
    }
    if split_depth >= MAX_CHECKED_EXECUTION_SPLIT_DEPTH {
        return decline();
    }
    let [index] = live else {
        let (left, right) = live.split_at(live.len() / 2);
        if left.is_empty() {
            return Err(ClickError::new(
                "proof `match` needs at least one live constructor arm",
            ));
        }
        let starts_at_exit = proof.is_at_function_exit();
        let (mut proof, record) = proof.split_execution_match_group(plan.condition(left))?;
        let mut first_arm = None;
        for (side, (take_left, group)) in [(true, left), (false, right)].into_iter().enumerate() {
            let focused = proof.focus_execution_if_arm(&record, take_left)?;
            let next = driven!(advance_execution_match_group(
                focused,
                plan,
                arms,
                group,
                certificates,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth,
                split_depth + 1,
                ensuring,
                finishing,
                require_join,
            ));
            if side == 0 {
                first_arm = Some(next.clone());
            }
            proof = next;
        }
        let first_arm = first_arm.expect("a partitioned match checks its first group");
        if same_live_execution_point(&first_arm, &proof) {
            return Ok(Ok(proof.join_focused_execution_if_interface(
                &record,
                ensuring.unwrap_or_default().to_vec(),
            )?));
        }
        if require_join {
            return decline();
        }
        let at_exit = [first_arm.is_at_function_exit(), proof.is_at_function_exit()];
        if at_exit == [true, true] && (ensuring.is_none() || finishing || !starts_at_exit) {
            return Ok(Ok(proof.join_focused_execution_if_terminal(&record)?));
        }
        // With an interface, each split of the constructor family rejoins
        // through it: the halves of a wider `match` are joined pairwise, and
        // a half that was itself joined already holds the interface's state.
        if let Some(assertions) = ensuring {
            if at_exit != [false, false] {
                return Err(ClickError::new(
                    "an arm of this proof `match` reached function exit, so its `ensuring` interface has nothing to rejoin",
                ));
            }
            return Ok(Ok(proof.join_focused_execution_if_interface(
                &record,
                assertions.to_vec(),
            )?));
        }
        return Err(proof
            .step_error("each proof `match` arm must reach function exit")
            .with_failed_tactic("match")
            .with_proof_refusal(ProofRefusal::IncompleteProof));
    };
    let index = *index;
    let proof = proof.enter_execution_match_arm(plan, index)?;
    let marker = proof.checkpoint();
    let proof = if finishing {
        let position = direct_finish_site(&arms[index])
            .ok_or_else(|| proof.step_error("finishing match arm lost its goal route"))?;
        driven!(advance_finishing_function_arm(
            proof,
            FinishRoute::Dispatch,
            &arms[index],
            position,
            0,
            expansion_capture,
            proof_site,
            owning_source_index,
            depth + 1,
        ))
    } else {
        driven!(advance_focused_execution_region(
            proof,
            None,
            &arms[index],
            expansion_capture,
            proof_site,
            owning_source_index,
            depth + 1,
        ))
    };
    if require_join && (proof.is_at_function_exit() || proof.is_at_region_boundary()) {
        return decline();
    }
    certificates[index] = Some(proof.execution_match_arm_certificate(&marker)?);
    proof.record_execution_match_arm_trace(plan, index, &marker);
    // An arm that finished the function leaves its binders to the closers
    // written after the `match`, which close its path.
    if proof.is_at_function_exit() {
        return Ok(Ok(proof.leave_terminal_execution_match_arm(plan)?));
    }
    Ok(Ok(proof.leave_execution_match_arm(plan)?))
}

fn advance_focused_execution_region<'a>(
    proof: Proof<'a>,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    region: &InternalProofNode,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<Proof<'a>> {
    advance_focused_execution_region_with_branch_continuation(
        proof,
        enclosing_record,
        region,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn advance_call_outcome_arms<'a>(
    owner: &Proof<'a>,
    split: Proof<'a>,
    record: &ExecutionSplit<'a>,
    arms: [&InternalProofNode; 2],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<[Proof<'a>; 2]> {
    let mut advance = |proof: Proof<'a>, returned, arm| -> Driven<Proof<'a>> {
        let focused = proof.focus_call_outcome_arm(record, returned, owner)?;
        let next = if let Some(site) = direct_finish_site(arm) {
            driven!(advance_finishing_function_arm(
                focused,
                FinishRoute::Dispatch,
                arm,
                site,
                0,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
            ))
        } else {
            driven!(advance_focused_execution_region(
                focused,
                Some(record),
                arm,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
            ))
        };
        Ok(Ok(next.leave_call_outcome_arm(owner)))
    };
    let returned = driven!(advance(split, true, arms[0]));
    let threw = driven!(advance(returned.clone(), false, arms[1]));
    Ok(Ok([returned, threw]))
}

/// Discharges every retained terminal-case join through its original Proof
/// lineage. No case can escape without reaching exit and checking its join.
fn join_terminal_execution_cases<'a>(
    mut proof: Proof<'a>,
    cases: &mut Vec<(
        super::super::proof_object::ExecutionProofCaseSplit<'a>,
        Proof<'a>,
    )>,
) -> Driven<Proof<'a>> {
    while let Some((record, owner)) = cases.pop() {
        proof = driven!(finish_terminal_if_arm(proof));
        proof = proof
            .join_focused_execution_if_terminal(&record)?
            .restore_execution_tactic_attribution(&owner)?;
    }
    Ok(Ok(proof))
}

/// A mixed call-outcome join needs the enclosing branch's source continuation
/// while its normal sibling is still open. The split record already owns the
/// checked frontier transition; this parameter only identifies the proof
/// region to run after that transition.
///
/// `depth` is the nesting depth of the region this cursor is in. Descending
/// into an arm, a `then`/`else` case, or a call outcome opens a region one
/// level deeper. A node's continuation is the rest of the region the node
/// sits in, so it runs at the same depth; this loop walks it iteratively, so
/// a long run of sibling regions reserves no Rust stack. The only recursion is
/// into a nested region (charged a level) or into the rest of the proof run
/// inside a continuing arm (charged at that arm's level). Once a first case
/// has exited, its remaining else case is walked here with a retained join
/// record, so a sequence of early returns does not grow the Rust stack.
fn advance_focused_execution_region_with_branch_continuation<'a>(
    mut proof: Proof<'a>,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    region: &InternalProofNode,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
    branch_continuation: Option<&InternalProofNode>,
) -> Driven<Proof<'a>> {
    #[cfg(test)]
    DEEPEST_REGION_DEPTH.with(|deepest| deepest.set(deepest.get().max(depth)));
    if depth >= MAX_CHECKED_EXECUTION_REGION_DEPTH {
        return decline_region_depth();
    }
    let mut region = region;
    let mut branch_continuation = branch_continuation;
    let mut terminal_cases: Vec<(
        super::super::proof_object::ExecutionProofCaseSplit<'a>,
        Proof<'a>,
    )> = Vec::new();
    'regions: loop {
        if proof.ends_with_frontier_close() {
            return join_terminal_execution_cases(proof, &mut terminal_cases);
        }
        // A written `match`, `if`, `cases`, or `branch` is a control tactic:
        // its own planning and joins charge its budget, not the enclosing one.
        let _node_scope = TacticTiming::structural_node(
            proof.claim_label().as_str(),
            region,
            proof.execution_frontier_index().unwrap_or_default(),
        );
        match region {
            InternalProofNode::Match {
                index,
                source_index,
                proof_match,
                arms,
                continuation,
                ..
            } => {
                // Like every other structure in this region, the match is
                // attributed to its own tactic only while it runs. Its
                // result continues the enclosing region (an enclosing
                // branch arm, case, or outcome), so it carries the owner's
                // exact diagnostic context back out: the enclosing join and
                // certificate checkpoint compare that context by identity.
                if proof.is_at_function_exit()
                    && let Ok(deferred) = defer_post_execution_match(
                        proof.clone(),
                        *index,
                        *source_index,
                        proof_match,
                        arms,
                        continuation,
                        expansion_capture.as_deref_mut(),
                    )?
                {
                    proof = deferred;
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                let owner = proof.clone();
                let at_match = proof.with_execution_tactic_index(*index)?;
                let function_continuation = (enclosing_record.is_none()
                    && arms.iter().any(|arm| direct_finish_site(arm).is_some()))
                .then_some(continuation.as_ref());
                let (matched, consumed) = driven!(advance_execution_match(
                    at_match,
                    proof_match,
                    *source_index,
                    arms,
                    function_continuation,
                    false,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    depth,
                ));
                // A rejoined `match` leaves its continuation to run once.
                proof = matched.restore_execution_tactic_attribution(&owner)?;
                if consumed {
                    return join_terminal_execution_cases(proof, &mut terminal_cases);
                }
                region = continuation;
                branch_continuation = None;
            }
            InternalProofNode::Done => {
                return join_terminal_execution_cases(proof, &mut terminal_cases);
            }
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                let advanced = driven!(advance_focused_execution_arm_in_branch(
                    proof,
                    tactics,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    enclosing_record,
                ));
                // The linear run continues this region, and so does the
                // control node it ends at: only that node's arms nest. The
                // enclosing branch's continuation is still the one a mixed
                // call-outcome join inside this region runs.
                proof = advanced;
                region = continuation;
            }
            InternalProofNode::SwitchBranch {
                index,
                source_index,
                branch,
                continuation,
            } => {
                let owner = proof.clone();
                let (advanced, consumed) = driven!(advance_switch_branch(
                    proof,
                    branch,
                    *index,
                    *source_index,
                    continuation,
                    enclosing_record,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    depth,
                ));
                proof = advanced.restore_execution_tactic_attribution(&owner)?;
                if consumed {
                    return join_terminal_execution_cases(proof, &mut terminal_cases);
                }
                region = continuation;
                branch_continuation = None;
            }
            InternalProofNode::Branch {
                index,
                source_index,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            } => {
                let owner = proof.clone();
                let (nested, _, certificate, consumed_continuation) =
                    driven!(try_advance_checked_execution_branch(
                        proof.at_source_tactic(*source_index),
                        *index,
                        ensuring,
                        then_branch,
                        else_branch,
                        continuation,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        depth,
                    ));
                proof = nested.restore_execution_tactic_attribution(&owner)?;
                if let Some(site) = proof_site
                    && capture_selects_source(expansion_capture.as_deref(), site, *source_index)
                {
                    record_proof_site_tactic_expansion(
                        expansion_capture.as_deref_mut(),
                        site,
                        *source_index,
                        &certificate
                            .expect("an expansion request retains the nested branch certificate")
                            .to_proof_tactics(),
                    );
                }
                if consumed_continuation {
                    return join_terminal_execution_cases(proof, &mut terminal_cases);
                }
                region = continuation;
                branch_continuation = None;
            }
            InternalProofNode::Open {
                index,
                source_index,
                resource,
                body,
                continuation,
            } => {
                if proof.is_at_function_exit() {
                    let open = post_execution_open(&proof, *index, *source_index, resource, body)?;
                    proof = proof.defer_post_execution_source_tactic(
                        *index,
                        *source_index,
                        open,
                        expansion_capture.as_deref_mut(),
                    )?;
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                let owner = proof.clone();
                let opened = proof.with_execution_tactic_index(*index)?;
                let scope = opened.begin_open(resource.clone(), *source_index)?;
                let scope = driven!(advance_checked_open_scope(
                    scope,
                    body,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                ));
                proof = scope
                    .driver()
                    .complete_scope()?
                    .restore_execution_tactic_attribution(&owner)?;
                region = continuation;
                branch_continuation = None;
            }
            InternalProofNode::CallOutcomes {
                index,
                ensuring,
                payload_bindings,
                returned_branch,
                threw_branch,
                continuation,
                ..
            } => {
                if proof.is_at_function_exit() {
                    return Err(proof.with_execution_tactic_index(*index)?.step_error(
                        "`outcomes` requires a maybe-throwing call at the execution frontier",
                    ));
                }
                let owner = proof.clone();
                let at_outcomes = proof.with_execution_tactic_index(*index)?;
                let Some((split, record)) =
                    at_outcomes.split_focused_call_outcomes(payload_bindings.clone())?
                else {
                    return decline_unplaced("outcomes", *index);
                };
                let [returned, mut advanced] = driven!(advance_call_outcome_arms(
                    &owner,
                    split,
                    &record,
                    [returned_branch, threw_branch],
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    depth,
                ));
                if same_live_execution_point(&returned, &advanced) {
                    proof = advanced
                        .join_focused_call_outcomes_interface(
                            &record,
                            ensuring.clone().unwrap_or_default(),
                        )?
                        .restore_execution_tactic_attribution(&owner)?;
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                let live = ContinuingArms::for_split(&advanced, &record);
                if let ContinuingArms::Only(first) = live {
                    let (Some(enclosing_record), Some(branch_continuation)) =
                        (enclosing_record, branch_continuation)
                    else {
                        return decline_unplaced("outcomes", *index);
                    };
                    let mut continuing = advanced
                        .focus_split_arm(&record, first)?
                        .restore_branch_local_scope_from(&owner);
                    if let Some(assertions) = ensuring {
                        continuing = continuing
                            .check_named_sole_arm_interface("outcomes ensuring", assertions)?;
                    }
                    let continuing = driven!(advance_focused_execution_region(
                        continuing,
                        Some(enclosing_record),
                        continuation,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        depth + 1,
                    ));
                    if !continuing.is_at_region_boundary() {
                        return decline_unplaced("outcomes", *index);
                    }
                    let continuing =
                        continuing.continue_arm_into_parent_frontier(enclosing_record)?;
                    // The enclosing branch's continuation runs inside the
                    // continuing outcome, so it is charged at that
                    // outcome's level: this is a genuine nested descent.
                    let continued = driven!(advance_focused_execution_region(
                        continuing,
                        Some(enclosing_record),
                        branch_continuation,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        depth + 1,
                    ));
                    advanced = continued;
                }
                if !advanced.is_at_function_exit() {
                    return decline_unplaced("outcomes", *index);
                }
                if live == ContinuingArms::Neither && !ends_after_split(continuation) {
                    return Err(owner.no_split_continuation("outcomes"));
                }
                let joined = advanced
                    .join_focused_call_outcomes_terminal(&record)?
                    .finish_execution_split("outcomes")?;
                proof = joined.restore_execution_tactic_attribution(&owner)?;
                if matches!(live, ContinuingArms::Only(_)) {
                    return join_terminal_execution_cases(proof, &mut terminal_cases);
                }
                region = continuation;
                branch_continuation = None;
            }
            InternalProofNode::Cases {
                index,
                source_index,
                disjunction,
                ensuring,
                then_branch,
                else_branch,
                continuation,
            } => {
                if proof.is_at_function_exit() {
                    proof = driven!(defer_post_execution_case_split(
                        proof,
                        *index,
                        *source_index,
                        disjunction,
                        true,
                        ensuring.as_deref(),
                        then_branch,
                        else_branch,
                        continuation,
                        expansion_capture.as_deref_mut(),
                    ));
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                let owner = proof.clone();
                let proof_at_cases = proof
                    .with_execution_tactic_index(*index)?
                    .prepare_entry_interface()?;
                let proof_at_cases = proof_at_cases
                    .driver()
                    .prove_cases_disjunction(disjunction)?;
                let (joined, consumed) = driven!(advance_execution_cases(
                    proof_at_cases,
                    disjunction,
                    ensuring.as_deref(),
                    then_branch,
                    else_branch,
                    enclosing_record.is_none().then_some(continuation.as_ref()),
                    enclosing_record,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    depth,
                ));
                proof = joined.restore_execution_tactic_attribution(&owner)?;
                if consumed {
                    return join_terminal_execution_cases(proof, &mut terminal_cases);
                }
                region = continuation;
                branch_continuation = None;
                continue;
            }
            InternalProofNode::If {
                index,
                source_index,
                condition,
                ensuring,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                if proof.is_at_function_exit() {
                    proof = driven!(defer_post_execution_case_split(
                        proof,
                        *index,
                        *source_index,
                        condition,
                        false,
                        ensuring.as_deref(),
                        then_branch,
                        else_branch,
                        continuation,
                        expansion_capture.as_deref_mut(),
                    ));
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                let owner = proof.clone();
                let mut proof_at_if = proof
                    .with_execution_tactic_index(*index)?
                    // The split's trace and refusals name the `if` itself, so
                    // `--trace-to` a line in one arm finds that arm.
                    .at_source_tactic(*source_index);
                if ensuring.is_some() {
                    proof_at_if = proof_at_if.prepare_entry_interface()?;
                }
                let branch_prefix = expanded_execution_if_has_branch_prefix(
                    then_branch,
                    else_branch,
                    ensuring.is_none(),
                ) && matches!(continuation.as_ref(), InternalProofNode::Done);
                let expanded_steps = if branch_prefix || ensuring.is_none() {
                    match expanded_execution_if_steps(then_branch, else_branch) {
                        Ok(steps) => steps,
                        Err(decline) => return Ok(Err(decline)),
                    }
                } else {
                    None
                };
                if branch_prefix
                    && expanded_steps.is_none()
                    && proof_at_if.frontier_is_execution_branch(condition)?
                {
                    let (split, record) = proof_at_if.split_focused_execution_branch()?;
                    if ensuring.is_none()
                        && matches!(continuation.as_ref(), InternalProofNode::Done)
                        && let Some(take_then) = record.sole_feasible_arm()
                    {
                        let arm = if take_then { then_branch } else { else_branch };
                        let (focused, remaining, arm_continuation) =
                            checked_expanded_execution_arm_prefix(
                                &split, &record, take_then, condition, arm,
                            )?;
                        if focused.is_at_region_boundary() {
                            let joined = focused
                                .join_focused_execution_split(&record, false, None)?
                                .restore_execution_tactic_attribution(&owner)?;
                            let next = driven!(advance_focused_execution_arm(
                                joined,
                                remaining,
                                expansion_capture.as_deref_mut(),
                                proof_site,
                                owning_source_index,
                            ));
                            proof = next;
                            region = arm_continuation;
                            continue;
                        }
                    }
                    let arms = driven!(advance_checked_branch_arms(
                        split,
                        &record,
                        Some(condition),
                        ensuring,
                        then_branch,
                        else_branch,
                        continuation,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        depth,
                    ));
                    proof = arms
                        .advanced
                        .join_focused_execution_split(&record, arms.empty, arms.join_interface)?
                        .restore_execution_tactic_attribution(&owner)?;
                    proof.note_trace_join_continuation_arm(arms.continuation_arm);
                    region = if arms.consumed_continuation {
                        &DONE_PROOF
                    } else {
                        continuation
                    };
                    branch_continuation = None;
                    continue;
                }
                if ensuring.is_none()
                    && let Some((then_steps, else_steps)) = expanded_steps
                    && proof_at_if.frontier_is_execution_branch(condition)?
                {
                    proof = proof_at_if
                        .driver()
                        .apply_expanded_execution_if(condition, &then_steps, &else_steps)?
                        .restore_execution_tactic_attribution(&owner)?;
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                let proof_at_if = proof_at_if.prepare_entry_interface()?;
                let arm_steps = match (
                    execution_region_leading_tactic(then_branch),
                    execution_region_leading_tactic(else_branch),
                ) {
                    (Some(then_tactic), Some(else_tactic)) => match (
                        source_successor_if_arm_step(then_tactic),
                        source_successor_if_arm_step(else_tactic),
                    ) {
                        (Some(then_step), Some(else_step)) => Some([then_step, else_step]),
                        _ => None,
                    },
                    _ => None,
                };
                // An `ensuring` interface joins the arms where they end, so
                // their leading steps are not folded into the split.
                let arm_steps = arm_steps.filter(|_| ensuring.is_none());
                let product = if let Some(arm_steps) = arm_steps.as_ref() {
                    let product = proof_at_if.driver().try_split_source_successor_if(
                        condition,
                        [
                            (arm_steps[0].0, arm_steps[0].1),
                            (arm_steps[1].0, arm_steps[1].1),
                        ],
                    )?;
                    if product.is_some() {
                        record_source_successor_smart_expansions(
                            arm_steps,
                            expansion_capture.as_deref_mut(),
                            proof_site,
                            owning_source_index,
                        );
                    }
                    product
                } else {
                    None
                };
                let consumed_leading_steps = product.is_some();
                let (split, record) = if let Some(split) = product {
                    split
                } else {
                    proof_at_if.split_focused_execution_if(condition.clone())?
                };
                if enclosing_record.is_none()
                    && [then_branch.as_ref(), else_branch.as_ref()]
                        .iter()
                        .any(|arm| direct_finish_site(arm).is_some())
                {
                    let (joined, consumed) = driven!(advance_case_split_arms(
                        split,
                        &record,
                        ensuring.as_deref(),
                        then_branch,
                        else_branch,
                        consumed_leading_steps,
                        Some(continuation),
                        false,
                        None,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        depth,
                    ));
                    proof = joined.restore_execution_tactic_attribution(&owner)?;
                    if consumed {
                        return join_terminal_execution_cases(proof, &mut terminal_cases);
                    }
                    region = continuation;
                    branch_continuation = None;
                    continue;
                }
                if !consumed_leading_steps {
                    let refuted = driven!(try_advance_refuted_case_split(
                        &split,
                        &record,
                        [then_branch, else_branch],
                        ensuring.as_deref(),
                        enclosing_record,
                        expansion_capture.as_deref_mut(),
                        proof_site,
                        owning_source_index,
                        depth,
                    ));
                    if let Some(joined) = refuted {
                        proof = joined.restore_execution_tactic_attribution(&owner)?;
                        region = continuation;
                        branch_continuation = None;
                        continue;
                    }
                }
                let mut advanced = split;
                let mut first_arm = None;
                for (take_then, branch) in
                    [(true, then_branch.as_ref()), (false, else_branch.as_ref())]
                {
                    let focused = advanced.focus_execution_if_arm(&record, take_then)?;
                    let next = if consumed_leading_steps {
                        advance_focused_execution_region_after_leading_tactic(
                            focused,
                            enclosing_record,
                            branch,
                            expansion_capture.as_deref_mut(),
                            proof_site,
                            owning_source_index,
                            depth + 1,
                        )?
                    } else {
                        advance_focused_execution_region(
                            focused,
                            enclosing_record,
                            branch,
                            expansion_capture.as_deref_mut(),
                            proof_site,
                            owning_source_index,
                            depth + 1,
                        )?
                    };
                    let next = match next {
                        Ok(next) => next,
                        Err(decline) => return Ok(Err(decline)),
                    };
                    if take_then
                        && next.is_at_function_exit()
                        && ensuring.is_none()
                        && (matches!(continuation.as_ref(), InternalProofNode::Done)
                            || consumed_leading_steps)
                    {
                        // A completed first case needs only its checked join
                        // record. Run the remaining case in this cursor, then
                        // join all terminal cases in reverse order at Done.
                        proof = next.focus_execution_if_arm(&record, false)?;
                        region = else_branch;
                        if consumed_leading_steps {
                            let InternalProofNode::Linear {
                                tactics,
                                continuation,
                            } = region
                            else {
                                return decline_unplaced("if", *index);
                            };
                            let advanced = driven!(advance_focused_execution_arm(
                                proof,
                                &tactics[1..],
                                expansion_capture.as_deref_mut(),
                                proof_site,
                                owning_source_index,
                            ));
                            proof = advanced;
                            region = continuation;
                        }
                        if !matches!(continuation.as_ref(), InternalProofNode::Done) {
                            // The source-successor split already advanced the
                            // C frontier through this arm's entry steps. A
                            // structured rest of the arm, such as a `with`
                            // scope, runs to its own end before the split's
                            // continuation, as a one-step arm's rest does.
                            if !matches!(region, InternalProofNode::Done) {
                                proof = driven!(
                                    advance_focused_execution_region_with_branch_continuation(
                                        proof,
                                        enclosing_record,
                                        region,
                                        expansion_capture.as_deref_mut(),
                                        proof_site,
                                        owning_source_index,
                                        depth + 1,
                                        None,
                                    )
                                );
                            }
                            if proof.is_at_function_exit() && !ends_after_split(continuation) {
                                return Err(owner.no_split_continuation("if"));
                            }
                            region = continuation;
                        }
                        terminal_cases.push((record, owner));
                        branch_continuation = None;
                        continue 'regions;
                    }
                    if take_then {
                        first_arm = Some(next.clone());
                    }
                    advanced = next;
                }
                let first_arm = first_arm.expect("a nested split checks its first arm");
                if first_arm.is_at_function_exit()
                    && advanced.is_at_function_exit()
                    && !ends_after_split(continuation)
                {
                    return Err(owner.no_split_continuation("if"));
                }
                proof = driven!(join_execution_case_arms(
                    &owner,
                    first_arm,
                    advanced,
                    &record,
                    ensuring.as_deref(),
                ))
                .restore_execution_tactic_attribution(&owner)?;
                region = continuation;
                branch_continuation = None;
            }
        }
    }
}

// Leaves and internal splits synthesized for a switch are not source sites.
const SWITCH_DISPATCH_SITE: usize = usize::MAX - 1;

#[derive(Clone, Copy, Eq, PartialEq)]
enum ContinuingArms {
    Both,
    Only(bool),
    Neither,
}

impl ContinuingArms {
    fn after_exits(first: bool, second: bool) -> Self {
        match (first, second) {
            (false, false) => Self::Both,
            (true, true) => Self::Neither,
            _ => Self::Only(!first),
        }
    }

    fn for_split<'a>(proof: &Proof<'a>, record: &ExecutionSplit<'a>) -> Self {
        Self::after_exits(
            proof.arm_at_function_exit(record, true),
            proof.arm_at_function_exit(record, false),
        )
    }
}

struct CheckedCaseGroup<'a> {
    indices: Vec<usize>,
    proof: Proof<'a>,
}

fn reduce_checked_cases<'a>(
    owner: &Proof<'a>,
    mut arms: Vec<CheckedCaseGroup<'a>>,
    condition: &impl Fn(&[usize]) -> SyntaxProposition,
    ensuring: Option<&[ProofAssertion]>,
) -> Result<CheckedCaseGroup<'a>, ClickError> {
    if arms.len() == 1 {
        return Ok(arms.pop().expect("one checked case"));
    }
    let right = arms.split_off(arms.len() / 2);
    let mut left = reduce_checked_cases(owner, arms, condition, ensuring)?;
    let right = reduce_checked_cases(owner, right, condition, ensuring)?;
    left.proof = owner.merge_checked_cases(
        [left.proof, right.proof],
        condition(&left.indices),
        ensuring,
    )?;
    left.indices.extend(right.indices);
    Ok(left)
}

#[allow(clippy::too_many_arguments)]
fn join_checked_cases<'a>(
    owner: &Proof<'a>,
    arms: Vec<CheckedCaseGroup<'a>>,
    tactic: &'static str,
    condition: impl Fn(&[usize]) -> SyntaxProposition,
    ensuring: Option<&[ProofAssertion]>,
    continuation: Option<&InternalProofNode>,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, Option<ProofCertificate>)> {
    let (finished, live): (Vec<_>, Vec<_>) = arms
        .into_iter()
        .partition(|arm| arm.proof.is_at_function_exit());
    if live.is_empty() {
        if continuation.is_some_and(|tail| !ends_after_split(tail)) {
            return Err(owner.no_split_continuation(tactic));
        }
        let joined = reduce_checked_cases(owner, finished, &condition, None)?;
        return Ok(Ok((joined.proof, None)));
    }
    if live
        .iter()
        .skip(1)
        .any(|arm| !same_live_execution_point(&live[0].proof, &arm.proof))
    {
        return Err(owner.step_error(format!("the arms of this proof `{tactic}` end at different program points, so they cannot rejoin")));
    }
    let mut continuing = reduce_checked_cases(owner, live, &condition, ensuring)?;
    if continuing.indices.len() == 1
        && let Some(assertions) = ensuring
    {
        continuing.proof = continuing.proof.check_sole_arm_interface(assertions)?;
    }
    if finished.is_empty() {
        return Ok(Ok((continuing.proof, None)));
    }
    let Some(tail) = continuation else {
        return decline();
    };
    let marker = continuing.proof.checkpoint();
    let advanced = driven!(advance_focused_execution_region(
        continuing.proof,
        None,
        tail,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth + 1,
    ));
    let advanced = driven!(finish_terminal_if_arm(advanced));
    let suffix = advanced.certificate_since(&marker)?;
    let finished = reduce_checked_cases(owner, finished, &condition, None)?;
    let joined = owner.merge_checked_cases(
        [finished.proof, advanced],
        condition(&finished.indices),
        None,
    )?;
    Ok(Ok((joined, Some(suffix))))
}

/// Resolve the labels at the checked C frontier. The generated proof split
/// supplies the dispatch conditions and each leaf runs the ordinary checked
/// switch dispatch once, before any tactic written in that arm.
fn switch_branch_region(
    proof: &Proof<'_>,
    branch: &ProofSwitchBranch,
    index: usize,
    source_index: usize,
) -> Result<(Vec<SyntaxProposition>, Vec<InternalProofNode>), ClickError> {
    let wrong_point = || {
        proof.step_error(
            "integer and `default` branch arms require a C `switch` at the execution frontier",
        )
    };
    let ProofContext::Execution(context) = proof.context.as_ref() else {
        return Err(wrong_point());
    };
    let execution = proof.execution().ok_or_else(wrong_point)?;
    if !proof.execution_frontier_is_switch()? {
        return Err(wrong_point());
    }
    let (_, state, statement, _) = next_top_level_statement_from_frontier_position(
        execution.view(),
        &execution.core.state,
        context.function,
        context.arguments,
        context.claim_label.printed(),
        index,
        "branch",
    )?;
    let ProgramStatement::Switch { expression, cases } = statement else {
        return Err(wrong_point());
    };
    let mut source_labels = cases
        .iter()
        .filter_map(|case| case.value)
        .collect::<BTreeSet<_>>();
    let point = ProgramPointRef {
        region: CodeRegionRef::Region(execution.core.frontier.next_statement_index),
        kind: ProgramPointKind::Entry,
    };
    let selector = if crate::kernel::program_expression_has_bool_type(&state, &expression) {
        crate::kernel::program_expression::cast(expression, ProgramType::Int32)
    } else {
        expression
    };
    let mut next_source = source_index + 1;
    let mut conditions = Vec::new();
    let mut bodies = Vec::with_capacity(branch.arms.len());
    let mut default = None;
    for arm in &branch.arms {
        let body = build_internal_proof_at(&arm.tactics, index + 1, next_source)?;
        next_source += source_tactic_count(&arm.tactics);
        let body = InternalProofNode::Linear {
            tactics: vec![IndexedTactic {
                index,
                source_index: SWITCH_DISPATCH_SITE,
                tactic: ProofTactic::Step,
            }],
            continuation: Box::new(body),
        };
        let Some(label) = arm.label else {
            default = Some(body);
            continue;
        };
        if !source_labels.remove(&(label as u32)) {
            return Err(proof.step_error(format!("switch has no case labeled `{label}`")));
        }
        let condition = ProgramExpression::Equal(
            Box::new(selector.clone()),
            Box::new(crate::kernel::program_expression::int32_literal(
                label as u32,
            )),
        );
        let condition = surface_program_condition(
            &condition,
            &state,
            Some(&execution.presentation.recorded_states),
        )?;
        conditions.push(surface_at_program_point(&condition, &point)?);
        bodies.push(body);
    }
    if let Some(label) = source_labels.first() {
        return Err(proof.step_error(format!(
            "switch `branch` is missing case `{}`",
            *label as i32
        )));
    }
    let default =
        default.ok_or_else(|| proof.step_error("switch `branch` needs a `default` arm"))?;
    bodies.push(default);
    Ok((conditions, bodies))
}

fn switch_branch_width(branch: &ProofSwitchBranch) -> usize {
    1 + branch
        .arms
        .iter()
        .map(|arm| source_tactic_count(&arm.tactics))
        .sum::<usize>()
}

#[allow(clippy::too_many_arguments)]
fn advance_switch_branch<'a>(
    proof: Proof<'a>,
    branch: &ProofSwitchBranch,
    index: usize,
    source_index: usize,
    continuation: &InternalProofNode,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool)> {
    let proof = proof
        .at_source_tactic(source_index)
        .with_execution_tactic_index(index)?;
    let proof = proof.prepare_entry_interface()?;
    let (mut conditions, bodies) = switch_branch_region(&proof, branch, index, source_index)?;
    let facts = conditions
        .iter()
        .map(|condition| proof.lower_surface_proposition(condition, "switch dispatch"))
        .collect::<Result<Vec<_>, _>>()?;
    let partition =
        crate::kernel::proof::CheckedProofCasePartition::with_default(proof.facts(), facts);
    if let Some(default) = conditions
        .iter()
        .cloned()
        .map(|fact| SyntaxProposition::Not(Box::new(fact)))
        .reduce(|left, right| SyntaxProposition::And(Box::new(left), Box::new(right)))
    {
        conditions.push(default);
    }
    let labels = branch
        .arms
        .iter()
        .filter_map(|arm| arm.label.map(Some))
        .chain([None])
        .collect();
    advance_dispatch_arms(
        proof,
        Some(labels),
        partition,
        conditions,
        bodies.iter().collect(),
        branch.ensuring.as_deref(),
        Some(continuation),
        enclosing_record,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
    )
}

#[allow(clippy::too_many_arguments)]
fn advance_execution_cases<'a>(
    proof: Proof<'a>,
    disjunction: &SyntaxProposition,
    ensuring: Option<&[ProofAssertion]>,
    mut earlier: &InternalProofNode,
    last: &InternalProofNode,
    continuation: Option<&InternalProofNode>,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool)> {
    let mut bodies = vec![last];
    while let InternalProofNode::Cases {
        source_index,
        then_branch,
        else_branch,
        ..
    } = earlier
        && *source_index >= SYNTHETIC_CASES_SOURCE_INDEX_BASE
    {
        bodies.push(else_branch);
        earlier = then_branch;
    }
    if bodies.len() == 1 {
        let (split, record) = proof.split_focused_execution_disjunction(disjunction.clone())?;
        return advance_case_split_arms(
            split,
            &record,
            ensuring,
            earlier,
            last,
            false,
            continuation,
            false,
            enclosing_record,
            expansion_capture,
            proof_site,
            owning_source_index,
            depth,
        );
    }
    bodies.push(earlier);
    bodies.reverse();
    let lowered = proof.lower_surface_proposition(disjunction, "`cases` disjunction")?;
    let partition = crate::kernel::proof::CheckedProofCasePartition::from_disjunction(
        proof.facts(),
        lowered,
        bodies.len(),
    )
    .ok_or_else(|| proof.step_error("expected a checked disjunction covering every case"))?;
    let mut conditions = Vec::with_capacity(bodies.len());
    let mut remaining = disjunction;
    while conditions.len() + 1 < bodies.len() {
        let SyntaxProposition::Or(left, right) = remaining else {
            return Err(proof.step_error("missing case assumption"));
        };
        conditions.push((**right).clone());
        remaining = left;
    }
    conditions.push(remaining.clone());
    conditions.reverse();
    advance_dispatch_arms(
        proof,
        None,
        Some(partition),
        conditions,
        bodies,
        ensuring,
        continuation,
        enclosing_record,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
    )
}

#[allow(clippy::too_many_arguments)]
fn advance_dispatch_arms<'a>(
    proof: Proof<'a>,
    switch: Option<Vec<Option<i64>>>,
    partition: Option<Arc<crate::kernel::proof::CheckedProofCasePartition>>,
    conditions: Vec<SyntaxProposition>,
    bodies: Vec<&InternalProofNode>,
    ensuring: Option<&[ProofAssertion]>,
    continuation: Option<&InternalProofNode>,
    enclosing_record: Option<&ExecutionSplit<'a>>,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool)> {
    let tactic = if switch.is_some() { "branch" } else { "cases" };
    let marker = proof.checkpoint();
    let mut certificates = Vec::new();
    let mut finished = Vec::new();
    let mut checked = Vec::with_capacity(bodies.len());
    let mut capture = expansion_capture;
    for (slot, body) in bodies.iter().enumerate() {
        let entered = if let Some(partition) = &partition {
            if partition.case_is_excluded(slot) {
                note_dropped_execution_region(capture.as_deref_mut(), proof_site, body);
                certificates.push(ProofCertificate::from_steps(Vec::new())?);
                continue;
            }
            proof.enter_dispatch_case(partition.clone(), slot, &conditions[slot])?
        } else {
            proof.clone()
        };
        let advanced = if let Some(site) = direct_finish_site(body) {
            driven!(advance_finishing_function_arm(
                entered,
                FinishRoute::Dispatch,
                body,
                site,
                0,
                capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1
            ))
        } else {
            driven!(advance_focused_execution_region(
                entered,
                enclosing_record,
                body,
                capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1
            ))
        };
        let mut certificate = advanced.execution_match_arm_certificate(&marker)?;
        if switch.is_some() && matches!(certificate.steps().first(), Some(ProofStep::Step)) {
            certificate.steps_mut().remove(0);
        }
        if advanced.is_at_function_exit() {
            finished.push(slot);
        }
        certificates.push(certificate);
        checked.push(CheckedCaseGroup {
            indices: vec![slot],
            proof: advanced.restore_branch_local_scope_from(&proof),
        });
    }
    let (mut joined, suffix) = driven!(join_checked_cases(
        &proof,
        checked,
        tactic,
        |indices| {
            indices
                .iter()
                .map(|&index| conditions[index].clone())
                .reduce(|left, right| SyntaxProposition::Or(Box::new(left), Box::new(right)))
                .expect("nonempty case group")
        },
        ensuring,
        continuation,
        capture,
        proof_site,
        owning_source_index,
        depth
    ));
    joined = joined.record_checked_dispatch(
        &marker,
        ProofStep::Dispatch {
            labels: match switch {
                Some(labels) => DispatchLabels::Switch(labels),
                None => DispatchLabels::Cases(conditions),
            },
            ensuring: ensuring.map(<[_]>::to_vec),
            arms: certificates,
            finished,
            continuation: suffix.map(Box::new),
        },
    )?;
    if joined.is_at_function_exit() {
        Ok(Ok((joined.finish_execution_split(tactic)?, true)))
    } else {
        Ok(Ok((joined, false)))
    }
}

/// Applies one supported two-arm execution branch entirely through the typed
/// Proof split/join API. Callers may choose different source-driving
/// boundaries, but branch entry, arm advancement, interface checking, and the
/// semantic join have one implementation.
/// The fourth result reports that the branch's continuation was consumed:
/// one arm returned and the other ran the continuation to function exit
/// inside the arm, so the caller must not run the continuation again.
fn try_advance_checked_execution_branch<'a>(
    proof: Proof<'a>,
    tactic_index: usize,
    ensuring: &Option<Vec<ProofAssertion>>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
    continuation: &InternalProofNode,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<(Proof<'a>, bool, Option<ProofCertificate>, bool)> {
    if depth >= MAX_CHECKED_EXECUTION_REGION_DEPTH {
        return decline_region_depth();
    }
    let at_branch = proof.with_execution_tactic_index(tactic_index)?;
    let checkpoint = at_branch.checkpoint();
    let (split, record) = at_branch.split_focused_execution_branch()?;
    let has_sole_feasible_arm = record.sole_feasible_arm().is_some();
    let arms = driven!(advance_checked_branch_arms(
        split,
        &record,
        None,
        ensuring,
        then_branch,
        else_branch,
        continuation,
        expansion_capture,
        proof_site,
        owning_source_index,
        depth,
    ));
    // The arms share one proof and may leave it attributed to a nested
    // structure's tactic. Restore the branch's own attribution after the
    // join, as the neighbouring `if` and call-outcome joins do, so the
    // certificate checkpoint and the caller see the branch's exact context.
    let joined =
        arms.advanced
            .join_focused_execution_split(&record, arms.empty, arms.join_interface)?;
    joined.note_trace_join_continuation_arm(arms.continuation_arm);
    let joined = joined.restore_execution_tactic_attribution(&at_branch)?;
    let certificate = proof_site
        .is_some()
        .then(|| joined.certificate_since(&checkpoint))
        .transpose()?;
    Ok(Ok((
        joined,
        has_sole_feasible_arm,
        certificate,
        arms.consumed_continuation,
    )))
}

/// The result of advancing a branch's two arms, ready for the caller to join
/// on its own target (`Proof` or `ProofScope`).
struct AdvancedBranchArms<'a> {
    advanced: Proof<'a>,
    consumed_continuation: bool,
    continuation_arm: Option<usize>,
    empty: bool,
    join_interface: Option<Vec<ProofAssertion>>,
}

/// The single branch arm-advancing law, shared by the `Proof` branch driver
/// and the open-scope branch handler: it advances both feasible arms, runs
/// the shared continuation inside a continuing arm when the arms end
/// differently (checking any `ensuring` interface there), and reports whether
/// the continuation was consumed. The caller splits and joins on its own
/// target; only the arm interiors, which are always `Proof`s, live here.
#[allow(clippy::too_many_arguments)]
fn advance_checked_branch_arms<'a>(
    split: Proof<'a>,
    record: &ExecutionSplit<'a>,
    expanded_condition: Option<&SyntaxProposition>,
    ensuring: &Option<Vec<ProofAssertion>>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
    continuation: &InternalProofNode,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
    depth: usize,
) -> Driven<AdvancedBranchArms<'a>> {
    let has_sole_feasible_arm = record.sole_feasible_arm().is_some();
    let owner = split.clone();
    let mut advanced = split;
    let mut all_arms_refuted = true;
    for (take_then, region) in [(true, then_branch), (false, else_branch)] {
        if record.arm_id(take_then).is_none() {
            // The kernel proved this C path infeasible, so the arm's tactics
            // never run. A selected smart tactic written there contributes no
            // checked operation to any retained certificate; tell expansion
            // so it answers with the empty rewrite instead of reporting the
            // occurrence as missing.
            note_dropped_execution_region(expansion_capture.as_deref_mut(), proof_site, region);
            continue;
        }
        let next = if let Some(condition) = expanded_condition {
            let (focused, remaining, arm_continuation) = checked_expanded_execution_arm_prefix(
                &advanced, record, take_then, condition, region,
            )?;
            let after_linear = driven!(advance_focused_execution_arm(
                focused,
                remaining,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
            ));
            advance_focused_execution_region_with_branch_continuation(
                after_linear,
                Some(record),
                arm_continuation,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
                Some(continuation),
            )?
        } else if let Some(finish) = direct_finish_site(region) {
            advance_finishing_function_arm(
                advanced.focus_split_arm(record, take_then)?,
                FinishRoute::Branch(record),
                region,
                finish,
                0,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
            )?
        } else {
            advance_focused_execution_region_with_branch_continuation(
                advanced.focus_split_arm(record, take_then)?,
                Some(record),
                region,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                depth + 1,
                Some(continuation),
            )?
        };
        let next = match next {
            Ok(next) => next,
            Err(decline) => return Ok(Err(decline)),
        };
        all_arms_refuted &= next.ends_with_frontier_close();
        advanced = next;
    }
    if record.is_direct_loop_body_branch()
        && [true, false].into_iter().any(|arm| {
            advanced.arm_loop_control(record, arm) != LoopControlExit::BodyEnd
                || advanced.arm_at_function_exit(record, arm)
        })
    {
        return Ok(Err(Decline::LoopArmTransfer));
    }
    // A `branch` joins its arms at the `if`'s continuation. An arm that left
    // the loop through `break`, or jumped to the back edge through
    // `continue`, is not there to be joined: its path ends at the loop rule,
    // not at the statement after the `if`. Joining the arms anyway would
    // export one successor for two paths that go to different places, so the
    // rule refuses and names the spelling that keeps them apart.
    for (name, take_then) in [("then", true), ("else", false)] {
        let control = advanced.arm_loop_control(record, take_then);
        if control != LoopControlExit::BodyEnd {
            let keyword = if control == LoopControlExit::TestFalse {
                "path leaves the loop at its test"
            } else if control.is_exit() {
                "`break` leaves the loop"
            } else {
                "`continue` reaches the loop's back edge"
            };
            return Err(ClickError::new(format!(
                "the {name} `branch` arm's {keyword}, so the arms have no common successor to join; write this case as a proof `if` on the C condition, whose arms each reach the loop rule on their own"
            )).with_proof_refusal(ProofRefusal::Tactic).with_failed_tactic("branch"));
        }
    }
    let mut consumed_continuation = false;
    let mut continuation_arm = None;
    let live = ContinuingArms::for_split(&advanced, record);
    let all_arms_finish = match record.sole_feasible_arm() {
        Some(first) => advanced.arm_at_function_exit(record, first),
        None => live == ContinuingArms::Neither,
    };
    if all_arms_finish && !all_arms_refuted && !ends_after_split(continuation) {
        return Err(owner.step_error(
            "no `branch` arm reaches the continuation. Prove the postconditions inside the returning arms",
        ));
    }
    if !has_sole_feasible_arm && let ContinuingArms::Only(take_then) = live {
        let mut continuing = advanced
            .focus_split_arm(record, take_then)?
            .restore_branch_local_scope_from(&owner);
        if let Some(assertions) = ensuring {
            continuing = continuing.check_sole_arm_interface(assertions)?;
        }
        continuing = continuing.continue_arm_into_parent_frontier(record)?;
        let next = driven!(advance_focused_execution_region(
            continuing,
            Some(record),
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
            depth + 1,
        ));
        if !next.is_at_function_exit() {
            return decline_short_of_exit();
        }
        advanced = next;
        consumed_continuation = true;
        continuation_arm = Some(usize::from(!take_then));
    }
    let empty = checked_execution_region_is_empty(then_branch)
        && checked_execution_region_is_empty(else_branch);
    let join_interface = if consumed_continuation || all_arms_finish || all_arms_refuted {
        None
    } else {
        ensuring.clone()
    };
    if join_interface.is_some() && !record.supports_interface_branch() {
        return decline();
    }
    Ok(Ok(AdvancedBranchArms {
        advanced,
        consumed_continuation: consumed_continuation || all_arms_finish || all_arms_refuted,
        continuation_arm,
        empty,
        join_interface,
    }))
}

/// Why an arm does not spell simple expanded execution steps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArmStepsMiss {
    /// The arm holds a tactic or region the expanded form does not spell.
    Shape,
    /// The arm nests proof `if`s past the checked region depth. Its shape
    /// below the bound is not read, so no other route may claim it: the
    /// bound refuses the proof rather than choosing what it means.
    Depth,
}

/// The simple execution steps an expanded arm spells: its simple tactics,
/// and a nested proof `if` whose arms each spell simple steps that advance
/// execution (a case split inside the arm, or a nested C branch). Anything
/// else, including an `if` after the path has exited, is left to the
/// structural driver.
fn arm_execution_steps(
    node: &InternalProofNode,
    depth: usize,
) -> Result<Vec<ProofStep>, ArmStepsMiss> {
    if depth >= MAX_CHECKED_EXECUTION_REGION_DEPTH {
        return Err(ArmStepsMiss::Depth);
    }
    let mut steps = Vec::new();
    let mut node = node;
    loop {
        match node {
            InternalProofNode::Done => return Ok(steps),
            InternalProofNode::Linear {
                tactics,
                continuation,
            } => {
                for indexed in tactics {
                    steps.push(
                        SourceContext::ExecutionFrontier
                            .leaf_step(&indexed.tactic)
                            .ok_or(ArmStepsMiss::Shape)?,
                    );
                }
                node = continuation;
            }
            InternalProofNode::If {
                condition,
                then_branch,
                else_branch,
                continuation,
                ..
            } => {
                let (then_steps, else_steps) = both_arm_execution_steps(
                    arm_execution_steps(then_branch, depth + 1),
                    arm_execution_steps(else_branch, depth + 1),
                )?;
                if !steps_advance_execution(&then_steps) || !steps_advance_execution(&else_steps) {
                    return Err(ArmStepsMiss::Shape);
                }
                let certificate = |steps| {
                    ProofCertificate::from_steps(steps)
                        .map(Box::new)
                        .map_err(|_| ArmStepsMiss::Shape)
                };
                steps.push(ProofStep::If {
                    condition: condition.clone(),
                    ensuring: None,
                    then_proof: certificate(then_steps)?,
                    else_proof: certificate(else_steps)?,
                });
                node = continuation;
            }
            _ => return Err(ArmStepsMiss::Shape),
        }
    }
}

/// A shape miss in either arm decides that the expanded form does not
/// apply; only when neither arm misses on shape does a depth miss refuse.
fn both_arm_execution_steps(
    then_steps: Result<Vec<ProofStep>, ArmStepsMiss>,
    else_steps: Result<Vec<ProofStep>, ArmStepsMiss>,
) -> Result<(Vec<ProofStep>, Vec<ProofStep>), ArmStepsMiss> {
    match (then_steps, else_steps) {
        (Ok(then_steps), Ok(else_steps)) => Ok((then_steps, else_steps)),
        (Err(ArmStepsMiss::Shape), _) | (_, Err(ArmStepsMiss::Shape)) => Err(ArmStepsMiss::Shape),
        _ => Err(ArmStepsMiss::Depth),
    }
}

fn steps_advance_execution(steps: &[ProofStep]) -> bool {
    steps.iter().any(|step| match step {
        ProofStep::Step => true,
        ProofStep::If {
            then_proof,
            else_proof,
            ..
        } => {
            steps_advance_execution(then_proof.steps())
                && steps_advance_execution(else_proof.steps())
        }
        _ => false,
    })
}

/// An expanded C branch can leave out an infeasible arm or prefix each
/// live arm with its checked branch-entry steps. If one arm already ends,
/// its proof of the exit can follow those steps inside the arm.
fn expanded_execution_if_has_branch_prefix(
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
    _allow_two_live_arms: bool,
) -> bool {
    let starts_with_step = |arm| {
        execution_region_leading_tactic(arm)
            .is_some_and(|indexed| matches!(indexed.tactic, ProofTactic::Step))
    };
    let steps_only = |arm| {
        linear_execution_tactics(arm).is_some_and(|steps| {
            steps
                .iter()
                .all(|step| matches!(step.tactic, ProofTactic::Step))
        })
    };
    (steps_only(then_branch) && starts_with_step(else_branch))
        || (steps_only(else_branch) && starts_with_step(then_branch))
}

/// Borrow the written body after the exact entry operations already checked
/// by the C split. The split remains the sole authority for selecting an arm.
fn checked_expanded_execution_arm_prefix<'a, 'r>(
    proof: &Proof<'a>,
    record: &ExecutionSplit<'a>,
    take_then: bool,
    condition: &SyntaxProposition,
    region: &'r InternalProofNode,
) -> Result<(Proof<'a>, &'r [IndexedTactic], &'r InternalProofNode), ClickError> {
    let expected =
        proof.checked_expanded_execution_arm_entry_steps(record, take_then, Some(condition))?;
    let InternalProofNode::Linear {
        tactics,
        continuation,
    } = region
    else {
        return Err(
            proof.step_error("expanded execution arm is missing its checked branch-entry steps")
        );
    };
    if tactics.len() < expected.len()
        || !tactics[..expected.len()]
            .iter()
            .all(|indexed| matches!(indexed.tactic, ProofTactic::Step))
    {
        return Err(
            proof.step_error("expanded execution arm is missing its checked branch-entry steps")
        );
    }
    Ok((
        proof.focus_split_arm(record, take_then)?,
        &tactics[expected.len()..],
        continuation,
    ))
}

/// The expanded C branch a proof `if` spells, if it spells one. Whether it
/// does is read from the written arms alone. Arms that nest past the checked
/// region depth refuse with `Decline::RegionDepth`: falling through would let
/// the bound hand the same proof to a route that reads its arms differently.
fn expanded_execution_if_steps(
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
) -> Result<Option<(Vec<ProofStep>, Vec<ProofStep>)>, Decline> {
    let (then_steps, else_steps) = match both_arm_execution_steps(
        arm_execution_steps(then_branch, 0),
        arm_execution_steps(else_branch, 0),
    ) {
        Ok(steps) => steps,
        Err(ArmStepsMiss::Shape) => return Ok(None),
        Err(ArmStepsMiss::Depth) => return Err(Decline::RegionDepth),
    };
    Ok((expanded_execution_arm_supported(&then_steps)
        && expanded_execution_arm_supported(&else_steps)
        && !(then_steps.is_empty() && else_steps.is_empty()))
    .then_some((then_steps, else_steps)))
}
/// Advances a linear resource scope one checked node at a time. A nested
/// `have` is joined back through the scope API, so its selected theorem steps
/// and its published proposition are retained by the same immutable proof.
fn advance_linear_open_scope<'a>(
    mut scope: ProofScope<'a>,
    tactics: &[IndexedTactic],
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<ProofScope<'a>> {
    for indexed in tactics {
        if let Some(closed) = close_refuted_execution_path(
            scope.body(),
            indexed,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        )? {
            return Ok(Ok(scope.join_nested_result(closed)?));
        }
        // A back-edge closure plans and retains an invariant-body proof, which
        // this linear resource scope has no way to open. Decline rather than
        // record a bare closure request the certificate cannot spell.
        if closes_loop_invariants(&indexed.tactic) {
            return decline();
        }
        // After execution reached function exit inside the scope, an ordered
        // outcome operation (`close()`, `fold`, a `have` naming `result`, ...)
        // is deferred on the scope body and follows the scope's join.
        //
        // A `have` written here is such an operation: only the outcome binds
        // `result`, so lowering it at the scope's frontier would produce no
        // path at all for the very proposition a smart tactic's expansion
        // renders. The flat driver already defers a post-exit `have`; the
        // scope driver defers the same tactic through its own body.
        if scope.is_at_function_exit()
            && let Some(post_tactic) = flat_post_execution_tactic(&indexed.tactic)
        {
            scope = scope.defer_post_execution_source_tactic(
                indexed.index,
                indexed.source_index,
                post_tactic,
                expansion_capture.as_deref_mut(),
            )?;
            continue;
        }
        if let Some(step) = SourceContext::ExecutionFrontier.leaf_step(&indexed.tactic) {
            scope = scope.driver().apply_step(step)?;
            continue;
        }
        if matches!(indexed.tactic, ProofTactic::StepProved { .. }) {
            let body = scope.body().with_execution_tactic_index(indexed.index)?;
            let stepped = driven!(apply_frontier_source_tactic(
                body,
                indexed,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                Some(scope.body().claim_label().as_str()),
            ));
            scope = scope.join_nested_result(stepped)?;
            continue;
        }
        let checkpoint = scope.checkpoint();
        scope = if !scope.is_at_function_exit()
            && let Some(applied) =
                source_application(scope.body(), &indexed.tactic, |body, application| {
                    body.driver().apply_theorem_application(application)
                }) {
            scope.driver().with_checked_body(applied?)
        } else if matches!(indexed.tactic, ProofTactic::SmartExecute) {
            let Some(executed) = scope.driver().try_execute_to_exit()? else {
                return decline();
            };
            executed
        } else if let ProofTactic::ExecuteUntil(point) = &indexed.tactic {
            let Some(executed) = scope.driver().try_execute_until(point)? else {
                return decline();
            };
            executed
        } else if let ProofTactic::Have(have) = &indexed.tactic {
            let nested = scope.driver().open_source_have(have)?;
            let mut failed_check = None;
            let selected = solve_nested_have(nested, have, &mut failed_check)?;
            let Some(selected) = selected else {
                let fact =
                    crate::surface::diagnostics::describe_click_proposition(&have.proposition);
                return Err(failed_check
                    .map(|error| error.with_context(format!("Requires {fact}")))
                    .unwrap_or_else(|| ClickError::new(format!("Requires {fact}"))));
            };
            scope.join_nested(selected)?
        } else {
            return decline();
        };
        // A smart have is a selectable source site just like an application
        // or execution step. Only materialize a certificate for the selected site.
        if indexed.source_index != owning_source_index
            && let Some(site) = proof_site
            && capture_selects_source(expansion_capture.as_deref(), site, indexed.source_index)
        {
            let certificate = scope.certificate_since(&checkpoint)?;
            record_proof_site_tactic_expansion(
                expansion_capture.as_deref_mut(),
                site,
                indexed.source_index,
                &certificate.to_proof_tactics(),
            );
        }
    }
    Ok(Ok(scope))
}

/// Check case coverage before creating any execution arms. Only this
/// driver boundary can close the ordinary disjunction obligation.
fn prove_execution_disjunction<'a>(
    proof: &Proof<'a>,
    disjunction: &SyntaxProposition,
) -> Result<Proof<'a>, ClickError> {
    proof.driver().prove_cases_disjunction(disjunction)
}

enum ScopedFinishSplit<'a> {
    Proposition(ExecutionProofCaseSplit<'a>),
    Branch(ExecutionSplit<'a>),
}

impl<'a> ScopedFinishSplit<'a> {
    fn focus(&self, proof: &Proof<'a>, take_then: bool) -> Result<Proof<'a>, ClickError> {
        match self {
            Self::Proposition(record) => proof.focus_execution_if_arm(record, take_then),
            Self::Branch(record) => proof.focus_split_arm(record, take_then),
        }
    }

    fn execution_branch(&self) -> Option<&ExecutionSplit<'a>> {
        match self {
            Self::Proposition(_) => None,
            Self::Branch(record) => Some(record),
        }
    }
}

enum ScopedSplitAdvance<'a> {
    Scope(ProofScope<'a>),
    Terminal(Proof<'a>),
}

/// A direct split in a function's resource scope can finish one arm
/// while its sibling restores the instance and takes the outer continuation.
#[allow(clippy::too_many_arguments)]
fn advance_named_open_split<'a>(
    scope: &ProofScope<'a>,
    body: &InternalProofNode,
    outside: &InternalProofNode,
    expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<Option<ScopedSplitAdvance<'a>>> {
    if !scope.has_named_restoration() {
        return Ok(Ok(None));
    }
    let (prefix, split_node) = match body {
        InternalProofNode::Linear {
            tactics,
            continuation,
        } => (tactics.as_slice(), continuation.as_ref()),
        _ => (&[][..], body),
    };
    if let InternalProofNode::CallOutcomes { continuation, .. } = split_node {
        let mut capture = expansion_capture;
        let scope = driven!(advance_linear_open_scope(
            scope.clone(),
            prefix,
            capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        ));
        let (scope, terminal) = driven!(advance_open_call_outcomes(
            scope,
            split_node,
            Some(outside),
            capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        ));
        if let Some(terminal) = terminal {
            return Ok(Ok(Some(ScopedSplitAdvance::Terminal(terminal))));
        }
        let scope = driven!(advance_checked_open_scope(
            scope,
            continuation,
            capture,
            proof_site,
            owning_source_index,
        ));
        return Ok(Ok(Some(ScopedSplitAdvance::Scope(scope))));
    }
    let (index, condition, ensuring, then_branch, else_branch, continuation) = match split_node {
        InternalProofNode::If {
            index,
            condition,
            ensuring,
            then_branch,
            else_branch,
            continuation,
            ..
        }
        | InternalProofNode::Cases {
            index,
            disjunction: condition,
            ensuring,
            then_branch,
            else_branch,
            continuation,
            ..
        } => (
            index,
            Some(condition),
            ensuring,
            then_branch,
            else_branch,
            continuation,
        ),
        InternalProofNode::Branch {
            index,
            ensuring,
            then_branch,
            else_branch,
            continuation,
            ..
        } => (
            index,
            None,
            ensuring,
            then_branch,
            else_branch,
            continuation,
        ),
        _ => return Ok(Ok(None)),
    };
    let arms = [then_branch.as_ref(), else_branch.as_ref()];
    let (finishing_then, site) = match arms.map(direct_finish_site) {
        [Some(site), None] => (true, site),
        [None, Some(site)] => (false, site),
        _ => return Ok(Ok(None)),
    };
    let mut capture = expansion_capture.as_deref().cloned();
    let scope = driven!(advance_linear_open_scope(
        scope.clone(),
        prefix,
        capture.as_mut(),
        proof_site,
        owning_source_index,
    ));
    if scope.is_at_function_exit() {
        return Ok(Ok(None));
    }
    let scope = scope.with_execution_tactic_index(*index)?;
    let disjunction = matches!(split_node, InternalProofNode::Cases { .. });
    let scope = if ensuring.is_some() || disjunction {
        scope.prepare_entry_interface()?
    } else {
        scope
    };
    let (entry, split, record) = match condition {
        Some(condition) if disjunction => {
            let entry = prove_execution_disjunction(scope.body(), condition)?;
            let (split, record) = entry.split_focused_execution_disjunction(condition.clone())?;
            (entry, split, ScopedFinishSplit::Proposition(record))
        }
        Some(condition) => {
            let (split, record) = scope.split_execution_if(condition.clone())?;
            (
                scope.body().clone(),
                split,
                ScopedFinishSplit::Proposition(record),
            )
        }
        None => {
            let (split, record) = scope.split_execution_branch()?;
            if record.sole_feasible_arm().is_some()
                || ensuring.is_some() && !record.supports_interface_branch()
            {
                return Ok(Ok(None));
            }
            (
                scope.body().clone(),
                split,
                ScopedFinishSplit::Branch(record),
            )
        }
    };
    let branch = record.execution_branch();
    let private = driven!(advance_finishing_function_arm(
        record.focus(&split, finishing_then)?,
        branch.map_or(FinishRoute::Scoped, FinishRoute::Branch),
        arms[usize::from(!finishing_then)],
        site,
        0,
        capture.as_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    let private = scope.restore_open_split_arm(private, false)?;
    let continuing = driven!(advance_focused_execution_region(
        record.focus(&private, !finishing_then)?,
        branch,
        arms[usize::from(finishing_then)],
        capture.as_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    let continuing = if let Some(assertions) = ensuring {
        continuing.check_sole_arm_interface(assertions)?
    } else {
        continuing
    };
    if continuing.is_at_function_exit() {
        return Ok(Ok(None));
    }
    let continuing = if let Some(branch) = branch {
        continuing.continue_arm_into_parent_frontier(branch)?
    } else {
        continuing
    };
    let continuing = driven!(advance_focused_execution_region(
        continuing,
        None,
        continuation,
        capture.as_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    if continuing.is_at_function_exit() {
        return Ok(Ok(None));
    }
    let continuing = scope.restore_open_split_arm(continuing, true)?;
    let continuing = driven!(advance_focused_execution_region(
        continuing,
        None,
        outside,
        capture.as_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    let terminal = driven!(finish_terminal_if_arm(continuing));
    let closed = match record {
        ScopedFinishSplit::Proposition(record) => {
            scope.finish_open_split(&entry, &record, terminal)?
        }
        ScopedFinishSplit::Branch(record) => {
            scope.finish_open_execution_split(&record, terminal)?
        }
    };
    if let (Some(destination), Some(capture)) = (expansion_capture, capture) {
        *destination = capture;
    }
    Ok(Ok(Some(ScopedSplitAdvance::Terminal(closed))))
}

/// Run the continuing arm's tail in the same resource scope, then let
/// the ordinary scope close restore the resource on every returned path.
#[allow(clippy::too_many_arguments)]
fn advance_scoped_finishing_cases<'a>(
    scope: ProofScope<'a>,
    condition: &SyntaxProposition,
    disjunction: bool,
    ensuring: Option<&[ProofAssertion]>,
    then_branch: &InternalProofNode,
    else_branch: &InternalProofNode,
    continuation: &InternalProofNode,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<ProofScope<'a>> {
    let mut consumed = false;
    let scope = driven!(scope.try_execution_case_join(disjunction, |proof| {
        let (split, record) = if disjunction {
            prove_execution_disjunction(&proof, condition)?
                .split_focused_execution_disjunction(condition.clone())?
        } else {
            proof.split_focused_execution_if(condition.clone())?
        };
        let (joined, took_continuation) = driven!(advance_case_split_arms(
            split,
            &record,
            ensuring,
            then_branch,
            else_branch,
            false,
            Some(continuation),
            false,
            None,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
            0,
        ));
        consumed = took_continuation;
        Ok(Ok(joined))
    }));
    if consumed {
        return Ok(Ok(scope));
    }
    advance_checked_open_scope(
        scope,
        continuation,
        expansion_capture,
        proof_site,
        owning_source_index,
    )
}

/// Check a resource scope's call arms once. Mixed outcomes use the same
/// per-path restoration as a finishing C branch in a resource scope.
#[allow(clippy::too_many_arguments)]
fn advance_open_call_outcomes<'a>(
    scope: ProofScope<'a>,
    node: &InternalProofNode,
    outside: Option<&InternalProofNode>,
    mut capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<(ProofScope<'a>, Option<Proof<'a>>)> {
    let InternalProofNode::CallOutcomes {
        index,
        ensuring,
        payload_bindings,
        returned_branch,
        threw_branch,
        continuation,
        ..
    } = node
    else {
        unreachable!("call outcomes driver requires a call split");
    };
    let scope = scope.with_execution_tactic_index(*index)?;
    let owner = scope.body();
    if owner.is_at_function_exit() {
        return Err(
            owner.step_error("`outcomes` requires a maybe-throwing call at the execution frontier")
        );
    }
    let Some((split, record)) = owner.split_focused_call_outcomes(payload_bindings.clone())? else {
        return Err(
            owner.step_error("`outcomes` requires a maybe-throwing call at the execution frontier")
        );
    };
    let [returned, advanced] = driven!(advance_call_outcome_arms(
        owner,
        split,
        &record,
        [returned_branch, threw_branch],
        capture.as_deref_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    if same_live_execution_point(&returned, &advanced) {
        let joined = advanced
            .join_focused_call_outcomes_interface(&record, ensuring.clone().unwrap_or_default())?;
        let scope = driven!(scope.try_execution_outcome_join(|owner| Ok(Ok(
            joined.restore_execution_tactic_attribution(&owner)?
        ))));
        return Ok(Ok((scope, None)));
    }

    let live = ContinuingArms::after_exits(
        returned.is_at_function_exit(),
        advanced.is_at_function_exit(),
    );
    if live == ContinuingArms::Neither {
        if !ends_after_split(continuation) {
            return Err(owner.no_split_continuation("outcomes"));
        }
        let joined = advanced
            .join_focused_call_outcomes_terminal(&record)?
            .finish_execution_split("outcomes")?;
        let scope = driven!(scope.try_execution_outcome_join(|owner| Ok(Ok(
            joined.restore_execution_tactic_attribution(&owner)?
        ))));
        return Ok(Ok((scope, None)));
    }
    let (Some(outside), ContinuingArms::Only(first)) = (outside, live) else {
        return Err(owner.step_error(
            "the arms of `outcomes` inside `with` must reach a shared program point or both finish the function",
        ));
    };
    let leaving = advanced
        .focus_split_arm(&record, !first)?
        .restore_branch_local_scope_from(owner);
    let restored = scope.restore_open_split_arm(leaving, false)?;
    let mut continuing = restored
        .focus_split_arm(&record, first)?
        .restore_branch_local_scope_from(owner);
    if let Some(assertions) = ensuring {
        continuing = continuing.check_named_sole_arm_interface("outcomes ensuring", assertions)?;
    }
    let continuing = driven!(advance_focused_execution_region(
        continuing,
        None,
        continuation,
        capture.as_deref_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    let emit_fold = !continuing.is_at_function_exit();
    let continuing = scope.restore_open_split_arm(continuing, emit_fold)?;
    let continuing = driven!(advance_focused_execution_region(
        continuing,
        None,
        outside,
        capture,
        proof_site,
        owning_source_index,
        0,
    ));
    let terminal = driven!(finish_terminal_if_arm(continuing));
    let closed = scope.finish_open_call_outcomes(&record, terminal)?;
    Ok(Ok((scope, Some(closed))))
}

fn advance_checked_open_scope<'a>(
    scope: ProofScope<'a>,
    body: &InternalProofNode,
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof_site: Option<&ProofSite>,
    owning_source_index: usize,
) -> Driven<ProofScope<'a>> {
    if scope.body().ends_with_frontier_close() || matches!(body, InternalProofNode::Done) {
        return Ok(Ok(scope));
    }
    if let Some(tactics) = linear_execution_tactics(body) {
        return advance_linear_open_scope(
            scope,
            tactics,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::Linear {
        tactics,
        continuation,
    } = body
    {
        let scope = driven!(advance_linear_open_scope(
            scope,
            tactics,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        ));
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    let can_finish_function = !scope.is_at_function_exit()
        && scope.body().execution().is_some_and(|execution| {
            execution.core.frontier.region == crate::kernel::proof::ExecutionRegionKind::Function
        });
    if let InternalProofNode::CallOutcomes { continuation, .. } = body {
        let (scope, _) = driven!(advance_open_call_outcomes(
            scope,
            body,
            None,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        ));
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::SwitchBranch {
        index,
        source_index,
        branch,
        continuation,
    } = body
    {
        let scope = driven!(scope.try_execution_case_join(false, |proof| {
            let owner = proof.clone();
            let (advanced, consumed) = driven!(advance_switch_branch(
                proof,
                branch,
                *index,
                *source_index,
                &DONE_PROOF,
                None,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                0,
            ));
            if consumed && !ends_after_split(continuation) {
                return Err(owner.no_split_continuation("branch"));
            }
            Ok(Ok(advanced.restore_execution_tactic_attribution(&owner)?))
        }));
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::Match {
        index,
        source_index,
        proof_match,
        arms,
        continuation,
        ..
    } = body
    {
        let function_continuation = (can_finish_function
            && arms.iter().any(|arm| direct_finish_site(arm).is_some()))
        .then_some(continuation.as_ref());
        let mut consumed = false;
        let scope = scope.with_execution_tactic_index(*index)?;
        let scope = driven!(scope.try_execution_match(
            proof_match.ensuring.is_some(),
            *source_index,
            |proof| {
                let (proof, took_continuation) = driven!(advance_prepared_execution_match(
                    proof,
                    proof_match,
                    arms,
                    function_continuation,
                    false,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    0,
                ));
                consumed = took_continuation;
                Ok(Ok(proof))
            }
        ));
        if consumed {
            return Ok(Ok(scope));
        }
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::Cases {
        index,
        source_index,
        disjunction,
        ensuring,
        then_branch,
        else_branch,
        continuation,
    } = body
    {
        if can_finish_function
            && [then_branch.as_ref(), else_branch.as_ref()]
                .into_iter()
                .any(|arm| direct_finish_site(arm).is_some())
        {
            return advance_scoped_finishing_cases(
                scope
                    .with_execution_tactic_index(*index)?
                    .prepare_entry_interface()?,
                disjunction,
                true,
                ensuring.as_deref(),
                then_branch,
                else_branch,
                continuation,
                expansion_capture,
                proof_site,
                owning_source_index,
            );
        }
        let scope = if scope.is_at_function_exit() {
            let assertions = ensuring.as_deref().unwrap_or_default();
            let join =
                return_cases_fact_join(disjunction, ensuring.as_deref(), then_branch, else_branch)
                    .ok_or_else(cases_ensuring_after_exit_error)?;
            let scope = scope.defer_post_execution_source_tactic(
                *index,
                *source_index,
                join,
                expansion_capture.as_deref_mut(),
            )?;
            if let Some(check) = return_interface_resource_check(assertions) {
                scope.defer_post_execution_source_tactic(*index, usize::MAX, check, None)?
            } else {
                scope
            }
        } else {
            let alone = InternalProofNode::Cases {
                index: *index,
                source_index: *source_index,
                disjunction: disjunction.clone(),
                ensuring: ensuring.clone(),
                then_branch: then_branch.clone(),
                else_branch: else_branch.clone(),
                continuation: Box::new(InternalProofNode::Done),
            };
            driven!(scope.try_execution_case_join(true, |proof| {
                advance_focused_execution_region(
                    proof,
                    None,
                    &alone,
                    expansion_capture.as_deref_mut(),
                    proof_site,
                    owning_source_index,
                    0,
                )
            }))
        };
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::Open {
        index,
        source_index,
        resource,
        body: nested_body,
        continuation,
    } = body
    {
        if scope.is_at_function_exit() {
            let open =
                post_execution_open(scope.body(), *index, *source_index, resource, nested_body)?;
            let scope = scope.defer_post_execution_source_tactic(
                *index,
                *source_index,
                open,
                expansion_capture.as_deref_mut(),
            )?;
            return advance_checked_open_scope(
                scope,
                continuation,
                expansion_capture,
                proof_site,
                owning_source_index,
            );
        }
        let scope = scope.with_execution_tactic_index(*index)?;
        let nested = scope.begin_open(resource.clone(), *source_index)?;
        let nested = driven!(advance_checked_open_scope(
            nested,
            nested_body,
            expansion_capture.as_deref_mut(),
            proof_site,
            owning_source_index,
        ));
        let scope = scope.driver().complete_nested_scope(nested)?;
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::If {
        condition,
        ensuring: None,
        then_branch,
        else_branch,
        continuation,
        ..
    } = body
        && let Some((then_steps, else_steps)) =
            match expanded_execution_if_steps(then_branch, else_branch) {
                Ok(steps) => steps,
                Err(decline) => return Ok(Err(decline)),
            }
        && scope.frontier_is_execution_branch(condition)?
    {
        let scope =
            scope
                .driver()
                .apply_expanded_execution_if(condition, &then_steps, &else_steps)?;
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    if let InternalProofNode::If {
        index,
        condition,
        ensuring,
        then_branch,
        else_branch,
        continuation,
        ..
    } = body
    {
        let mut scope = scope.with_execution_tactic_index(*index)?;
        if ensuring.is_some() {
            scope = scope.prepare_entry_interface()?;
        }
        if can_finish_function
            && [then_branch.as_ref(), else_branch.as_ref()]
                .into_iter()
                .any(|arm| direct_finish_site(arm).is_some())
        {
            return advance_scoped_finishing_cases(
                scope,
                condition,
                false,
                ensuring.as_deref(),
                then_branch,
                else_branch,
                continuation,
                expansion_capture,
                proof_site,
                owning_source_index,
            );
        }
        let (split, record) = scope.split_execution_if(condition.clone())?;
        let mut advanced = split;
        let mut first_arm = None;
        for (take_then, branch) in [(true, then_branch.as_ref()), (false, else_branch.as_ref())] {
            let focused = advanced.focus_execution_if_arm(&record, take_then)?;
            let next = driven!(advance_focused_execution_region(
                focused,
                None,
                branch,
                expansion_capture.as_deref_mut(),
                proof_site,
                owning_source_index,
                1,
            ));
            if take_then {
                first_arm = Some(next.clone());
            }
            advanced = next;
        }
        let first_arm = first_arm.expect("a scoped split checks its first arm");
        let both_return = first_arm.is_at_function_exit() && advanced.is_at_function_exit();
        if both_return && !ends_after_split(continuation) {
            return Err(scope.body().no_split_continuation("if"));
        }
        if !both_return && !same_live_execution_point(&first_arm, &advanced) {
            return Err(scope.body().step_error(
                "the arms of this proof `if` end at different program points, so they cannot rejoin",
            ));
        }
        let interface = (!both_return).then(|| ensuring.clone().unwrap_or_default());
        let scope = scope.join_execution_if(&advanced, &record, interface)?;
        return advance_checked_open_scope(
            scope,
            continuation,
            expansion_capture,
            proof_site,
            owning_source_index,
        );
    }
    let InternalProofNode::Branch {
        ensuring,
        then_branch,
        else_branch,
        continuation,
        ..
    } = body
    else {
        return decline();
    };
    let (split, record) = scope.split_execution_branch()?;
    let arms = driven!(advance_checked_branch_arms(
        split,
        &record,
        None,
        ensuring,
        then_branch,
        else_branch,
        continuation,
        expansion_capture.as_deref_mut(),
        proof_site,
        owning_source_index,
        0,
    ));
    let scope =
        scope.join_execution_split(&arms.advanced, &record, arms.empty, arms.join_interface)?;
    scope.note_trace_join_continuation_arm(arms.continuation_arm);
    advance_checked_open_scope(
        scope,
        if arms.consumed_continuation {
            &DONE_PROOF
        } else {
            continuation
        },
        expansion_capture,
        proof_site,
        owning_source_index,
    )
}

/// Introduces one arm's case assumption: `Ok(Some(fact))` is the kernel fact
/// the arm adds (`Ok(Some(None))` when the arm adds none yet), and `Ok(None)`
/// says the arm is infeasible because `available` holds the fact's exact
/// negation.
///
/// The condition is lowered against `available`'s own indexed context, and
/// the negation is looked up by its spellings, so a split costs its condition
/// and not the proof facts that precede it.
pub(in crate::surface::proof) fn introduce_proof_case_assumption(
    execution: &mut ExecutionProofState,
    proof_context: &ExecutionProofContext<'_>,
    available: &PureFactStore,
    structured_branch_history: bool,
    condition: &SyntaxProposition,
    lowering_condition: &SyntaxProposition,
    value: bool,
) -> Result<Option<Option<Proposition>>, ClickError> {
    let tactic_index = proof_context.tactic_index;
    let parameters = proof_context.parsed_function.parameters();
    let arguments = proof_context.arguments;
    let claim_label = proof_context.claim_label;

    if execution.core.frontier.is_at_function_exit()
        && structured_branch_history
        && proof_case_is_stable_program_point_condition(condition)
    {
        // A source-qualified condition can still be lowered without choosing
        // one return outcome. Use it immediately when possible so a logical
        // certificate nested under an already selected C path does not
        // manufacture its contradictory sibling at function exit. Conditions
        // involving `result` or the post-state retain the deferred per-outcome
        // handling below.
        if let Ok(proposition) = lower_fixed_state_proposition(
            lowering_condition,
            available,
            ParameterBinding::new(parameters, arguments),
            FixedStateFrame::new(
                proof_context.old_reference_state(&execution.core.frontier, &execution.core.state),
                &execution.core.state,
                None,
                &execution.presentation.recorded_states,
            ),
            proof_context.spec_definitions.without_termination(),
        ) {
            let surface_fact = if value {
                condition.clone()
            } else {
                negate_click_proposition(condition)
            };
            let kernel_fact = if value {
                proposition
            } else {
                match proposition {
                    Proposition::ConditionIs(condition, value) => {
                        Proposition::condition_is(condition, !value)
                    }
                    Proposition::Not(body) => *body,
                    proposition => Proposition::Not(Box::new(proposition)),
                }
            };
            if holds_exact_negation(available, &kernel_fact) {
                return Ok(None);
            }
            execution
                .presentation
                .surface_propositions
                .record_lowering(&surface_fact, &kernel_fact)?;
            execution
                .presentation
                .case_assumptions
                .push(CaseAssumption {
                    loop_guard: None,
                    disjunction_arm: None,
                    tactic_index,
                    condition: condition.clone(),
                    value,
                    fact: Some(kernel_fact.clone()),
                    match_arm: None,
                });
            return Ok(Some(Some(kernel_fact)));
        }
    }
    if execution.core.frontier.is_at_function_exit() {
        execution
            .presentation
            .case_assumptions
            .push(CaseAssumption {
                loop_guard: None,
                disjunction_arm: None,
                tactic_index,
                condition: condition.clone(),
                value,
                fact: None,
                match_arm: None,
            });
        return Ok(Some(None));
    }
    let proposition = lower_fixed_state_proposition(
        lowering_condition,
        available,
        ParameterBinding::new(parameters, arguments),
        FixedStateFrame::new(
            proof_context.old_reference_state(&execution.core.frontier, &execution.core.state),
            &execution.core.state,
            None,
            &execution.presentation.recorded_states,
        ),
        proof_context.spec_definitions.without_termination(),
    )
    .map_err(|message| {
        ClickError::new(format!(
            "`{claim_label}` tactic {tactic_index}: could not lower `if` condition: {message}"
        ))
    })?;
    let surface_fact = if value {
        condition.clone()
    } else {
        negate_click_proposition(condition)
    };
    let kernel_fact = if value {
        proposition
    } else {
        match proposition {
            Proposition::ConditionIs(condition, value) => {
                Proposition::condition_is(condition, !value)
            }
            Proposition::Not(body) => *body,
            proposition => Proposition::Not(Box::new(proposition)),
        }
    };
    if holds_exact_negation(available, &kernel_fact) {
        return Ok(None);
    }
    execution
        .presentation
        .surface_propositions
        .record_lowering(&surface_fact, &kernel_fact)?;
    execution
        .presentation
        .case_assumptions
        .push(CaseAssumption {
            loop_guard: None,
            disjunction_arm: None,
            tactic_index,
            condition: condition.clone(),
            value,
            fact: Some(kernel_fact.clone()),
            match_arm: None,
        });
    Ok(Some(Some(kernel_fact)))
}

/// Whether `available` holds a fact that `propositions_are_exact_negations`
/// pairs with `fact`, read from the exact index by the spellings that relation
/// accepts rather than by comparing every fact.
fn holds_exact_negation(available: &PureFactStore, fact: &Proposition) -> bool {
    let negated = Proposition::Not(Box::new(fact.clone()));
    let mut spellings = vec![negated];
    match fact {
        Proposition::ConditionIs(condition, value) => {
            spellings.push(Proposition::condition_is(condition.clone(), !value));
        }
        Proposition::Not(body) => {
            spellings.push(body.as_ref().clone());
        }
        _ => {}
    }
    spellings.iter().any(|spelling| {
        crate::instrumentation::record_deterministic_work(1);
        available.contains(spelling) && propositions_are_exact_negations(spelling, fact)
    })
}

fn proof_case_is_stable_program_point_condition(proposition: &SyntaxProposition) -> bool {
    let expression_is_stable =
        |expression: &SyntaxTerm| matches!(expression, SyntaxTerm::At { .. } | SyntaxTerm::Old(_));
    fn stable(
        proposition: &SyntaxProposition,
        expression_is_stable: &impl Fn(&SyntaxTerm) -> bool,
    ) -> bool {
        match proposition {
            SyntaxProposition::Value(expression) => expression_is_stable(expression),
            SyntaxProposition::Comparison { left, right, .. } => {
                expression_is_stable(left) && expression_is_stable(right)
            }
            SyntaxProposition::FloatClassification { expression, .. } => {
                expression_is_stable(expression)
            }
            SyntaxProposition::Defined { expression }
            | SyntaxProposition::IsA {
                pointer: expression,
                ..
            } => expression_is_stable(expression),
            SyntaxProposition::At { .. } => true,
            SyntaxProposition::And(left, right)
            | SyntaxProposition::Or(left, right)
            | SyntaxProposition::Implies(left, right) => {
                stable(left, expression_is_stable) && stable(right, expression_is_stable)
            }
            SyntaxProposition::Not(body) => stable(body, expression_is_stable),
            SyntaxProposition::Separate { .. }
            | SyntaxProposition::ResourceViewable { .. }
            | SyntaxProposition::Contains { .. }
            | SyntaxProposition::Loadable { .. }
            | SyntaxProposition::ForAll { .. }
            | SyntaxProposition::Exists { .. }
            | SyntaxProposition::RangeAll { .. }
            | SyntaxProposition::RangeAny { .. }
            | SyntaxProposition::PredicateCall { .. } => false,
        }
    }
    stable(proposition, &expression_is_stable)
}

fn add_proof_branch_context(error: ClickError, branch: &str) -> ClickError {
    error.with_prefix(format!("in {branch}:\n"))
}

pub(in crate::surface::proof) fn add_proof_branch_path(
    mut error: ClickError,
    branch_path: &PersistentSequence<String>,
) -> ClickError {
    for branch in branch_path.iter().rev() {
        error = add_proof_branch_context(error, branch);
    }
    error
}

/// Why a closer cannot run at an execution frontier that has not reached the
/// function exit: what still lies ahead, and the two ways to get there.
fn closer_before_exit_reason(proof: &Proof<'_>, name: &str) -> String {
    format!(
        "`{name}` closes the outcome claims at function exit and does not execute: {}. Step to the exit first with `step_until(function.exit)` or `step()` (the end of the body is one step), or omit the proof, whose implicit tail runs the C and closes the claims.",
        frontier_ahead_of_exit(proof)
    )
}

/// Where a live frontier stands, for a refusal of a tactic that needs the
/// function exit.
fn frontier_ahead_of_exit(proof: &Proof<'_>) -> String {
    proof
        .execution_view()
        .ok()
        .and_then(|view| match &view.frontier.position {
            FrontierPosition::StatementEntry { remaining } => {
                Some(match frontier_head_statement(remaining) {
                    Some(statement) => format!(
                        "the frontier is at statement {}, `{}`",
                        view.frontier.next_statement_index,
                        describe_statement_head(statement)
                    ),
                    None => {
                        "the frontier is at the end of a block, one step before the function exit"
                            .to_string()
                    }
                })
            }
            _ => None,
        })
        .unwrap_or_else(|| "execution has not reached the function exit".to_string())
}

/// The diagnostic for an execution tactic written after execution already
/// reached function exit: the tactic has no statement to run.
const INDUCT_EXECUTION_REFUSAL: &str =
    "`induct` requires a pure theorem. Prove the property as a pure theorem and apply it here.";

pub(in crate::surface::proof) fn post_exit_execution_tactic_error(
    tactic: &ProofTactic,
) -> Option<String> {
    let name = match tactic {
        ProofTactic::Induct { .. } => return Some(INDUCT_EXECUTION_REFUSAL.to_owned()),
        ProofTactic::Step => "step()".to_string(),
        ProofTactic::StepContract(name) => format!("step({name})"),
        ProofTactic::StepBind(name) => format!("let {{ result: {name} }} = step()"),
        ProofTactic::StepCall(transport) => transport.to_string(),
        ProofTactic::SmartExecute => "the implicit tail".to_string(),
        ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT) => return None,
        ProofTactic::ExecuteUntil(point) => format!(
            "step_until({})",
            crate::surface::diagnostics::describe_execution_point(point)
        ),
        _ => return None,
    };
    Some(format!(
        "`{name}` cannot run after execution already reached function exit"
    ))
}

/// The diagnostic for a function-exit tactic written before execution
/// reached function exit.
/// A closer gets the same diagnostic here as in an execution arm.
fn pre_exit_outcome_tactic_error(proof: &Proof<'_>, tactic: &ProofTactic) -> Option<String> {
    let name = match tactic {
        ProofTactic::Induct { .. } => return Some(INDUCT_EXECUTION_REFUSAL.to_owned()),
        ProofTactic::Witness(_) => "witness",
        ProofTactic::Choose(_) => "choose",
        ProofTactic::Close | ProofTactic::Solve => {
            return Some(closer_before_exit_reason(proof, tactic_name(tactic)));
        }
        // Any other tactic that only works on the outcome claims, such as a
        // closer: execution has to reach function exit before it has a goal.
        _ if flat_post_execution_tactic(tactic).is_some() => {
            return Some(format!(
                "`{}` works on the outcome claims at function exit and does not execute: {}. Step to the exit first with `step_until(function.exit)` or `step()` (the end of the body is one step), or end the script there, so that its implicit tail runs the C and closes the claims.",
                tactic_name(tactic),
                frontier_ahead_of_exit(proof)
            ));
        }
        _ => return None,
    };
    Some(format!(
        "`{name}` requires execution to reach function exit first; write `step_until(function.exit);` before it"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// C that allocates `count` cells, returning `-1` after freeing the
    /// earlier ones when an allocation fails, and `18` after freeing them all.
    fn null_checked_allocation_chain(count: usize) -> String {
        let mut source =
            "void *malloc(unsigned long size);\nvoid free(void *ptr);\n\nint f(void) {\n"
                .to_string();
        for index in 0..count {
            source.push_str(&format!(
                "    int *p{index} = malloc(sizeof(int));\n    if (p{index} == 0) {{\n"
            ));
            for earlier in 0..index {
                source.push_str(&format!("        free(p{earlier});\n"));
            }
            source.push_str("        return -1;\n    }\n");
        }
        for index in 0..count {
            source.push_str(&format!("    free(p{index});\n"));
        }
        source.push_str("    return 18;\n}\n");
        source
    }

    /// The explicit proof `click expand` writes for that chain: one proof
    /// `if` per null check, each nested in the previous one's `else` arm, so
    /// the proof nests exactly `count` regions.
    fn nested_null_check_proof(count: usize) -> String {
        fn steps(out: &mut String, indent: usize, count: usize) {
            for _ in 0..count {
                out.push_str(&format!("{:indent$}step();\n", ""));
            }
        }
        let mut proof = String::from(
            "verifying \"chain.c\";\n\nint f() {\n    ensures result == 18 or result == -1;\n} by {\n",
        );
        steps(&mut proof, 4, 2);
        let mut statement = 2;
        for index in 0..count {
            let indent = 4 * (index + 1);
            proof.push_str(&format!(
                "{:indent$}if at(region({statement}).entry, p{index}) == at(region({statement}).entry, 0) {{\n",
                ""
            ));
            steps(&mut proof, indent + 4, index + 2);
            proof.push_str(&format!(
                "{:w$}close();\n{:indent$}}} else {{\n",
                "",
                "",
                w = indent + 4
            ));
            if index + 1 < count {
                steps(&mut proof, indent + 4, 4);
            } else {
                steps(&mut proof, indent + 4, count + 3);
                proof.push_str(&format!("{:w$}close();\n", "", w = indent + 4));
            }
            statement += index + 5;
        }
        for index in (0..count).rev() {
            proof.push_str(&format!("{:w$}}}\n", "", w = 4 * (index + 1)));
        }
        proof.push_str("}\n");
        proof
    }

    /// Completed null-check cases retain join records, not recursive frames.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 1.1s in the parallel gate"]
    fn terminal_proof_if_cases_do_not_charge_recursive_depth() {
        for count in [1, 4, 12] {
            let c_source = null_checked_allocation_chain(count);
            let proof = nested_null_check_proof(count);
            DEEPEST_REGION_DEPTH.with(|deepest| deepest.set(0));
            crate::surface::verify_c_sources(&proof, &[("chain.c", &c_source)])
                .unwrap_or_else(|error| panic!("{count} cases: {}", error.message()));
            let deepest = DEEPEST_REGION_DEPTH.with(std::cell::Cell::get);
            assert!(
                deepest < MAX_CHECKED_EXECUTION_REGION_DEPTH,
                "{count}: {deepest}"
            );
        }
    }

    fn linear(tactics: usize, continuation: InternalProofNode) -> InternalProofNode {
        InternalProofNode::Linear {
            tactics: (0..tactics)
                .map(|index| IndexedTactic {
                    index,
                    source_index: index,
                    tactic: ProofTactic::Step,
                })
                .collect(),
            continuation: Box::new(continuation),
        }
    }

    fn branch(source_index: usize, continuation: InternalProofNode) -> InternalProofNode {
        InternalProofNode::Branch {
            index: source_index,
            source_index,
            ensuring: None,
            then_branch: Box::new(linear(1, InternalProofNode::Done)),
            else_branch: Box::new(linear(1, InternalProofNode::Done)),
            continuation: Box::new(continuation),
        }
    }

    /// The structural predicates walk a continuation at its region's depth:
    /// a run of sibling `branch`es far longer than the nesting bound is one
    /// level, and a source tactic at its end is still found.
    #[test]
    fn sibling_regions_do_not_charge_the_nesting_bound() {
        let count = 4 * MAX_CHECKED_EXECUTION_REGION_DEPTH;
        let mut region = InternalProofNode::Done;
        for source_index in (1000..1000 + count).rev() {
            region = linear(1, branch(source_index, region));
        }
        assert!(check_execution_region_depth(&region, 0).is_ok());
        assert!(checked_execution_region_contains_source(
            &region,
            1000 + count - 1
        ));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/surface/proof/driver/execution.rs");
}
