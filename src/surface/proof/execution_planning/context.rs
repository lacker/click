use super::*;
#[cfg(test)]
use crate::kernel::CompareRelation;
use crate::kernel::{MachineIntegerType, MachineOperandView, MachineUnaryOp, OverflowOperation};
use crate::kernel::{OffsetTree, OffsetView};

pub(in crate::surface::proof) fn explicit_loop_preservation_tactics(
    clause: &StructuralClause,
) -> Option<&[ProofTactic]> {
    let SourceProof::Script(tactics) = clause.preserve_proof()? else {
        return None;
    };
    (!tactics
        .iter()
        .all(|tactic| matches!(tactic, ProofTactic::Reveal(_))))
    .then_some(tactics)
}

pub(in crate::surface::proof) struct ExecutionProofEnvironment<'a> {
    pub(in crate::surface::proof) initial_state: &'a ExecutionState,
    pub(in crate::surface::proof) function_block: &'a FunctionBlock,
    pub(in crate::surface::proof) parsed_function:
        &'a crate::languages::interface::ImportedFunction,
    pub(in crate::surface::proof) function_environment: &'a ExecutionEnvironment,
    pub(in crate::surface::proof) spec_definitions: SpecDefinitions<'a>,
    pub(in crate::surface::proof) resource_environment: &'a ResourceEnvironment,
    pub(in crate::surface::proof) theorem_environment: &'a TheoremEnvironment,
    pub(in crate::surface::proof) function: &'a ProgramFunction,
    pub(in crate::surface::proof) loop_source: &'a ProgramFunction,
    pub(in crate::surface::proof) loop_owner: Option<&'a crate::kernel::WholeContractRoot>,
    pub(in crate::surface::proof) arguments: &'a [ProgramExpression],
    pub(in crate::surface::proof) parent_constants: &'a ExecutionProofConstants,
    pub(in crate::surface::proof) surface_propositions: &'a SurfacePropositionMap,
    pub(in crate::surface::proof) source_layout: &'a SourceExecutionLayout,
    pub(in crate::surface::proof) function_source_registry: Arc<FunctionSourceRegistry>,
    pub(in crate::surface::proof) frontier_loop_certificates:
        &'a std::cell::RefCell<LoopProofCertificates>,
    pub(in crate::surface::proof) frontier_loop_source: &'a FrontierLoopProofSource,
    /// The proof locals in scope where a frontier loop was written: a proof
    /// `match` arm's bindings, `let { ... } = unfold(...)` names, call-result binders.
    /// The planners resolve them into the loop's written clauses before
    /// lowering, as a `have` goal at that point would.
    pub(in crate::surface::proof) proof_locals: BinderMap<SyntaxTerm>,
}

impl<'a> ExecutionProofEnvironment<'a> {
    pub(in crate::surface::proof) fn parameter_binding(&self) -> ParameterBinding<'a> {
        self.parent_constants
            .parameter_binding(self.parsed_function.parameters(), self.arguments)
    }
}

#[derive(Clone, Default)]
pub(in crate::surface::proof) struct LoopProofCertificates {
    pub(in crate::surface::proof) returns: Vec<Arc<LoopReturnProof>>,
    pub(in crate::surface::proof) initialize: Option<ProofCertificate>,
    pub(in crate::surface::proof) preserve: Option<ProofCertificate>,
    pub(in crate::surface::proof) otherwise: Option<ProofCertificate>,
    /// For each loop planned here, the points each path that left it
    /// recorded during its pass.
    pub(in crate::surface::proof) exit_points: BTreeMap<usize, Vec<RecordedRegionPoints>>,
}

#[derive(Clone)]
pub(in crate::surface::proof) struct FrontierLoopProofSource {
    pub(in crate::surface::proof) proof_site: Option<ProofSite>,
    pub(in crate::surface::proof) claim_label: crate::surface::ClaimId,
    /// The `loop` tactic's position among its proof's tactics, as the
    /// claim's refusals number them.
    pub(in crate::surface::proof) loop_tactic_index: usize,
    pub(in crate::surface::proof) loop_source_index: usize,
    pub(in crate::surface::proof) initialize_source_index: Option<usize>,
    pub(in crate::surface::proof) preserve_source_index: Option<usize>,
    pub(in crate::surface::proof) otherwise_source_index: Option<usize>,
}

impl FrontierLoopProofSource {
    pub(in crate::surface::proof) fn new(
        clause: &StructuralClause,
        proof_site: Option<ProofSite>,
        claim_label: &crate::surface::ClaimId,
        loop_tactic_index: usize,
        loop_source_index: usize,
    ) -> Self {
        let mut next_source_index = loop_source_index + 1;
        let initialize_source_index = clause.initialize_proof().and_then(|proof| {
            let width = proof_source_tactic_count(proof);
            let start = (width != 0).then_some(next_source_index);
            next_source_index += width;
            start
        });
        let preserve_source_index = clause.preserve_proof().and_then(|proof| {
            let width = proof_source_tactic_count(proof);
            let start = (width != 0).then_some(next_source_index);
            next_source_index += width;
            start
        });
        let otherwise_source_index = clause.otherwise_proof().map(|_| next_source_index);
        Self {
            proof_site,
            claim_label: claim_label.clone(),
            loop_tactic_index,
            loop_source_index,
            initialize_source_index,
            preserve_source_index,
            otherwise_source_index,
        }
    }

    /// Restates a refusal from one of this loop's phase proofs at the place
    /// the user wrote. A phase proof is its own `Proof` whose tactics count
    /// from zero, so its refusals name `` `claim` tactic 0 ``, which reads as
    /// the claim's first top-level tactic. The place is the `loop` tactic,
    /// then the phase: the written phase script's own tactic, or, for the
    /// steps Click plans itself, what those steps were doing.
    /// The `loop` tactic as messages name it: the claim whose proof writes
    /// it and its tactic index there.
    pub(in crate::surface::proof) fn loop_place(&self) -> String {
        format!(
            "`{}` tactic {} (`loop`)",
            self.claim_label, self.loop_tactic_index
        )
    }

    pub(in crate::surface::proof) fn locate_phase_error(
        &self,
        error: ClickError,
        phase: LoopPhasePlace,
    ) -> ClickError {
        let head = format!("`{}` tactic ", self.claim_label);
        let loop_place = self.loop_place();
        error.with_rewritten_place(|message| {
            let rest = message.strip_prefix(&head)?;
            let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
            if digits == 0 {
                return None;
            }
            let (inner, rest) = rest.split_at(digits);
            if !(rest.starts_with(": ") || rest.starts_with(" (")) {
                return None;
            }
            Some(match phase {
                // A planned step has no written position, so a loop nested
                // in the body is named by what it is rather than by the
                // planner's own tactic count.
                LoopPhasePlace::PlannedPreservation => match rest.strip_prefix(" (`loop`)") {
                    Some(nested) => format!(
                        "{loop_place}, preserving the invariants through the loop body, at the nested `loop`{nested}"
                    ),
                    None => format!(
                        "{loop_place}, preserving the invariants through the loop body{rest}"
                    ),
                },
                LoopPhasePlace::Script(name) => {
                    format!("{loop_place}, `{name}` tactic {inner}{rest}")
                }
            })
        })
    }
}

/// Which part of a `loop` tactic a phase proof is.
#[derive(Clone, Copy)]
pub(in crate::surface::proof) enum LoopPhasePlace {
    /// The body steps Click plans for a loop without a written `maintain`.
    PlannedPreservation,
    /// A written loop phase script.
    Script(&'static str),
}

#[derive(Clone)]
pub(in crate::surface::proof) struct PlanningExecutionContext {
    pub(in crate::surface::proof) state: ExecutionState,
    pub(in crate::surface::proof) pure_facts: PureFactList,
    pub(in crate::surface::proof) surface_propositions: SurfacePropositionMap,
    pub(in crate::surface::proof) recorded_states: RecordedStates,
    pub(in crate::surface::proof) case_path: Vec<ProofCaseChoice>,
    pub(in crate::surface::proof) next_opaque_call: u64,
    pub(in crate::surface::proof) next_kernel_variable: u64,
    /// The checked false-guard lane keeps its own continuation.
    pub(in crate::surface::proof) finishes_loop_guard: bool,
    /// A direct forward `goto` suspends this path until traversal reaches its target.
    pub(in crate::surface::proof) resume_at_statement: Option<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface::proof) struct ProofCaseChoice {
    pub(in crate::surface::proof) loop_guard: Option<usize>,
    pub(in crate::surface::proof) disjunction: bool,
    pub(in crate::surface::proof) condition: SyntaxProposition,
    pub(in crate::surface::proof) value: bool,
    /// Set when the case is one arm of a proof `match`. Merging then groups
    /// the paths by arm and rebuilds the `match` instead of an `if`.
    pub(in crate::surface::proof) match_arm: Option<ProofMatchArmCase>,
}

impl From<&CaseAssumption> for ProofCaseChoice {
    fn from(assumption: &CaseAssumption) -> Self {
        let (condition, value) = assumption.disjunction_arm.as_deref().map_or(
            (&assumption.condition, assumption.value),
            |(condition, value)| (condition, *value),
        );
        Self {
            loop_guard: assumption.loop_guard,
            disjunction: assumption.disjunction_arm.is_some(),
            condition: condition.clone(),
            value,
            match_arm: assumption.match_arm.clone(),
        }
    }
}

#[derive(Clone)]
pub(in crate::surface::proof) struct PathCertificate {
    pub(in crate::surface::proof) case_path: Vec<ProofCaseChoice>,
    /// For each case of `case_path`, the tactic offset in `certificate` at
    /// which the leaf took it, when leaf selection recorded every case. The
    /// merge then keeps each case at that position: the tactics before it are
    /// shared by both arms and stay before the `if`, and the tactics after it
    /// stay inside the arms. Without recorded positions a case wraps the whole
    /// certificate, which is only valid when nothing precedes it.
    pub(in crate::surface::proof) case_offsets: Option<Vec<usize>>,
    pub(in crate::surface::proof) certificate: ProofCertificate,
}

pub(in crate::surface::proof) fn merge_path_aligned_certificates(
    claim_label: &str,
    paths: Vec<PathCertificate>,
) -> Result<ProofCertificate, ClickError> {
    merge_path_aligned_certificates_with_match_policy(claim_label, paths, false)
}

/// Merges paths produced wholly inside one proof phase. Unlike callers that
/// carry an already-selected outer path into the phase, a constructor case
/// introduced here must remain in the certificate even when every other
/// constructor was proved impossible: its arm binders still scope the leaf.
pub(in crate::surface::proof) fn merge_phase_path_aligned_certificates(
    claim_label: &str,
    paths: Vec<PathCertificate>,
) -> Result<ProofCertificate, ClickError> {
    merge_path_aligned_certificates_with_match_policy(claim_label, paths, true)
}

fn merge_path_aligned_certificates_with_match_policy(
    claim_label: &str,
    paths: Vec<PathCertificate>,
    retain_common_match_cases: bool,
) -> Result<ProofCertificate, ClickError> {
    // Each cursor borrows the checked certificate and advances through its
    // cases and steps. No recursive level converts or copies its suffix.
    struct Cursor<'a> {
        path: &'a PathCertificate,
        case: usize,
        step: usize,
    }
    impl Cursor<'_> {
        fn choices(&self) -> &[ProofCaseChoice] {
            &self.path.case_path[self.case..]
        }
        fn steps(&self) -> &[ProofStep] {
            &self.path.certificate.steps()[self.step..]
        }
        fn offset(&self) -> Option<usize> {
            self.path
                .case_offsets
                .as_ref()
                .and_then(|offsets| offsets.get(self.case))
                .copied()
        }
    }

    fn merge(
        claim_label: &str,
        mut paths: Vec<Cursor<'_>>,
        retain_common_match_cases: bool,
    ) -> Result<ProofCertificate, ClickError> {
        if paths.is_empty() {
            return Err(ClickError::new(format!(
                "`{claim_label}` path-aligned certificate has no paths"
            )));
        }
        while let Some(first) = paths[0].choices().first() {
            if first.loop_guard.is_some() || retain_common_match_cases && first.match_arm.is_some()
            {
                break;
            }
            crate::instrumentation::record_deterministic_work(paths.len());
            if !paths
                .iter()
                .all(|path| path.choices().first() == Some(first))
            {
                break;
            }
            for path in &mut paths {
                path.case += 1;
            }
        }
        if paths.iter().any(|path| path.choices().is_empty()) {
            if paths.iter().any(|path| !path.choices().is_empty()) {
                return Err(ClickError::new(format!(
                    "`{claim_label}` path-aligned certificates disagree after one proof path has already joined"
                )));
            }
            // Duplicate paths meet here, instead of an all-pairs scan of
            // their full case lists before merging. Their checked suffixes
            // must agree, just as the original whole certificates did.
            let first = &paths[0];
            for path in paths.iter().skip(1) {
                if std::ptr::eq(path.steps(), first.steps()) {
                    crate::instrumentation::record_deterministic_work(1);
                    continue;
                }
                crate::instrumentation::record_deterministic_work(path.steps().len());
                if path.steps() != first.steps() {
                    return Err(ClickError::new(format!(
                        "`{claim_label}` produced different certificates for the same proof path"
                    )));
                }
            }
            if first.step == 0 {
                crate::instrumentation::record_deterministic_work(1);
                return Ok(first.path.certificate.clone());
            }
            crate::instrumentation::record_deterministic_work(first.steps().len());
            return Ok(ProofCertificate::from_validated_steps(
                first.steps().to_vec(),
            ));
        }

        let choice = &paths[0].choices()[0];
        let loop_guard = choice.loop_guard;
        let condition = choice.condition.clone();
        let disjunction = choice.disjunction;
        let match_header = choice.match_arm.as_ref().map(|case| case.source.clone());
        crate::instrumentation::record_deterministic_work(paths.len());
        if paths
            .iter()
            .any(|path| path.choices()[0].loop_guard != loop_guard)
        {
            return Err(ClickError::new(format!(
                "`{claim_label}` path-aligned certificates disagree on the next loop exit"
            )));
        }
        if let Some(header) = &match_header {
            if paths.iter().any(|path| {
                path.choices()[0]
                    .match_arm
                    .as_ref()
                    .is_none_or(|case| &case.source != header)
            }) {
                return Err(ClickError::new(format!(
                    "`{claim_label}` path-aligned certificates have incompatible next proof `match`"
                )));
            }
        } else if paths.iter().any(|path| {
            path.choices()[0].condition != condition
                || path.choices()[0].disjunction != disjunction
                || path.choices()[0].match_arm.is_some()
        }) {
            return Err(ClickError::new(format!(
                "`{claim_label}` path-aligned certificates have incompatible next branch conditions"
            )));
        }

        let bad_offset = || {
            ClickError::new(format!(
                "`{claim_label}` path-aligned certificate case offset exceeds its tactics"
            ))
        };
        // Recorded positions are applied only when every path agrees. A
        // joined path may retain offsets from its pre-join certificate;
        // differing records keep the original whole-certificate wrapper.
        let mut offset = paths[0].offset();
        crate::instrumentation::record_deterministic_work(paths.len());
        for path in paths.iter().skip(1) {
            if path.offset() != offset {
                offset = None;
            }
        }
        let mut prefix = Vec::new();
        if let Some(recorded) = offset {
            let offset = recorded.checked_sub(paths[0].step).ok_or_else(bad_offset)?;
            let shared = paths[0].steps().get(..offset).ok_or_else(bad_offset)?;
            for path in &paths {
                crate::instrumentation::record_deterministic_work(offset);
                if path.steps().get(..offset) != Some(shared) {
                    return Err(ClickError::new(format!(
                        "`{claim_label}` path-aligned certificates disagree before their next case `{}`",
                        describe_click_proposition(&condition)
                    )));
                }
            }
            crate::instrumentation::record_deterministic_work(shared.len());
            prefix.extend_from_slice(shared);
            for path in &mut paths {
                path.step += offset;
            }
        }

        crate::instrumentation::record_deterministic_work(paths.len() + 1);
        if let Some(loop_index) = loop_guard {
            let common = paths[0].steps().first();
            let Some(ProofStep::Loop(clause)) = common else {
                return Err(ClickError::new(
                    "finishing guard lost its checked loop certificate",
                ));
            };
            let mut clause = clause.clone();
            if clause.region != CodeRegion::Loop(loop_index) {
                return Err(ClickError::new("finishing guard selected a different loop"));
            }
            if paths.iter().any(|path| path.steps().first() != common) {
                return Err(ClickError::new(
                    "loop exit paths disagree on their checked loop certificate",
                ));
            }
            let mut finishing = Vec::new();
            let mut continuing = Vec::new();
            for mut path in paths {
                let finishes = path.choices()[0].value;
                path.step += 1;
                path.case += 1;
                if finishes {
                    finishing.push(path);
                } else {
                    continuing.push(path);
                }
            }
            let otherwise = clause
                .otherwise_proof
                .as_mut()
                .ok_or_else(|| ClickError::new("finishing guard lost its checked prefix"))?;
            otherwise.steps_mut().push(ProofStep::Finish);
            otherwise
                .steps_mut()
                .extend(merge(claim_label, finishing, retain_common_match_cases)?.into_steps());
            prefix.push(ProofStep::Loop(clause));
            if !continuing.is_empty() {
                prefix.extend(
                    merge(claim_label, continuing, retain_common_match_cases)?.into_steps(),
                );
            }
        } else if let Some(header) = match_header {
            let mut arm_paths: Vec<Vec<Cursor<'_>>> =
                (0..header.arms.len()).map(|_| Vec::new()).collect();
            let mut continuation_paths = Vec::new();
            let mut continuing_prefixes = None;
            for mut path in paths {
                let destination = &path.path.case_path[path.case]
                    .match_arm
                    .as_ref()
                    .expect("a match case names its destination")
                    .destination;
                path.case += 1;
                match destination {
                    ProofMatchDestination::Constructor(arm) => {
                        let Some(slot) = arm_paths.get_mut(*arm) else {
                            return Err(ClickError::new(format!(
                                "`{claim_label}` path-aligned certificate names an unknown proof `match` arm"
                            )));
                        };
                        slot.push(path);
                    }
                    ProofMatchDestination::Continuation(prefixes) => {
                        if continuing_prefixes
                            .as_ref()
                            .is_some_and(|old| !Arc::ptr_eq(old, prefixes))
                        {
                            return Err(ClickError::new(format!(
                                "`{claim_label}` match continuation has inconsistent constructor prefixes"
                            )));
                        }
                        continuing_prefixes = Some(prefixes.clone());
                        continuation_paths.push(path);
                    }
                }
            }
            let continuing = continuing_prefixes.as_deref().unwrap_or(&[]);
            let mut arms = Vec::with_capacity(header.arms.len());
            for (index, (arm, paths)) in header.arms.iter().zip(arm_paths).enumerate() {
                let proof = if let Some(checked) = continuing.get(index).and_then(Option::as_ref) {
                    if !paths.is_empty() {
                        return Err(ClickError::new(format!(
                            "`{claim_label}` match constructor both finishes and joins"
                        )));
                    }
                    checked.clone()
                } else if paths.is_empty() {
                    // No path means the written arm closed by contradiction;
                    // admit its source tactics exactly as the old merger did.
                    crate::instrumentation::record_deterministic_work(arm.tactics.len());
                    ProofCertificate::from_proof_tactics(&arm.tactics).map_err(|error| {
                        ClickError::new(format!(
                            "`{claim_label}` merged an invalid path-aligned certificate: {error}"
                        ))
                    })?
                } else {
                    let checked = merge(claim_label, paths, retain_common_match_cases)?;
                    if continuing_prefixes.is_some() {
                        let mut steps = vec![ProofStep::Finish];
                        steps.extend(checked.into_steps());
                        ProofCertificate::from_steps(steps)?
                    } else {
                        checked
                    }
                };
                arms.push(CertificateInductionArm {
                    leaves_join: matches!(proof.steps().first(), Some(ProofStep::Finish)),
                    type_name: arm.type_name.clone(),
                    variant: arm.variant.clone(),
                    bindings: arm.bindings.clone(),
                    proof: Box::new(proof),
                });
            }
            let continuation = if continuation_paths.is_empty() {
                None
            } else {
                Some(Box::new(merge(
                    claim_label,
                    continuation_paths,
                    retain_common_match_cases,
                )?))
            };
            prefix.push(ProofStep::Match {
                scrutinee: header.scrutinee.clone(),
                ensuring: header.ensuring.clone(),
                arms,
                continuation,
            });
        } else {
            let (mut then_paths, mut else_paths) = (Vec::new(), Vec::new());
            for mut path in paths {
                let value = path.choices()[0].value;
                path.case += 1;
                if value {
                    then_paths.push(path);
                } else {
                    else_paths.push(path);
                }
            }
            if then_paths.is_empty() || else_paths.is_empty() {
                return Err(ClickError::new(format!(
                    "`{claim_label}` path-aligned certificate is missing one branch of `{}`",
                    describe_click_proposition(&condition)
                )));
            }
            let split = if disjunction {
                ProofCaseCondition::Cases(condition)
            } else {
                ProofCaseCondition::If(condition)
            };
            prefix.push(split.step(
                None,
                merge(claim_label, then_paths, retain_common_match_cases)?,
                merge(claim_label, else_paths, retain_common_match_cases)?,
            ));
        }
        // Every prefix came from a checked certificate and every new control
        // node contains checked children. Revalidating their whole subtrees
        // at each parent would reintroduce the depth-dependent walk.
        Ok(ProofCertificate::from_validated_steps(prefix))
    }

    crate::instrumentation::record_deterministic_work(paths.len());
    let cursors = paths
        .iter()
        .map(|path| Cursor {
            path,
            case: 0,
            step: 0,
        })
        .collect();
    merge(claim_label, cursors, retain_common_match_cases)
}

/// The certificate offsets at which a path took its proof-level cases, as the
/// split recorded them on the checked derivation, when every case has one.
pub(in crate::surface::proof) fn recorded_case_offsets(
    presentation: &ExecutionProofPresentation,
    cases: usize,
) -> Option<Vec<usize>> {
    let choices = &presentation.surface_record.path_choices;
    (choices.len() == cases).then(|| choices.iter().map(|choice| choice.tactic_offset).collect())
}

/// Selects the leaf's own arm of every proof `if` along `case_path`, splicing
/// the arm's tactics in place. Also returns the offset of each case in the
/// selected tactics, when every case corresponds to a proof `if` (cases taken
/// at C branches without a proof `if` leave no position to record).
pub(in crate::surface::proof) fn certificate_leaf_for_case_path(
    claim_label: &str,
    tactics: &[ProofTactic],
    case_path: &[ProofCaseChoice],
) -> Result<(ProofCertificate, Option<Vec<usize>>), ClickError> {
    pub(in crate::surface::proof) fn select(
        claim_label: &str,
        tactics: &[ProofTactic],
        case_path: &[ProofCaseChoice],
        next_case: &mut usize,
        selected: &mut Vec<ProofTactic>,
        offsets: &mut Vec<usize>,
    ) -> Result<(), ClickError> {
        for tactic in tactics {
            match tactic {
                ProofTactic::Loop(clause)
                    if case_path
                        .get(*next_case)
                        .and_then(|case| case.loop_guard)
                        .is_some_and(|index| clause.region() == &CodeRegion::Loop(index)) =>
                {
                    offsets.push(selected.len());
                    *next_case += 1;
                    selected.push(tactic.clone());
                }
                ProofTactic::If(proof_if) if proof_if.ensuring.is_some() => {
                    selected.push(tactic.clone());
                }
                ProofTactic::If(proof_if) => {
                    // A `branch` whose guard the path already decided is
                    // certified as a proof `if` with one empty arm: it is the
                    // C `if` consumed on this one path, not a case the
                    // validation path split at. Keep it whole and charge no
                    // case (A26, gap 57a); without this a `branch` in a
                    // `maintain` arm is refused as a certificate that
                    // disagrees with its validation path.
                    let matched_case = case_path.get(*next_case).filter(|choice| {
                        choice.loop_guard.is_none()
                            && choice.match_arm.is_none()
                            && !choice.disjunction
                            && super::super::proof_object::same_branch_condition(
                                &choice.condition,
                                &proof_if.condition,
                            )
                    });
                    //
                    // The same holds for a proof `if` whose arms rejoined:
                    // the path that leaves it took neither case, so it is
                    // one step of that path and stays whole.
                    let Some(choice) = matched_case else {
                        selected.push(tactic.clone());
                        continue;
                    };
                    offsets.push(selected.len());
                    *next_case += 1;
                    select(
                        claim_label,
                        if choice.value {
                            &proof_if.then_tactics
                        } else {
                            &proof_if.else_tactics
                        },
                        case_path,
                        next_case,
                        selected,
                        offsets,
                    )?;
                }
                ProofTactic::Cases(cases) if cases.ensuring.is_none() => {
                    let (condition, left, right) = cases.binary();
                    let Some(choice) = case_path.get(*next_case).filter(|choice| {
                        choice.loop_guard.is_none()
                            && choice.disjunction
                            && choice.condition == condition
                    }) else {
                        selected.push(tactic.clone());
                        continue;
                    };
                    offsets.push(selected.len());
                    *next_case += 1;
                    select(
                        claim_label,
                        if choice.value { &left } else { &right },
                        case_path,
                        next_case,
                        selected,
                        offsets,
                    )?;
                }
                // A split that rejoins through an interface is one step of
                // the path that leaves it, not a case the path took: its
                // arms are checked inside it. Keep it whole and charge no
                // case.
                ProofTactic::Match(proof_match) if proof_match.ensuring.is_some() => {
                    selected.push(tactic.clone());
                }
                ProofTactic::Match(proof_match) => {
                    // A `match` whose arms rejoined without an interface is
                    // one step of the path that leaves it, like one that
                    // rejoined through `ensuring`: the path took none of its
                    // arms, so its next case, if any, belongs to a later
                    // split.
                    let Some(arm_case) = case_path
                        .get(*next_case)
                        .and_then(|choice| choice.match_arm.as_ref())
                        .filter(|arm_case| {
                            Arc::ptr_eq(&arm_case.source, proof_match)
                                || arm_case.source == *proof_match
                        })
                    else {
                        selected.push(tactic.clone());
                        continue;
                    };
                    let ProofMatchDestination::Constructor(index) = arm_case.destination else {
                        selected.push(tactic.clone());
                        continue;
                    };
                    offsets.push(selected.len());
                    let arm = proof_match.arms.get(index).ok_or_else(|| {
                        ClickError::new(format!(
                            "`{claim_label}` surface certificate proof `match` has no arm {index}"
                        ))
                    })?;
                    *next_case += 1;
                    select(
                        claim_label,
                        &arm.tactics,
                        case_path,
                        next_case,
                        selected,
                        offsets,
                    )?;
                }
                _ => selected.push(tactic.clone()),
            }
        }
        Ok(())
    }

    let mut next_case = 0;
    let mut selected = Vec::new();
    let mut offsets = Vec::new();
    select(
        claim_label,
        tactics,
        case_path,
        &mut next_case,
        &mut selected,
        &mut offsets,
    )?;
    let certificate = ProofCertificate::from_proof_tactics(&selected).map_err(|error| {
        ClickError::new(format!(
            "`{claim_label}` selected a non-surface certificate leaf: {error}"
        ))
    })?;
    let offsets = (offsets.len() == case_path.len()).then_some(offsets);
    Ok((certificate, offsets))
}

#[derive(Clone)]
pub(in crate::surface::proof) struct CertifiedConditionTransition {
    pub(in crate::surface::proof) is_true: bool,
    /// The kernel fact context the theorem was proved under.
    pub(in crate::surface::proof) context: PureFactContext,
    pub(in crate::surface::proof) pure_facts: PureFactList,
    pub(in crate::surface::proof) path_facts: Vec<Proposition>,
    pub(in crate::surface::proof) theorem: Theorem,
}

/// The C condition as a proof proposition. A step result in it is spelled by
/// its step, by the conversion every C fragment gets.
pub(in crate::surface::proof) fn surface_program_condition(
    condition: &ProgramExpression,
    state: &ExecutionState,
    points: Option<&RecordedStates>,
) -> Result<SyntaxProposition, ClickError> {
    Ok(surface_program_condition_unresolved(
        condition, state, points,
    ))
}

fn surface_program_condition_unresolved(
    condition: &ProgramExpression,
    state: &ExecutionState,
    points: Option<&RecordedStates>,
) -> SyntaxProposition {
    let no_values = BTreeMap::new();
    let source_names = crate::surface::lowering::ContractSubstitutions::with_source_names(
        &no_values,
        state.locals(),
        points,
    );
    // A local is written by its name where the condition's state resolves
    // that name to it, as a proof that writes the condition reads it.
    let expression = |expression: &ProgramExpression| -> SyntaxTerm {
        substitute_program_expression_as_contract_with_numerals(
            expression,
            source_names.clone(),
            true,
        )
        .expect("converting a C expression without substitutions cannot fail")
    };

    let comparison =
        |left: &ProgramExpression, operator: ComparisonOperator, right: &ProgramExpression| {
            let address_comparison =
                matches!(
                    operator,
                    ComparisonOperator::Equal | ComparisonOperator::NotEqual
                ) && crate::kernel::program_expression_has_pointer_type(state, left)
                    && crate::kernel::program_expression_has_pointer_type(state, right);
            let operand = |value: &ProgramExpression| {
                if address_comparison {
                    expression(&crate::kernel::program_expression::cast(
                        value.clone(),
                        ProgramType::UInt64,
                    ))
                } else {
                    expression(value)
                }
            };
            SyntaxProposition::Comparison {
                left: operand(left),
                operator,
                right: operand(right),
            }
        };
    match condition {
        // Boolean conversion preserves truthiness. Retain the predicate's
        // ordinary source spelling rather than printing a value-level cast
        // around a comparison, which has no contract-expression syntax.
        ProgramExpression::Cast {
            expression,
            target_type: ProgramType::Bool,
            ..
        } => surface_program_condition_unresolved(expression, state, points),
        ProgramExpression::Equal(left, right) => comparison(left, ComparisonOperator::Equal, right),
        ProgramExpression::NotEqual(left, right) => {
            comparison(left, ComparisonOperator::NotEqual, right)
        }
        ProgramExpression::LessThan(left, right) => {
            comparison(left, ComparisonOperator::LessThan, right)
        }
        ProgramExpression::LessEqual(left, right) => {
            comparison(left, ComparisonOperator::LessEqual, right)
        }
        ProgramExpression::GreaterThan(left, right) => {
            comparison(left, ComparisonOperator::GreaterThan, right)
        }
        ProgramExpression::GreaterEqual(left, right) => {
            comparison(left, ComparisonOperator::GreaterEqual, right)
        }
        ProgramExpression::Not(body) => SyntaxProposition::Not(Box::new(
            surface_program_condition_unresolved(body, state, points),
        )),
        ProgramExpression::And(left, right) => SyntaxProposition::And(
            Box::new(surface_program_condition_unresolved(left, state, points)),
            Box::new(surface_program_condition_unresolved(right, state, points)),
        ),
        ProgramExpression::Or(left, right) => SyntaxProposition::Or(
            Box::new(surface_program_condition_unresolved(left, state, points)),
            Box::new(surface_program_condition_unresolved(right, state, points)),
        ),
        // A `bool` value is the claim on itself (Stage 5): `Bool` has no
        // integer value to compare with zero.
        condition if crate::kernel::program_expression_has_bool_type(state, condition) => {
            SyntaxProposition::Comparison {
                left: expression(condition),
                operator: ComparisonOperator::NotEqual,
                right: crate::surface::bool_literal(false),
            }
        }
        condition => SyntaxProposition::Comparison {
            left: expression(condition),
            operator: ComparisonOperator::NotEqual,
            right: expression(&ProgramExpression::value(int32(0))),
        },
    }
}

#[derive(Clone, Copy)]
pub(in crate::surface) enum StatementPrerequisitePolicy {
    Exact,
    /// A simple step's checking, with no search over the proof context: an
    /// obligation no fact states and no local
    /// kernel decision closes is refused with its structured requirement.
    /// Supported source-backed call prerequisites are refused even when the
    /// exact proposition is present, so smart execution answers them by
    /// retaining a checked `have` and retrying the same simple step.
    Retained,
    /// `Retained` without that exposure: what a bare `step()` and a step
    /// written with a `by` body or `requires` entries use. Inside
    /// [`probe_open_obligations`], its refusals are recorded instead.
    ///
    /// [`probe_open_obligations`]: super::transition_certification::probe_open_obligations
    Fast,
}

/// The source-backed retry admits pure condition/logical trees and the
/// deliberately narrow quantified external-byte-range slice. Other
/// stateful propositions remain on the compatibility route until their
/// state transport is defined.
const SOURCE_CAPABILITY_MAX_NODES: usize = 4096;

fn is_one_byte_external_range(bytes: MachineOperandView<'_>) -> bool {
    let bytes = bytes.written_input_view();
    matches!(
        bytes.written_literal_bits(),
        Some((MachineIntegerType::Int32 | MachineIntegerType::UInt32, 1))
    ) || matches!(bytes.binary(), Some((MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Subtract, [end, start]))
            if end.is_int32_successor_of(start))
}

/// Recognize only the direct kernel carrier shapes.  The main iterative walk
/// below checks their terms, epochs, and quantifier depth.
fn source_range_capability_is_supported(proposition: &Proposition) -> Option<bool> {
    let Proposition::ForAll { sort, .. } = proposition else {
        let Proposition::Exists {
            var,
            sort: Sort::ProgramInt32,
            body,
            ..
        } = proposition
        else {
            return None;
        };
        // A source-level existential range may contain the quantified byte
        // requirement directly. It has the same one nested-quantifier budget
        // as the guarded form below; all atoms and pointer terms are still
        // checked by the bounded walk.
        if source_range_universal_is_supported(body) {
            return Some(true);
        }
        let Proposition::And(left, right) = body.as_ref() else {
            return None;
        };
        let guard = |p: &Proposition| {
            let Proposition::ConditionIs(field, false) = p else {
                return false;
            };
            matches!(
                field.producer_view().overflow(),
                Some((MachineIntegerType::Int32, OverflowOperation::Add, [left, right]))
                    if left.variable() == Some(&**var)
                        && right.literal() == Some(OldMachineTerm::constant(1))
            )
        };
        let range = if guard(left) {
            right
        } else if guard(right) {
            left
        } else {
            return None;
        };
        return source_range_universal_is_supported(range).then_some(true);
    };
    (*sort == Sort::ProgramInt32 && source_range_universal_is_supported(proposition))
        .then_some(false)
}

fn source_range_universal_is_supported(proposition: &Proposition) -> bool {
    let Proposition::ForAll { sort, body, .. } = proposition else {
        return false;
    };
    let Proposition::Implies(_, consequent) = body.as_ref() else {
        return false;
    };
    let Proposition::MemoryLoadable { base, bytes, .. } = consequent.as_ref() else {
        return false;
    };
    *sort == Sort::ProgramInt32
        && matches!(base.base, crate::kernel::AddressBase::ExternalArgument)
        && is_one_byte_external_range(bytes.operand_view())
}

/// A whole written existential range can require a caller-witness projection
/// even when lowering produced no implicit per-cell read obligations. This
/// only enables proof search; the retained source projection and transport
/// steps still check every premise and state independently.
fn has_explicit_existential_byte_range(proposition: &Proposition) -> bool {
    let proposition = match proposition {
        Proposition::Implies(_, body) => body.as_ref(),
        proposition => proposition,
    };
    let Proposition::Exists {
        var,
        sort: Sort::ProgramInt32,
        body,
        ..
    } = proposition
    else {
        return false;
    };
    let index = OldMachineTerm::var(**var);
    let mut work = vec![body.as_ref()];
    let mut visited = 0;
    while let Some(part) = work.pop() {
        visited += 1;
        crate::instrumentation::record_deterministic_work(1);
        if visited > SOURCE_CAPABILITY_MAX_NODES {
            return false;
        }
        match part {
            Proposition::And(left, right) => {
                work.push(left);
                work.push(right);
            }
            Proposition::MemoryLoadable { base, bytes, .. }
                if base.base == crate::kernel::AddressBase::ExternalArgument
                    && bytes
                        .operand_view()
                        .written_input_view()
                        .is_int32_successor_of(MachineOperandView::Old(&index)) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(in crate::surface) fn source_backed_requirement_is_supported(
    proposition: &Proposition,
    source_requirement_ordinal: Option<usize>,
    source_requirement_is_state_independent: bool,
    source_memory_state: Option<crate::kernel::MemoryStateIdentity>,
) -> Result<bool, ClickError> {
    if source_requirement_ordinal.is_none() {
        return Ok(false);
    }
    let explicit_range = !source_requirement_is_state_independent
        && has_explicit_existential_byte_range(proposition);
    let range_kind = if explicit_range {
        Some(true)
    } else if source_requirement_is_state_independent {
        None
    } else {
        match proposition {
            Proposition::ForAll { .. } | Proposition::Exists { .. } => {
                source_range_capability_is_supported(proposition)
            }
            _ => None,
        }
    };
    // A malformed stateful quantifier must fail closed rather than fall
    // through to the static load-variable compatibility family.
    if !source_requirement_is_state_independent
        && matches!(
            proposition,
            Proposition::ForAll { .. } | Proposition::Exists { .. }
        )
        && range_kind.is_none()
    {
        return Ok(false);
    }
    let quantified_external_range = range_kind.is_some();
    let guarded_external_range = range_kind == Some(true);
    // The ordinary source-backed path is restricted to state-independent
    // propositions.  Static-array preconditions are the one deliberately
    // audited exception: their indexed loads are read at the call frontier,
    // so they may be retried only when every load variable is registered from
    // that exact state and names static storage below.
    let static_state = if source_requirement_is_state_independent || quantified_external_range {
        None
    } else {
        let Some(source_memory_state) = source_memory_state else {
            return Ok(false);
        };
        Some(source_memory_state)
    };
    enum Work<'a> {
        Proposition(&'a Proposition, usize),
        Condition(crate::kernel::BooleanOperandView<'a>),
        Machine(MachineOperandView<'a>),
        PointerOffset(&'a AddressOffset),
    }
    /// The walk's flags and its shared counters. A scaled index's operand
    /// is walked by a nested walk over the same state, run where the
    /// operand's item would have been popped, so it visits and counts as one
    /// stack would.
    struct Walk {
        quantified_external_range: bool,
        guarded_external_range: bool,
        explicit_range: bool,
        static_state: Option<crate::kernel::MemoryStateIdentity>,
        visited: usize,
        saw_static_load: bool,
        saw_external_range: bool,
    }
    /// `Ok(false)` refuses the requirement; `Ok(true)` finishes the walk.
    fn walk<'a>(
        mut work: Vec<Work<'a>>,
        state: &mut Walk,
        inspect_written_arguments: bool,
    ) -> Result<bool, ClickError> {
        let quantified_external_range = state.quantified_external_range;
        let guarded_external_range = state.guarded_external_range;
        let explicit_range = state.explicit_range;
        let static_state = state.static_state;
        while let Some(item) = work.pop() {
            state.visited += 1;
            crate::instrumentation::record_deterministic_work(1);
            if state.visited > SOURCE_CAPABILITY_MAX_NODES {
                return Err(ClickError::new(format!(
                    "source-backed requirement capability exceeded structural limit {SOURCE_CAPABILITY_MAX_NODES}"
                )));
            }
            super::super::check_verification_deadline()?;
            match item {
                Work::Proposition(Proposition::ConditionIs(field, true), _)
                    if quantified_external_range
                        && matches!(
                            field.producer_view().overflow(),
                            Some((MachineIntegerType::Int32, OverflowOperation::Add, _))
                        ) =>
                {
                    return Ok(false);
                }
                Work::Proposition(Proposition::ConditionIs(condition, _), _) => {
                    if condition.producer_view().constant().is_some() {
                        continue;
                    }
                    if let Some(variable) = condition.producer_view().variable() {
                        if crate::kernel::is_load_variable(variable) {
                            return Ok(false);
                        }
                    } else {
                        work.push(Work::Condition(condition.producer_view()));
                    }
                }
                Work::Proposition(Proposition::And(left, right), depth)
                | Work::Proposition(Proposition::Or(left, right), depth)
                | Work::Proposition(Proposition::Implies(left, right), depth) => {
                    work.push(Work::Proposition(right, depth));
                    work.push(Work::Proposition(left, depth));
                }
                Work::Proposition(Proposition::Not(body), depth) => {
                    work.push(Work::Proposition(body, depth));
                }
                Work::Proposition(Proposition::ForAll { body, .. }, depth)
                | Work::Proposition(Proposition::Exists { body, .. }, depth) => {
                    let maximum_depth = usize::from(guarded_external_range);
                    if depth > maximum_depth {
                        return Ok(false);
                    }
                    work.push(Work::Proposition(body, depth + 1));
                }
                Work::Proposition(Proposition::MemoryLoadable { base, bytes, .. }, _)
                    if quantified_external_range
                        && matches!(base.base, crate::kernel::AddressBase::ExternalArgument)
                        && (is_one_byte_external_range(bytes.operand_view()) || explicit_range) =>
                {
                    state.saw_external_range = true;
                    work.push(Work::Machine(bytes.operand_view()));
                    work.push(Work::PointerOffset(&base.offset));
                }
                Work::Proposition(
                    Proposition::MemoryReadDefined {
                        pointer,
                        value_type: ProgramType::UInt8,
                        ..
                    },
                    _,
                ) if explicit_range
                    && matches!(pointer.base, crate::kernel::AddressBase::ExternalArgument) =>
                {
                    work.push(Work::PointerOffset(&pointer.offset));
                }
                Work::Proposition(_, _) => return Ok(false),
                Work::Condition(view) => {
                    let Some((_, operands)) = view.machine_arguments() else {
                        return Ok(false);
                    };
                    work.extend(operands.into_iter().rev().map(Work::Machine));
                }
                Work::Machine(view) => {
                    // Predicate and byte-count inputs expose their exact producer
                    // arguments. A scaled pointer index has its own bounded syntax.
                    let view = if inspect_written_arguments {
                        view.written_input_view()
                    } else {
                        view
                    };
                    if let Some(variable) = view.variable() {
                        if !crate::kernel::is_load_variable(variable)
                            || (quantified_external_range
                                && crate::kernel::registered_load_for_variable(variable).is_some())
                        {
                            continue;
                        }
                        if !static_state.is_some_and(|state| {
                            registered_static_load_matches_state(variable, state)
                        }) {
                            return Ok(false);
                        }
                        state.saw_static_load = true;
                    } else if view.read_kind().is_some() {
                        if quantified_external_range {
                            continue;
                        }
                        if !static_state.is_some_and(|state| {
                            registered_static_memory_load_matches_state(view, state)
                        }) {
                            return Ok(false);
                        }
                        state.saw_static_load = true;
                    } else if let Some((
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                        _,
                        children,
                    )) = view.binary()
                    {
                        work.extend(children.into_iter().rev().map(Work::Machine));
                    } else if let Some((
                        MachineIntegerType::Int32,
                        MachineUnaryOp::BitwiseNot,
                        child,
                    )) = view.unary()
                    {
                        work.push(Work::Machine(child));
                    } else if !view.is_written_word_literal() {
                        return Ok(false);
                    }
                }
                Work::PointerOffset(offset) => match offset.view() {
                    OffsetView::Constant(_) => {}
                    OffsetView::Variable(variable) => {
                        if crate::kernel::is_load_variable(&variable)
                            && crate::kernel::registered_load_for_variable(&variable).is_none()
                        {
                            return Ok(false);
                        }
                    }
                    OffsetView::Add(left, right) => {
                        work.push(Work::PointerOffset(right));
                        work.push(Work::PointerOffset(left));
                    }
                    OffsetView::Int32Scaled { index, .. }
                    | OffsetView::Int64Scaled { index, .. } => {
                        if !walk(vec![Work::Machine(index.operand_view())], state, false)? {
                            return Ok(false);
                        }
                    }
                },
            }
        }
        Ok(true)
    }
    let mut state = Walk {
        quantified_external_range,
        guarded_external_range,
        explicit_range,
        static_state,
        visited: 0,
        saw_static_load: false,
        saw_external_range: false,
    };
    if !walk(vec![Work::Proposition(proposition, 0)], &mut state, true)? {
        return Ok(false);
    }
    let Walk {
        saw_static_load,
        saw_external_range,
        ..
    } = state;
    if quantified_external_range {
        return Ok(saw_external_range && !saw_static_load);
    }
    Ok(static_state.is_none() || saw_static_load)
}

/// Stateful source-backed requirements are admitted only for the audited
/// static-array and quantified external-range families.  A load variable is
/// usable in the static-array family only if its defining load was registered
/// and its pointer names a linked/static block.  The carrier's exact source
/// state is checked by the retained-have source lookup before any proof is
/// built; this classifier must not confuse the callee's entry projection with
/// the caller's persistent memory node.  In particular, heap blocks and
/// unregistered loads remain on the compatibility path.
fn registered_static_load_matches_state(
    variable: &Variable,
    source_memory_state: crate::kernel::MemoryStateIdentity,
) -> bool {
    let Some((_memory, pointer)) = crate::kernel::registered_load_for_variable(variable) else {
        return false;
    };
    let Some((origin, origin_pointer)) =
        crate::kernel::registered_load_origin_point_for_variable(variable)
    else {
        return false;
    };
    // The registry's first-seen origin is the authoritative load epoch.  It
    // must be the exact source carrier identity; equal contents or matching
    // static markers are not a transport relation.
    if pointer != origin_pointer
        || crate::kernel::MemoryStateIdentity::of(origin.seen_memory().memory())
            != source_memory_state
    {
        return false;
    }
    matches!(
        pointer.base,
        crate::kernel::AddressBase::Concrete(ref block)
            if AddressBase::is_static_name(block) || AddressBase::is_global_name(block)
    )
}

fn registered_static_memory_load_matches_state(
    term: MachineOperandView<'_>,
    source_memory_state: crate::kernel::MemoryStateIdentity,
) -> bool {
    let Some(read) = crate::kernel::scalar_read_observation(term) else {
        return false;
    };
    let Some(origin) = read.origin else {
        return false;
    };
    crate::kernel::MemoryStateIdentity::of(origin.seen_memory().memory()) == source_memory_state
        && matches!(read.pointer.base,
            AddressBase::Concrete(ref block)
                if AddressBase::is_static_name(block) || AddressBase::is_global_name(block))
}

/// Whether this non-assumable call obligation is eligible for the
/// source-backed retained-have path.  Contextual checking and Planning share
/// this gate so neither route can silently derive the same source requirement.
pub(in crate::surface) fn source_backed_requirement_should_intercept(
    obligation: &ProofObligation,
    current_memory: &crate::kernel::SymbolicMemory,
) -> Result<bool, ClickError> {
    if obligation.is_assumable() {
        return Ok(false);
    }
    let Some(site) = obligation.call_requirement_site() else {
        return Ok(false);
    };
    if crate::kernel::MemoryStateIdentity::of(current_memory) != site.source_memory_state {
        return Ok(false);
    }
    source_backed_requirement_is_supported(
        obligation.proposition(),
        site.source_requirement_ordinal,
        site.source_requirement_is_state_independent,
        site.source_load_state,
    )
}

#[derive(Clone, Copy)]
pub(in crate::surface::proof) enum LoopStepPolicy {
    EnterBody,
    ApplyVerifiedRule,
}

#[derive(Clone, Copy)]
pub(in crate::surface::proof) enum LoopPreservationSource {
    Automatic,
    ExecutionProof,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface::tests::raw_machine_comparison;

    fn balanced_path_certificates(leaves: usize, tail: usize) -> Vec<PathCertificate> {
        (0..leaves)
            .map(|leaf| {
                let (mut low, mut high) = (0, leaves);
                let mut case_path = Vec::new();
                let mut offsets = Vec::new();
                let mut tactics = Vec::new();
                while high - low > 1 {
                    let middle = (low + high) / 2;
                    tactics.push(ProofTactic::PointLet {
                        name: format!("prefix-{low}-{high}"),
                        point: crate::surface::ProgramPointRef {
                            region: crate::surface::CodeRegionRef::Region(0),
                            kind: crate::surface::ProgramPointKind::Entry,
                        },
                    });
                    offsets.push(tactics.len());
                    case_path.push(ProofCaseChoice {
                        loop_guard: None,
                        disjunction: false,
                        condition: SyntaxProposition::Comparison {
                            left: SyntaxTerm::Binding("k".into()),
                            operator: ComparisonOperator::LessThan,
                            right: SyntaxTerm::IntegerLiteral(middle.to_string()),
                        },
                        value: leaf < middle,
                        match_arm: None,
                    });
                    if leaf < middle {
                        high = middle;
                    } else {
                        low = middle;
                    }
                }
                for index in 0..tail {
                    tactics.push(ProofTactic::PointLet {
                        name: format!("leaf-{leaf}-{index}"),
                        point: crate::surface::ProgramPointRef {
                            region: crate::surface::CodeRegionRef::Region(0),
                            kind: crate::surface::ProgramPointKind::Entry,
                        },
                    });
                }
                PathCertificate {
                    case_path,
                    case_offsets: Some(offsets),
                    certificate: ProofCertificate::from_proof_tactics(&tactics).unwrap(),
                }
            })
            .collect()
    }

    #[test]
    fn path_certificate_merge_preserves_duplicates_and_rejects_disagreement() {
        let paths = balanced_path_certificates(4, 2);
        let expected = merge_path_aligned_certificates("duplicates", paths.clone()).unwrap();
        let mut duplicated = paths.clone();
        duplicated.extend(paths.clone());
        assert_eq!(
            merge_path_aligned_certificates("duplicates", duplicated).unwrap(),
            expected
        );
        let mut conflicting = paths.clone();
        let mut changed = paths[0].clone();
        let mut tactics = changed.certificate.to_proof_tactics();
        *tactics.last_mut().unwrap() = ProofTactic::PointLet {
            name: "different-leaf".into(),
            point: crate::surface::ProgramPointRef {
                region: crate::surface::CodeRegionRef::Region(0),
                kind: crate::surface::ProgramPointKind::Entry,
            },
        };
        changed.certificate = ProofCertificate::from_proof_tactics(&tactics).unwrap();
        conflicting.push(changed);
        let error = merge_path_aligned_certificates("duplicates", conflicting).unwrap_err();
        assert!(error.message().contains("same proof path"));

        let mut bad_offset = paths;
        for path in &mut bad_offset {
            path.case_offsets.as_mut().unwrap()[0] = usize::MAX;
        }
        assert!(merge_path_aligned_certificates("offset", bad_offset).is_err());
    }

    #[test]
    fn source_capability_walk_is_iterative_and_bounded() {
        let leaf =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        for depth in [1, 16, 128, 1024] {
            let supported =
                (0..depth).fold(leaf.clone(), |body, _| Proposition::Not(Box::new(body)));
            assert!(
                source_backed_requirement_is_supported(&supported, Some(0), true, None).unwrap()
            );
        }

        let over_budget = (0..4096).fold(leaf.clone(), |body, _| Proposition::Not(Box::new(body)));
        let error = source_backed_requirement_is_supported(&over_budget, Some(0), true, None)
            .expect_err("the structural capability bound must be an actionable error");
        assert!(error.message().contains("structural limit"));

        let load_variable = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &OldMachineTerm::var(Variable(1 << 40)),
                &OldMachineTerm::constant(0),
            ),
            true,
        );
        assert!(
            !source_backed_requirement_is_supported(&load_variable, Some(0), true, None).unwrap()
        );

        let supported = (0..1024).fold(leaf.clone(), |body, _| Proposition::Not(Box::new(body)));
        let error = crate::instrumentation::with_deadline(std::time::Duration::ZERO, || {
            source_backed_requirement_is_supported(&supported, Some(0), true, None)
        })
        .expect_err("an expired capability deadline must remain an error");
        assert!(error.message().contains("budget exhausted"));
    }

    #[test]
    fn static_load_capability_requires_registered_origin_epoch() {
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("static:test:values#static0", 16),
        );
        let pointer = Address::new(
            crate::kernel::AddressBase::Concrete("static:test:values#static0".into()),
            AddressOffset::constant(0),
        );
        // The named form has to be the same read as the spelled `MemoryLoad`
        // alternative below: its kind, and the width that term's naming
        // walks with.
        let variable = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            crate::kernel::load_term_access_width_at(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &pointer,
                crate::kernel::LoadKind::Int32,
            ),
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelTermImport, KernelTermNode, MachineBinaryOp,
            PureFunctionArgument, SharedPureApplication, StoredConditionTerm,
        };
        let application = SharedPureApplication::intern(
            "static_load_argument".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(
                OldMachineTerm::var(variable),
            ))],
        );
        let call = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
        let KernelTermNode::Call { arguments, .. } = call.node() else {
            unreachable!()
        };
        let format = MachineIntegerType::Int32;
        let sum = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [arguments[0].clone(), KernelTerm::int32_literal(1)],
        );
        let root = KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::Equal,
            [sum, KernelTerm::int32_literal(0)],
        );
        let proposition =
            Proposition::condition_is(StoredConditionTerm::from_root(root.clone()).unwrap(), true);
        let exports = KernelTermExport::machine_export_count();
        let source_memory_state = crate::kernel::MemoryStateIdentity::of(memory.memory());
        assert!(
            source_backed_requirement_is_supported(
                &proposition,
                Some(0),
                false,
                Some(source_memory_state),
            )
            .unwrap()
        );

        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let memory_load = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &OldMachineTerm::read_named(
                    crate::kernel::ProgramPoint::at(&memory),
                    Box::new(pointer.clone()),
                    crate::kernel::LoadKind::Int32,
                ),
                &OldMachineTerm::constant(0),
            ),
            true,
        );
        assert!(
            source_backed_requirement_is_supported(
                &memory_load,
                Some(0),
                false,
                Some(source_memory_state),
            )
            .unwrap()
        );

        let dynamic_pointer = Address::new(
            crate::kernel::AddressBase::Concrete("heap:test".into()),
            AddressOffset::constant(0),
        );
        let dynamic_variable = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &dynamic_pointer,
            crate::kernel::LoadKind::Int32,
            crate::kernel::load_term_access_width_at(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &dynamic_pointer,
                crate::kernel::LoadKind::Int32,
            ),
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        );
        let dynamic_load = Proposition::condition_is(
            raw_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                &OldMachineTerm::var(dynamic_variable),
                &OldMachineTerm::constant(0),
            ),
            true,
        );
        assert!(
            !source_backed_requirement_is_supported(
                &dynamic_load,
                Some(0),
                false,
                Some(source_memory_state),
            )
            .unwrap()
        );

        // A freshly allocated, structurally equal memory is a different epoch.
        // Its contents and block spelling must not make an old registered load
        // eligible for a retry at the wrong frontier. (A derivation would hand
        // back the arena's canonical storage, so build the roots directly.)
        let other = memory.memory().with_fresh_storage_roots();
        let other_memory_state = crate::kernel::MemoryStateIdentity::of(&other);
        assert_ne!(source_memory_state, other_memory_state);
        assert!(
            !source_backed_requirement_is_supported(
                &proposition,
                Some(0),
                false,
                Some(other_memory_state),
            )
            .unwrap(),
            "a load registered in the old epoch must not cross an equal-content state"
        );
    }

    #[test]
    fn quantified_external_range_capability_is_frontier_exact() {
        let memory = crate::kernel::SymbolicMemory::new();
        let pointer = Address::new(
            crate::kernel::AddressBase::ExternalArgument,
            AddressOffset::constant(0),
        );
        let range = Proposition::MemoryLoadable {
            point: Default::default(),
            memory: crate::kernel::SymbolicMemory::new(),
            base: pointer,
            bytes: (OldMachineTerm::constant(1)).into(),
            wide: false,
        };
        let quantified = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(3_100_000),
            Sort::ProgramInt32,
            Proposition::Implies(
                Box::new(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(true),
                    true,
                )),
                Box::new(range.clone()),
            ),
        );
        assert!(
            source_backed_requirement_is_supported(&quantified, Some(0), false, None,).unwrap()
        );
        assert!(!source_backed_requirement_is_supported(&range, Some(0), false, None,).unwrap());

        let successor_overflows = |variable| {
            crate::kernel::StoredConditionTerm::signed_add_overflows(
                OldMachineTerm::var(variable),
                OldMachineTerm::constant(1),
            )
        };
        let guarded = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::condition_is(
                    successor_overflows(Variable(3_100_001)),
                    false,
                )),
                Box::new(quantified.clone()),
            ),
        );
        assert!(
            source_backed_requirement_is_supported(&guarded, Some(0), false, None,).unwrap(),
            "a checked successor guard belongs to the quantified external-range capability"
        );

        let existential_range = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            quantified.clone(),
        );
        assert!(
            source_backed_requirement_is_supported(&existential_range, Some(0), false, None,)
                .unwrap(),
            "an existential wrapper around the exact byte range remains supported"
        );

        let unsupported_polarity = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::condition_is(
                    successor_overflows(Variable(3_100_001)),
                    true,
                )),
                Box::new(quantified.clone()),
            ),
        );
        assert!(
            !source_backed_requirement_is_supported(&unsupported_polarity, Some(0), false, None,)
                .unwrap(),
            "an overflow condition rather than a definedness guard remains unsupported"
        );

        let load_variable_guard = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            *Box::new(Proposition::And(
                Box::new(Proposition::condition_is(
                    successor_overflows(Variable(1 << 40)),
                    false,
                )),
                Box::new(quantified.clone()),
            )),
        );
        assert!(
            !source_backed_requirement_is_supported(&load_variable_guard, Some(0), false, None,)
                .unwrap(),
            "a guarded external range must not admit an unregistered load variable"
        );

        let guarded_body = match &guarded {
            Proposition::Exists { body, .. } => body.clone(),
            _ => unreachable!(),
        };
        let wrong_width = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt64,
            *guarded_body.clone(),
        );
        assert!(
            !source_backed_requirement_is_supported(&wrong_width, Some(0), false, None,).unwrap()
        );

        let mut wide_range = quantified.clone();
        if let Proposition::ForAll { body, .. } = &mut wide_range
            && let Proposition::Implies(_, consequent) = body.as_mut()
            && let Proposition::MemoryLoadable { bytes, .. } = consequent.as_mut()
        {
            *bytes = OldMachineTerm::constant(2).into();
        }
        let wide_guarded = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::condition_is(
                    successor_overflows(Variable(3_100_001)),
                    false,
                )),
                Box::new(wide_range),
            ),
        );
        assert!(
            !source_backed_requirement_is_supported(&wide_guarded, Some(0), false, None,).unwrap()
        );

        let mut unregistered_range = quantified.clone();
        if let Proposition::ForAll { body, .. } = &mut unregistered_range
            && let Proposition::Implies(_, consequent) = body.as_mut()
            && let Proposition::MemoryLoadable { base, .. } = consequent.as_mut()
        {
            base.set_offset(AddressOffset::scaled_int32_node(
                OldMachineTerm::var(Variable(1 << 40)),
                1,
            ));
        }
        let unregistered_guarded = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::condition_is(
                    successor_overflows(Variable(3_100_001)),
                    false,
                )),
                Box::new(unregistered_range),
            ),
        );
        assert!(
            !source_backed_requirement_is_supported(&unregistered_guarded, Some(0), false, None,)
                .unwrap()
        );

        let nested_guarded = crate::kernel::quantifiers::test_exists(
            "len".to_string(),
            Variable(3_100_001),
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::condition_is(
                    successor_overflows(Variable(3_100_001)),
                    false,
                )),
                Box::new(Proposition::And(
                    Box::new(quantified.clone()),
                    Box::new(Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::constant(true),
                        true,
                    )),
                )),
            ),
        );
        assert!(
            !source_backed_requirement_is_supported(&nested_guarded, Some(0), false, None,)
                .unwrap()
        );

        let site = std::sync::Arc::new(crate::kernel::CallRequirementSite::for_requirement(
            "need_cells",
            "need_cells",
            0,
            &[],
            &memory,
        ));
        let source = std::sync::Arc::new(crate::kernel::CallRequirementSource::new(
            site,
            0,
            Some(0),
            false,
            None,
        ));
        let obligation =
            ProofObligation::verification_condition(guarded).with_call_requirement_site(source);
        assert!(source_backed_requirement_should_intercept(&obligation, &memory).unwrap());
        let different_epoch = memory.clone().with_block("local:later", 4);
        assert!(
            !source_backed_requirement_should_intercept(&obligation, &different_epoch,).unwrap()
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/surface/proof/execution_planning/context/tests.rs");
    }
}

#[cfg(test)]
mod boolean_guard_tests {
    use super::*;

    #[test]
    fn boolean_cast_guards_retain_the_underlying_source_predicate() {
        for condition in [
            crate::kernel::program_expression::greater_than(
                crate::kernel::program_expression::variable("n"),
                crate::kernel::program_expression::int32_literal(0),
            ),
            crate::kernel::program_expression::variable("n"),
        ] {
            let converted =
                crate::kernel::program_expression::cast(condition.clone(), ProgramType::Bool);
            assert_eq!(
                surface_program_condition(&converted, &ExecutionState::new(), None).unwrap(),
                surface_program_condition(&condition, &ExecutionState::new(), None).unwrap()
            );
            let nested = crate::kernel::program_expression::cast(converted, ProgramType::Bool);
            assert_eq!(
                surface_program_condition(&nested, &ExecutionState::new(), None).unwrap(),
                surface_program_condition(&condition, &ExecutionState::new(), None).unwrap()
            );
        }
    }
}
