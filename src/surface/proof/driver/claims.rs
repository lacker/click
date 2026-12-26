use super::driver::branching::{
    ArmResult, ExecutionContinuation, RestorationStack, ReturnBlock, ReturnPath, ScopeExit,
    Selected, SelectedGoal, SelectedOperations, Selection, SequenceStack, interpret_arms,
};
use super::proof_object::{ProofCheckpoint, ReturnEdge};
use super::smart_closures::{ReturnInterface, ReturnJoinFacts};
use super::*;
#[cfg(test)]
use crate::kernel::{CompareRelation, MachineIntegerType};
use crate::surface::proof_certificate::{CertificateError, CertificatePathSegment};
use std::sync::Arc;

/// The parent proof operation, before registration or termination planning.
/// Omitted proofs have already run through the same ordinary child scopes.
pub(in crate::surface) fn finish_contract_body_root(
    function: &FunctionBlock,
    theorems: &[VerifiedProgramTheorem],
) -> Result<Arc<crate::kernel::ContractBodyProof>, ClickError> {
    let entry = theorems
        .iter()
        .find_map(|theorem| theorem.entry_context.as_ref())
        .ok_or_else(|| {
            ClickError::new(format!(
                "function proof for `{}` did not retain its contract root",
                function.signature().name()
            ))
        })?;
    let root = entry.completion.as_ref().ok_or_else(|| {
        ClickError::new(format!(
            "ordinary function proof for `{}` lost its contract root",
            function.signature().name()
        ))
    })?;
    root.finish().map_err(|goal| {
        let missing = match goal {
            crate::kernel::ContractCompletionGoal::Boundary { case } => {
                format!("closing obligations for entry case {case}")
            }
            crate::kernel::ContractCompletionGoal::RecursiveDescent { case } => {
                format!("recursive descent for entry case {case}")
            }
            crate::kernel::ContractCompletionGoal::Claim { case, key } => format!(
                "{} in entry case {case}",
                crate::surface::diagnostics::describe_unverified_contract_claims(function, &[key])
            ),
        };
        ClickError::new(format!(
            "contract proof for `{}` still owes {missing}",
            function.signature().name()
        ))
        .at_declaration(function.signature().name())
    })
}

/// Input retained across ordinary closing steps. Return rewrites are resolved
/// once before the first step, and the same path identity reaches registration.
struct ContractClosingInput {
    path: crate::kernel::SymbolicExecutionPath,
    specification: Arc<crate::kernel::PublishedFunctionOutcome>,
}

// Entry runs before the proof starts. Preserve typed refusals from the
// producers above it and report an unexplained setup failure as a Click defect.
fn classify_contract_entry_error(error: ClickError) -> ClickError {
    if error.kind() == ClickErrorKind::Proof && error.proof_refusal().is_none() {
        error.with_kind(ClickErrorKind::Internal)
    } else {
        error
    }
}

fn contract_closing_input(
    root: Option<&Proof<'_>>,
    execution: &CheckedFunctionExecution,
    path_index: usize,
    has_return_resource_rewrite: bool,
    post_return_facts: &[(usize, PureFactStore)],
) -> Result<ContractClosingInput, ClickError> {
    let returned = if has_return_resource_rewrite {
        let root = root.ok_or_else(|| {
            ClickError::new("return instance fold lost its outcome proof")
                .with_kind(ClickErrorKind::Internal)
        })?;
        let core = &root
            .execution()
            .ok_or_else(|| {
                ClickError::new("return instance fold lost its checked execution")
                    .with_kind(ClickErrorKind::Internal)
            })?
            .core;
        Some(core.checked_return_path(path_index).map_err(|refusal| {
            let message = format!("could not certify return instance fold: {}", refusal.reason);
            match refusal.unjustified_fact {
                Some(fact) => unjustified_return_fact_error(
                    root,
                    post_return_facts,
                    &fact,
                    &message,
                    path_index,
                ),
                None => ClickError::new(message),
            }
        })?)
    } else {
        None
    };
    let path = match &returned {
        Some(returned) => returned.path(),
        None => execution.paths().get(path_index).ok_or_else(|| {
            ClickError::new("return instance fold changed execution path coverage")
                .with_kind(ClickErrorKind::Internal)
        })?,
    }
    .clone();
    let specification = returned.as_ref().map_or_else(
        || execution.published_outcome(path_index).clone(),
        |returned| returned.publication().clone(),
    );
    Ok(ContractClosingInput {
        path,
        specification,
    })
}

#[derive(Clone, Copy)]
enum ClosingProofMode {
    Explicit,
    Implicit,
}

fn prove_next_contract_closing_goal<'a>(
    outcome_proof: &mut Option<Proof<'a>>,
    input: &mut Option<ContractClosingInput>,
    execution: &CheckedFunctionExecution,
    path_index: usize,
    has_return_resource_rewrite: bool,
    post_return_facts: &[(usize, PureFactStore)],
    mode: ClosingProofMode,
) -> Result<bool, ClickError> {
    let Some(root) = outcome_proof.as_ref() else {
        return Ok(false);
    };
    let Some(crate::kernel::proof::OutcomeGoal::Closing(kind)) = root.first_open_outcome_goal()?
    else {
        return Ok(false);
    };
    let _origin = matches!(mode, ClosingProofMode::Implicit)
        .then(|| crate::surface::proof_trace::TraceOrigin::enter_implicit("contract closing"));
    if input.is_none() {
        *input = Some(contract_closing_input(
            Some(root),
            execution,
            path_index,
            has_return_resource_rewrite,
            post_return_facts,
        )?);
    }
    let input = input.as_ref().expect("prepared closing input");
    let proved = root.prove_contract_closing_goal(kind, execution, &input.path, &input.specification)
        .map_err(|error| match mode {
            _ if error.kind() == ClickErrorKind::Internal
                || error.proof_refusal() == Some(crate::surface::ProofRefusal::IncompleteProof) => error,
            ClosingProofMode::Explicit => error.with_context(format!("this tactic could not prove the {} obligation while closing the contract", kind.description())),
            ClosingProofMode::Implicit => error.with_context(format!("contract finalization could not prove the {} obligation; establish the required facts and resources before closing", kind.description())),
        })?;
    check_verification_deadline()?;
    *outcome_proof = Some(proved);
    Ok(true)
}

#[cfg(test)]
thread_local! {
    static FLAT_PROOF_UNITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(in crate::surface) fn count_flat_proof_units<R>(operation: impl FnOnce() -> R) -> (R, usize) {
    let before = FLAT_PROOF_UNITS.with(std::cell::Cell::get);
    let result = operation();
    let after = FLAT_PROOF_UNITS.with(std::cell::Cell::get);
    (result, after - before)
}

pub(in crate::surface) struct ClaimProofResult {
    pub(in crate::surface) theorems: Vec<VerifiedProgramTheorem>,
}

#[derive(Clone, Default)]
struct ReturnFrame {
    depth: usize,
    scope: Option<LexicalScope>,
}

type ReturnSequence<'a> = SequenceStack<
    'a,
    DeferredPostExecutionTactic,
    ReturnFrame,
    Selected<ReturnBoundary<'a>>,
    Box<ReturnRestoration>,
>;

struct ReturnRestoration {
    scope: ReturnScopeEvidence,
    choice: usize,
}

enum ReturnScopeAction {
    None,
    Enter(ReturnFrame),
    Exit(ScopeExit<Box<ReturnRestoration>>),
}

struct ReturnBoundary<'a> {
    choice: usize,
    locals: ArmLocals<'a>,
}

enum ArmLocals<'a> {
    Proposition {
        bindings_before_arm: usize,
    },
    Match {
        outer_scope: LexicalScope,
        source_index: usize,
        assertions: Option<&'a [ProofAssertion]>,
    },
}

/// The end of the written block containing each deferred binding, using the same
/// source positions as the deferred program. Nested proposition proofs
/// are checked separately and use their own locals.
fn deferred_binding_scope_ends(tactics: &[ProofTactic]) -> BTreeMap<usize, usize> {
    fn visit(
        tactics: &[ProofTactic],
        position: &mut usize,
        ends: &mut BTreeMap<usize, usize>,
        outermost: bool,
    ) {
        let mut bindings = Vec::new();
        for tactic in tactics {
            if matches!(tactic, ProofTactic::Synthetic(_)) {
                continue;
            }
            if deferred_value_binders(tactic).next().is_some() {
                bindings.push(*position);
            }
            *position += 1;
            if matches!(
                tactic,
                ProofTactic::Open(_)
                    | ProofTactic::If(_)
                    | ProofTactic::Cases(_)
                    | ProofTactic::Branch(_)
                    | ProofTactic::SwitchBranch(_)
                    | ProofTactic::CallOutcomes(_)
                    | ProofTactic::Match(_)
                    | ProofTactic::Loop(_)
            ) {
                for child in tactic.children() {
                    match child {
                        TacticChild::Continuing(ChildProof::Script(body)) => {
                            visit(body, position, ends, false);
                        }
                        TacticChild::Continuing(ChildProof::Source(SourceProof::Script(body))) => {
                            visit(body, position, ends, false);
                        }
                        TacticChild::Continuing(ChildProof::Source(SourceProof::Tactic(_))) => {
                            *position += 1;
                        }
                        _ => {}
                    }
                }
            }
        }
        let end = if outermost { usize::MAX } else { *position };
        ends.extend(bindings.into_iter().map(|start| (start, end)));
    }

    let mut ends = BTreeMap::new();
    visit(tactics, &mut 0, &mut ends, true);
    ends
}

/// Source scopes contain the lexical snapshots recorded during execution.
/// Value binders checked during finalization survive until their source block ends.
#[derive(Default)]
struct DeferredOutcomeLocals {
    source: Option<LexicalScope>,
    bindings: LexicalScope,
    ends: BTreeMap<usize, Vec<String>>,
    checked_bindings: usize,
}

impl DeferredOutcomeLocals {
    fn record_leaf(
        &mut self,
        before: &Proof<'_>,
        after: &Proof<'_>,
        tactic: &ProofTactic,
        source_index: usize,
        binding_ends: &std::cell::OnceCell<BTreeMap<usize, usize>>,
        certificate_tactics: &[ProofTactic],
    ) {
        let mut names = deferred_value_binders(tactic).peekable();
        if names.peek().is_some() {
            let end = binding_ends
                .get_or_init(|| deferred_binding_scope_ends(certificate_tactics))
                .get(&source_index)
                .copied()
                .unwrap_or(usize::MAX);
            self.record(before, after, names, end);
        }
    }

    fn enter<'a>(
        &mut self,
        proof: &mut Option<Proof<'a>>,
        source_index: usize,
        scope: Option<&LexicalScope>,
    ) {
        let Some(root) = proof.as_ref() else { return };
        let mut expired = Vec::new();
        if source_index < SYNTHETIC_SOURCE_INDEX_BASE {
            while self
                .ends
                .first_key_value()
                .is_some_and(|(end, _)| *end <= source_index)
            {
                let (_, names) = self.ends.pop_first().expect("scope end was just inspected");
                for name in &names {
                    self.bindings.values.remove(name);
                    self.bindings.integers.remove(name);
                    self.bindings.algebraics.remove(name);
                }
                expired.extend(names);
            }
        }
        if self.ends.is_empty() && expired.is_empty() {
            if let Some(scope) = scope {
                *proof = Some(root.with_lexical_scope(scope.clone()));
            }
        } else {
            *proof = Some(root.update_deferred_outcome_locals(
                self.source.as_ref(),
                scope,
                &self.bindings,
                &expired,
            ));
        }
        if let Some(scope) = scope {
            self.source = Some(scope.clone());
        }
    }

    fn record<'names>(
        &mut self,
        before: &Proof<'_>,
        after: &Proof<'_>,
        names: impl Iterator<Item = &'names String>,
        end: usize,
    ) {
        if self.source.is_none() {
            self.source = Some(before.lexical_scope());
        }
        let ending = self.ends.entry(end).or_default();
        for name in names {
            if let Some(value) = after.local_binding(name) {
                self.bindings.values.insert(name.clone(), value.clone());
            }
            if let Some(value) = after.local_integer_values().get(name) {
                self.bindings.integers.insert(name.clone(), value.clone());
            }
            if let Some(value) = after.local_algebraic_values().get(name) {
                self.bindings.algebraics.insert(name.clone(), value.clone());
            }
            ending.push(name.clone());
        }
        self.checked_bindings += 1;
    }
}

/// A local arm produces one inline certificate. Its resource state was
/// opened inside the enclosing outcome, so it has no preselected routes.
pub(in crate::surface::proof) fn check_return_step<'a>(
    arm: Proof<'a>,
    tactic: &PostExecutionTactic,
    tactic_index: usize,
    source_index: usize,
    prepared: Option<&super::proof_object::PreparedReturnHave>,
) -> Result<Proof<'a>, ClickError> {
    Ok(match tactic {
        PostExecutionTactic::Leaf(ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT)) => arm,
        PostExecutionTactic::Leaf(ProofTactic::Close) => {
            arm.check_return_arm_contradiction()?;
            arm
        }
        PostExecutionTactic::Leaf(tactic) => arm.driver().apply_step_at(
            SourceContext::PostExecution
                .leaf_step(tactic)
                .ok_or_else(|| {
                    arm.step_error("expected an outcome operation in a rejoining arm")
                })?,
            source_index,
        )?,
        PostExecutionTactic::ResourceStepProved(ProofTactic::StepProved {
            step: resource_step,
            proof,
        }) => super::checked_drivers::apply_source_step_proofs(
            &arm,
            resource_step,
            proof,
            tactic_index,
        )?,
        PostExecutionTactic::Have(have) => {
            if let Some(checked) = prepared {
                return checked.publish(arm);
            }
            let scope = arm.driver().open_source_have(have)?;

            super::checked_drivers::solve_nested_have(scope, have, &mut None)?
                .ok_or_else(|| arm.step_error("return arm could not prove its `have`"))?
                .join()?
        }
        PostExecutionTactic::Apply(application) => {
            super::checked_drivers::apply_written_theorem(&arm, application)?
        }
        _ => return Err(arm.step_error("unsupported operation in a rejoining return arm")),
    })
}

/// The source lowerer represents wide cases as a synthetic left spine.
/// Only those synthetic splits belong to the same written block.
fn written_return_arms(disjunction: bool, arms: [&DeferredArm; 2]) -> Vec<&DeferredArm> {
    // A wide cases is lowered as ((A or B) or C). Check coverage once
    // and restore each written arm against the same incoming outcome.
    let [mut first, last] = arms;
    let mut written = vec![last];
    while disjunction
        && let [step] = first.as_slice()
        && step.source_index >= SYNTHETIC_CASES_SOURCE_INDEX_BASE
        && let PostExecutionTactic::If {
            disjunction: true,
            then_tactics,
            else_tactics,
            ..
        } = &step.tactic
    {
        written.push(else_tactics);
        first = then_tactics;
    }
    written.push(first);
    written.reverse();
    written
}

/// Keep proposition steps in the selected arm's own goal scope. A resource
/// operation still belongs to the outcome cursor and is left there.
fn return_arm_source_step(step: &DeferredPostExecutionTactic) -> Option<ProofTactic> {
    match &step.tactic {
        PostExecutionTactic::Leaf(tactic)
            if SourceContext::PureGoal.leaf_step(tactic).is_some()
                || matches!(tactic, ProofTactic::Close | ProofTactic::IntroBlock { .. }) =>
        {
            Some(tactic.clone())
        }
        PostExecutionTactic::Apply(application) => {
            Some(ProofTactic::ApplyTheorem(application.clone()))
        }
        PostExecutionTactic::Have(have) => Some(ProofTactic::Have(have.clone())),
        PostExecutionTactic::Both(tactic) => Some(tactic.clone()),
        PostExecutionTactic::Deduce(deduce) => Some(ProofTactic::Deduce(deduce.clone())),
        PostExecutionTactic::Solve => Some(ProofTactic::Solve),
        _ => None,
    }
}

type ReturnCursor<'r> = ReturnPath<'r, ReturnEvidence>;

#[derive(Default)]
struct ReturnEvidence {
    body: Vec<ProofStep>,
    choices: Vec<SurfacePathChoice>,
}

impl ReturnEvidence {
    fn end_scope(&mut self, slot: usize, keep_scope: bool) {
        self.choices[slot].scope_end = Some(SurfaceScopeEnd {
            step_offset: self.body.len(),
            nested_choices: self.choices.len() - slot - 1,
            keep_scope,
            exit: ScopeCompletion::Rejoin,
        });
    }
}

/// Checked arm state just before entering a nested split. A child that
/// takes a private exit inherits precisely the prefix it passed through.
#[derive(Clone, Default)]
pub(in crate::surface::proof) struct ReturnPrefix<'a> {
    pub(in crate::surface::proof) opened:
        crate::persistent::PersistentMap<usize, ReturnScopeEvidence>,
    pub(in crate::surface::proof) joins:
        crate::persistent::PersistentMap<usize, Arc<CheckedReturnJoin>>,
    pub(in crate::surface::proof) end: Option<Proof<'a>>,
    pub(in crate::surface::proof) steps:
        crate::persistent::PersistentMap<usize, Arc<super::proof_object::ReturnStepEvidence>>,
}

#[cfg(test)]
thread_local! {
    pub(in crate::surface::proof) static RETURN_PARTITIONS_REUSED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Checked evidence indexed by source occurrence within a single outcome.
#[derive(Default)]
pub(in crate::surface::proof) struct ReturnCoverage {
    // A selected arm can still need a local transfer, even with one path.
    pub(in crate::surface::proof) finishes_interface: bool,
    pub(in crate::surface::proof) haves: BTreeMap<usize, super::proof_object::PreparedReturnHave>,
    pub(in crate::surface::proof) steps:
        BTreeMap<usize, Arc<super::proof_object::PreparedReturnStep>>,
    // A scope's entry and restoration have the same source occurrence.
    pub(in crate::surface::proof) restorations:
        BTreeMap<usize, Arc<super::proof_object::PreparedReturnStep>>,
    pub(in crate::surface::proof) nested: BTreeMap<usize, Vec<(bool, Vec<ReturnEdge>)>>,
    pub(in crate::surface::proof) disjunctions:
        BTreeMap<usize, Arc<(Proposition, ProofCertificate)>>,
    pub(in crate::surface::proof) partitions:
        BTreeMap<usize, Arc<crate::kernel::proof::CheckedProofCasePartition>>,
    pub(in crate::surface::proof) matches: BTreeMap<usize, super::proof_object::OutcomeMatchCases>,
}

/// Selected and shared arms dispatch the same source operations. A
/// nested private path can inherit a shared prefix, in which case the
/// outcome cursor publishes its evidence instead of running it again.
fn check_return_interface_step<'a>(
    state: &Proof<'a>,
    active: &mut Option<ReturnInterface<'a>>,
    goal: impl FnOnce() -> SyntaxProposition,
    step: &DeferredPostExecutionTactic,
    prefix: Option<&mut ReturnPrefix<'a>>,
    capture: Option<&mut ExpansionCapture>,
) -> Result<bool, ClickError> {
    let Some(tactic) = return_arm_source_step(step) else {
        return Ok(false);
    };
    if prefix.is_none() && state.has_checked_sequence_step(step.source_index) {
        return Ok(false);
    }
    let active = match active {
        Some(active) => active,
        None => active.insert(ReturnInterface::open(state, goal())?),
    };
    // An interface can consume a step before the ordinary post-return
    // cursor sees it. Keep the checked delta at that source occurrence.
    let capture = capture.filter(|c| c.selects(&c.site, step.source_index));
    let marker = (prefix.is_some() || capture.is_some()).then(|| active.current().checkpoint());
    active.step(&tactic, step.source_index)?;
    if let Some(marker) = marker {
        let checked = active.current().certificate_since(&marker)?;
        if let Some(capture) = capture {
            let site = capture.site.clone();
            record_proof_site_tactic_expansion(
                Some(capture),
                &site,
                step.source_index,
                &checked.to_proof_tactics(),
            );
        }
        if let Some(prefix) = prefix {
            prefix.steps.insert(
                step.source_index,
                super::proof_object::ReturnStepEvidence::new(active.current(), checked),
            );
        }
    }
    Ok(true)
}

#[derive(Default)]
pub(in crate::surface::proof) struct ReturnChecks<'a> {
    pub(in crate::surface::proof) applied_tactics: std::collections::BTreeSet<String>,
    pub(in crate::surface::proof) prefixes: BTreeMap<ReturnEdge, ReturnPrefix<'a>>,
    pub(in crate::surface::proof) resolved: crate::persistent::PersistentSet<usize>,
}

/// The interface belongs to the split that introduced it. A nested
/// `finish` owes the same resource state and facts as any other proof
/// arriving at that split's join.
#[derive(Clone, Copy)]
struct ReturnGoal<'r, 'a> {
    root: &'r Proof<'a>,
    name: &'r str,
    assertions: Option<&'r [ProofAssertion]>,
    case: Option<&'r SyntaxProposition>,
    fact: Option<&'r SyntaxProposition>,
}

impl<'a> ReturnGoal<'_, 'a> {
    fn error(self, error: ClickError) -> ClickError {
        match self.fact {
            Some(goal) => error.with_context(format!(
                "`{} ensuring` did not establish fact `{}`",
                self.name,
                crate::surface::printing::source_click_proposition(goal)
            )),
            None => error,
        }
    }

    fn collect(
        self,
        mut end: Proof<'a>,
        into: &mut Option<ReturnJoinFacts>,
    ) -> Result<(), ClickError> {
        end.check_return_restoration(self.root, self.name)?;
        if let Some(assertions) = self.assertions
            && let Some(PostExecutionTactic::Ensuring(resources)) =
                super::checked_drivers::return_interface_resource_check(assertions)
        {
            end =
                end.check_named_sole_arm_interface(&format!("{} ensuring", self.name), &resources)?;
        }
        into.get_or_insert_with(ReturnJoinFacts::default)
            .include_with_case(self.root, &end, self.case)
    }
}

/// Completed paths bypass the inner continuation. Their facts contribute
/// only when the owning interface collects all of its incoming paths.
struct ReturnTarget<'r, 'a> {
    goal: ReturnGoal<'r, 'a>,
    completed: &'r mut Option<ReturnJoinFacts>,
    scopes: Option<RestorationStack<(Arc<OpenTarget>, OpenResourceRestoration)>>,
}

impl<'a> ReturnTarget<'_, 'a> {
    fn reborrow(&mut self) -> ReturnTarget<'_, 'a> {
        ReturnTarget {
            goal: self.goal,
            completed: self.completed,
            scopes: self.scopes.clone(),
        }
    }
}

struct ReturnRouting<'r, 'a> {
    target: Option<ReturnTarget<'r, 'a>>,
    inherited: &'r ReturnPrefix<'a>,
    coverage: &'r ReturnCoverage,
    checks: &'r mut ReturnChecks<'a>,
}

/// Each arm inherits the evidence checked before its fork.
fn interpret_return_arm<'a>(
    root: &Proof<'a>,
    arm: Proof<'a>,
    steps: &[DeferredPostExecutionTactic],
    name: &str,
    assertions: Option<&[ProofAssertion]>,
    case: Option<&SyntaxProposition>,
    paths: &mut [&mut ReturnCursor<'_>],
    routing: ReturnRouting<'_, 'a>,
) -> Result<ArmResult<ReturnJoinFacts, bool>, ClickError> {
    let ReturnRouting {
        mut target,
        inherited,
        coverage,
        checks,
    } = routing;
    let block = ReturnBlock::new(paths);
    let mut binds_locals = false;
    let interface = assertions
        .filter(|items| {
            block.joining() && items.iter().any(|a| matches!(a, ProofAssertion::Fact(_)))
        })
        .map(super::checked_drivers::return_interface_facts);
    let own = ReturnGoal {
        root,
        name,
        assertions,
        case,
        fact: interface.as_ref(),
    };
    let enclosing = target.as_ref().map(|target| target.goal);
    let goal_at = |finishing: bool| {
        if finishing {
            enclosing.expect("checked enclosing interface")
        } else {
            own
        }
    };
    let mut completed = None;
    let mut scopes = Vec::new();
    let mut restorations = target.as_ref().and_then(|target| target.scopes.clone());
    let sequence = block.interpret(
        root,
        (arm, inherited.clone(), false),
        steps,
        |(state, prefix, finishing), active: &mut Option<ReturnInterface<'a>>, child| {
            if let PostExecutionTactic::Leaf(tactic) = &child.tactic {
                binds_locals |= deferred_value_binders(tactic).next().is_some();
                if matches!(tactic, ProofTactic::Finish) {
                    binds_locals = true;
                    return Ok(false);
                }
            }
            if coverage.steps.contains_key(&child.source_index)
                || coverage.haves.contains_key(&child.source_index)
            {
                return Ok(false);
            }
            let current = goal_at(*finishing);
            let Some(goal) = current.fact else {
                return Ok(false);
            };
            if active.is_none() && state.facts().holds_false() {
                return Ok(false);
            }
            check_return_interface_step(state, active, || goal.clone(), child, Some(prefix), None)
                .map_err(|error| current.error(error))
        },
        |(mut state, mut prefix, finishing), active, child, paths| {
            let current = goal_at(finishing);
            let joining = child.is_none();
            let active = match (active, current.fact) {
                (None, Some(goal)) if joining && !state.facts().holds_false() => Some(
                    ReturnInterface::open(&state, goal.clone())
                        .map_err(|error| current.error(error))?,
                ),
                (active, _) => active,
            };
            if let Some(active) = active {
                let (next, certificate) = active
                    .resume(joining)
                    .map_err(|error| current.error(error))?;
                state = next;
                for path in paths.iter_mut() {
                    path.evidence.body.extend_from_slice(certificate.steps());
                }
            }
            let Some(child) = child else {
                if finishing && !state.facts().holds_false() {
                    let target = target.as_mut().expect("checked enclosing interface");
                    if let Some(scopes) = &target.scopes {
                        state = scopes.depart(state, |state, (resource, restoration)| {
                            let (end, tail) = state.close_return_scope(resource, restoration)?;
                            if let Some(tail) = tail {
                                for path in paths.iter_mut() {
                                    path.evidence.body.extend_from_slice(tail.steps());
                                }
                            }
                            Ok::<_, ClickError>(end)
                        })?;
                    }
                    target.goal.collect(state.clone(), target.completed)?;
                    return Ok(ArmResult::continuing((state, prefix, finishing), ()).finish());
                }
                return Ok(ArmResult::continuing((state, prefix, finishing), ()));
            };
            let state = state.at_source_tactic(child.source_index);
            if matches!(child.tactic, PostExecutionTactic::Leaf(ProofTactic::Finish)) {
                if finishing || target.is_none() {
                    return Err(state.step_error("`finish()` requires a joining arm"));
                }
                for path in paths.iter_mut() {
                    path.evidence.body.push(ProofStep::Finish);
                }
                return Ok(ArmResult::continuing((state, prefix, true), ()));
            }
            if let PostExecutionTactic::Open {
                resource,
                body: Some(_),
                ..
            } = &child.tactic
            {
                let (opened, restoration) = match coverage.steps.get(&child.source_index) {
                    Some(checked) => (
                        checked.resume(state.clone(), child)?.0,
                        checked.restoration(),
                    ),
                    None => state.open_outcome_resource_scope(resource)?,
                };
                let mut slots = Vec::with_capacity(paths.len());
                for path in paths.iter_mut() {
                    slots.push(path.evidence.choices.len());
                    path.evidence.choices.push(SurfacePathChoice {
                        occurrence: child.source_index,
                        selector: SurfacePathSelector::Open(Arc::clone(resource)),
                        value: true,
                        tactic_offset: path.evidence.body.len(),
                        scope_end: None,
                    });
                }
                let opened_scopes = RestorationStack::enter(
                    restorations.as_ref(),
                    (Arc::clone(resource), restoration.clone()),
                );
                scopes.push((
                    state.lexical_scope(),
                    restoration.clone(),
                    slots,
                    restorations.replace(opened_scopes),
                ));
                prefix.opened.insert(
                    child.source_index,
                    ReturnScopeEvidence {
                        restoration,
                        closed: None,
                    },
                );
                return Ok(ArmResult::continuing((opened, prefix, finishing), ()));
            }
            if let PostExecutionTactic::CloseOpen {
                resource,
                restoration: None,
                ..
            } = &child.tactic
            {
                let (locals, restoration, slots, parent) =
                    scopes.pop().expect("entered return scope");
                restorations = parent;
                let (closed, tail) = match coverage.restorations.get(&child.source_index) {
                    Some(checked) => {
                        let (closed, tail) = checked.resume(state, child)?;
                        (closed, Some(tail))
                    }
                    None => state.close_return_scope(resource, &restoration)?,
                };
                prefix.opened.insert(
                    child.source_index,
                    ReturnScopeEvidence {
                        restoration,
                        closed: Some(Arc::new(tail.clone().unwrap_or_else(|| {
                            ProofCertificate::from_validated_steps(Vec::new())
                        }))),
                    },
                );
                for (path, slot) in paths.iter_mut().zip(slots) {
                    if let Some(tail) = &tail {
                        path.evidence.body.extend_from_slice(tail.steps());
                    }
                    path.evidence.end_scope(slot, false);
                }
                return Ok(ArmResult::continuing(
                    (closed.with_lexical_scope(locals), prefix, finishing),
                    (),
                ));
            }
            if matches!(
                child.tactic,
                PostExecutionTactic::If { .. } | PostExecutionTactic::Match { .. }
            ) {
                let nested = if !finishing && own.assertions.is_some() {
                    Some(ReturnTarget {
                        goal: own,
                        completed: &mut completed,
                        scopes: restorations
                            .as_ref()
                            .map(|stack| stack.innermost(scopes.len())),
                    })
                } else {
                    target.as_mut().map(|outer| ReturnTarget {
                        goal: outer.goal,
                        completed: outer.completed,
                        scopes: restorations.clone(),
                    })
                };
                prefix.end = Some(state.clone());
                if let Some(routes) = coverage.nested.get(&child.source_index) {
                    let checked = check_return_routes(
                        &state, child, routes, coverage, &prefix, checks, nested,
                    )?;
                    let ReturnGroup { end, join } = checked.evidence.ok_or_else(|| {
                        state.step_error("nested join lost its participating routes")
                    })?;
                    for path in paths.iter_mut() {
                        if !path
                            .take_join(child.source_index)
                            .map_err(|reason| state.step_error(reason))?
                        {
                            continue;
                        }
                        path.evidence.choices.push(SurfacePathChoice {
                            occurrence: child.source_index,
                            selector: SurfacePathSelector::Joined(join.clone()),
                            value: true,
                            tactic_offset: path.evidence.body.len(),
                            scope_end: None,
                        });
                    }
                    prefix.joins.insert(child.source_index, join);
                    prefix.end = Some(end.clone());
                    checks
                        .prefixes
                        .insert(ReturnEdge::Join(child.source_index), prefix.clone());
                    return Ok(ArmResult {
                        continuation: checked.continuation.map(|()| (end, prefix, finishing)),
                        departures: checked.departures,
                        evidence: (),
                    });
                }
                return interpret_return_split(
                    state, child, paths, &prefix, coverage, checks, nested,
                )?
                .try_map_state(|next| Ok((next, prefix, finishing)));
            }
            let (next, certificate) = match coverage.steps.get(&child.source_index) {
                Some(binding) => binding.resume(state, child)?,
                None => {
                    check_return_operation(state, child, coverage.haves.get(&child.source_index))?
                }
            };
            // The join exports only facts and resumes with the entry
            // resources. Retain dependencies of the checked calls as well.
            if let Some(name) = next.last_return_tactic() {
                checks.applied_tactics.insert(name.to_owned());
            }
            prefix.steps.insert(
                child.source_index,
                super::proof_object::ReturnStepEvidence::new(&next, certificate.clone()),
            );
            for path in paths.iter_mut() {
                path.evidence.body.extend_from_slice(certificate.steps());
            }
            let closed = matches!(child.tactic, PostExecutionTactic::Leaf(ProofTactic::Close))
                && next.facts().holds_false();
            let result = ArmResult::continuing((next, prefix, finishing), ());
            Ok(if closed { result.refute() } else { result })
        },
        |(end, _, _)| end.facts().holds_false(),
    )?;
    // When every child leaves, no shared cursor reaches the lexical
    // close. Each finishing child restored the resource on its own path.
    // End the retained scope here without performing that exchange again.
    for (_, _, slots, _) in scopes.into_iter().rev() {
        for (path, slot) in paths.iter_mut().zip(slots) {
            path.evidence.end_scope(slot, false);
        }
    }
    if let Some((end, _, _)) = sequence.continuation {
        own.collect(end, &mut completed)?;
    }
    Ok(ArmResult {
        continuation: completed,
        evidence: binds_locals,
        departures: sequence.departures,
    })
}

fn interpret_return_split<'a>(
    root: Proof<'a>,
    step: &DeferredPostExecutionTactic,
    cursors: &mut [&mut ReturnCursor<'_>],
    inherited: &ReturnPrefix<'a>,
    coverage: &ReturnCoverage,
    checks: &mut ReturnChecks<'a>,
    mut target: Option<ReturnTarget<'_, 'a>>,
) -> Result<ArmResult<Proof<'a>, ()>, ClickError> {
    let (root, name, assertions, written, arms, cases) = match &step.tactic {
        PostExecutionTactic::Match { source, arms, .. } => {
            let partition = coverage
                .matches
                .get(&step.source_index)
                .ok_or_else(|| root.step_error("missing return match partition"))?;
            let entered = root.return_match_arms(source, partition)?;
            (
                root,
                "match",
                source.ensuring.clone().map(Arc::from),
                arms.iter().collect(),
                entered,
                partition.spellings(source),
            )
        }
        PostExecutionTactic::If {
            condition,
            disjunction,
            then_tactics,
            else_tactics,
            ensuring,
            ..
        } => {
            let assertions = ensuring.as_ref().and_then(|check| match &check.tactic {
                PostExecutionTactic::Ensuring(assertions) => Some(assertions.clone()),
                _ => None,
            });
            let written = written_return_arms(*disjunction, [then_tactics, else_tactics]);
            let width = written.len();
            let cases = if *disjunction {
                root.case_conditions(condition, width)?
            } else {
                vec![
                    condition.clone(),
                    SyntaxProposition::Not(Box::new(condition.clone())),
                ]
            };
            // Coverage was checked on this occurrence before partitioning. Reuse its
            // conclusion and emit its evidence before the fork, with no second search.
            let root = if let Some(receipt) = coverage.disjunctions.get(&step.source_index) {
                for cursor in cursors.iter_mut() {
                    cursor.evidence.body.extend_from_slice(receipt.1.steps());
                }
                root.publish_restored_return_facts([(receipt.0.clone(), condition.clone())])?
            } else {
                root
            };
            // A flattened disjunction spans several binary occurrences.
            // Earlier proof steps can also have extended the outcome root.
            let arms = match coverage.partitions.get(&step.source_index) {
                Some(partition) if width == 2 && partition.is_rooted_at(root.facts()) => {
                    #[cfg(test)]
                    RETURN_PARTITIONS_REUSED.with(|n| n.set(n.get() + 1));
                    root.enter_return_partition(partition, width)?
                }
                _ => root
                    .return_split_arms(condition, *disjunction, width)?
                    .ok_or_else(|| root.step_error("missing outcome join partition"))?,
            };

            (
                root,
                if *disjunction { "cases" } else { "if" },
                assertions,
                written,
                arms.into_iter().map(Some).collect(),
                cases.into_iter().map(Some).collect(),
            )
        }
        _ => return Err(root.step_error("missing logical split at return")),
    };
    let width = written.len();
    // A joined split's continuation belongs outside the arms even if
    // neither arm binds names. Moving a fold into each arm can change
    // the resource state at the join.
    let shared = cursors.len() > 1;
    let mut groups: Vec<Vec<_>> = (0..width).map(|_| Vec::new()).collect();
    for cursor in cursors {
        let mut node = step;
        let mut index = width - 1;
        let slot = cursor.evidence.choices.len();
        loop {
            let site = node.source_index;
            let Some((edge, continues)) = cursor
                .take_arm(site)
                .map_err(|reason| root.step_error(reason))?
            else {
                break;
            };
            if inherited.end.is_some() && !continues {
                checks
                    .prefixes
                    .insert(ReturnEdge::Arm(site, edge), inherited.clone());
            }
            if let PostExecutionTactic::Match { source, .. } = &node.tactic {
                cursor.evidence.choices.push(SurfacePathChoice {
                    occurrence: site,
                    selector: SurfacePathSelector::MatchArm(Arc::clone(source), edge),
                    value: true,
                    tactic_offset: cursor.evidence.body.len(),
                    scope_end: None,
                });
                groups[edge].push((&mut **cursor, slot));
                break;
            }
            let value = edge == 0;
            let PostExecutionTactic::If {
                condition,
                disjunction,
                then_tactics,
                ..
            } = &node.tactic
            else {
                unreachable!()
            };
            let selector = if *disjunction {
                SurfacePathSelector::Disjunction(condition.clone(), assertions.clone())
            } else if let Some(assertions) = &assertions {
                SurfacePathSelector::IfEnsuring(condition.clone(), assertions.clone())
            } else {
                SurfacePathSelector::Proposition(condition.clone())
            };
            cursor.evidence.choices.push(SurfacePathChoice {
                occurrence: site,
                selector,
                value,
                tactic_offset: cursor.evidence.body.len(),
                scope_end: None,
            });
            if !value || index == 1 {
                groups[if value { 0 } else { index }].push((&mut **cursor, slot));
                break;
            }
            index -= 1;
            node = &then_tactics[0];
        }
    }
    let excluded = groups.iter().any(Vec::is_empty);
    let checked = interpret_arms(
        arms.into_iter()
            .zip(written)
            .zip(groups)
            .enumerate()
            .filter(|(_, (_, paths))| !paths.is_empty()),
        |(index, ((arm, steps), group))| {
            let (mut paths, slots): (Vec<_>, Vec<_>) = group.into_iter().unzip();
            let arm =
                arm.ok_or_else(|| root.step_error("missing constructor state for a live arm"))?;
            let result = interpret_return_arm(
                &root,
                arm,
                steps,
                name,
                assertions.as_deref(),
                cases[index].as_ref(),
                &mut paths,
                ReturnRouting {
                    target: target.as_mut().map(ReturnTarget::reborrow),
                    inherited,
                    coverage,
                    checks,
                },
            )?;
            let binds_locals = result.evidence;
            for (path, slot) in paths.iter_mut().zip(slots) {
                let count = if matches!(step.tactic, PostExecutionTactic::Match { .. }) {
                    1
                } else {
                    width - index.max(1)
                };
                for slot in slot..slot + count {
                    path.evidence.end_scope(slot, binds_locals || shared);
                }
            }
            Ok(result.map(|_| ()))
        },
        ReturnJoinFacts::join,
    )?;
    let checked = if excluded {
        checked.excluding_sibling()
    } else {
        checked
    };
    checked.record_resolution(step.source_index, &mut checks.resolved);
    checked
        .map(|_| ())
        .try_map_state(|facts| root.publish_restored_return_facts(facts.into_common()))
}

pub(in crate::surface::proof) fn check_return_operation<'a>(
    state: Proof<'a>,
    step: &DeferredPostExecutionTactic,
    prepared: Option<&super::proof_object::PreparedReturnHave>,
) -> Result<(Proof<'a>, ProofCertificate), ClickError> {
    let statement = state
        .execution()
        .ok_or_else(|| state.step_error("return block lost its execution"))?
        .core
        .frontier
        .next_statement_index;
    let (_origin, _timing) = time_return_step(
        state.claim_label().as_str(),
        step.tactic_index,
        step.source_index,
        &step.tactic,
        statement,
    );
    let before = state.checkpoint();
    let checked = check_return_step(
        state.at_source_tactic(step.source_index),
        &step.tactic,
        step.tactic_index,
        step.source_index,
        prepared,
    )?;
    let certificate = checked.certificate_since(&before)?;
    Ok((checked, certificate))
}

pub(in crate::surface::proof) fn time_return_step(
    label: &str,
    tactic_index: usize,
    source_index: usize,
    post_tactic: &PostExecutionTactic,
    statement_index: usize,
) -> (
    crate::surface::proof_trace::TraceOrigin,
    Option<TacticTiming>,
) {
    let _origin = {
        let (tactic_name, tactic_class) = post_execution_tactic_timing(post_tactic);
        use crate::surface::proof_trace::TraceOrigin;
        if matches!(post_tactic, PostExecutionTactic::ImplicitSolve) {
            TraceOrigin::enter_implicit(tactic_name)
        } else {
            TraceOrigin::enter((tactic_class == "smart").then_some(tactic_name))
        }
    };
    // Match TacticTiming's normal constructor: the implicit
    // contract closer has no selectable written source site.
    let _timing = (source_index != usize::MAX && crate::instrumentation::enabled()).then(|| {
        let (tactic_name, tactic_class) = post_execution_tactic_timing(post_tactic);
        if crate::instrumentation::starts_enabled() {
            crate::instrumentation::emit(crate::instrumentation::VerificationEvent::TacticStarted(
                crate::instrumentation::TacticEvent {
                    source_tactic_path: None,
                    claim: label.to_string(),
                    tactic_index,
                    tactic_name: tactic_name.to_string(),
                    class: tactic_class.to_string(),
                    statement_index,
                    source_index,
                },
            ));
        }
        let timing_context = TimingTacticContext {
            source_tactic_path: None,
            claim_label: label.to_string(),
            tactic_index,
            source_index,
            tactic_name: tactic_name.to_string(),
            tactic_class: tactic_class.to_string(),
            statement_index,
        };
        push_timing_tactic(timing_context.clone());
        TacticTiming {
            source_tactic_path: None,
            claim_label: label.to_string(),
            tactic_index,
            source_index,
            tactic_name: tactic_name.to_string(),
            tactic_class,
            statement_index,
            start: std::time::Instant::now(),
            context: timing_context,
        }
    });

    (_origin, _timing)
}

/// The kernel retains one outcome for a group of checked routes,
/// even when they all proved false. Private exits have separate proofs.
pub(in crate::surface::proof) struct ReturnGroup<'a> {
    pub(in crate::surface::proof) end: Proof<'a>,
    pub(in crate::surface::proof) join: Arc<CheckedReturnJoin>,
}

pub(in crate::surface::proof) fn check_joined_return<'a>(
    root: &Proof<'a>,
    step: &DeferredPostExecutionTactic,
    routes: &[(bool, Vec<ReturnEdge>)],
    coverage: &ReturnCoverage,
    checks: &mut ReturnChecks<'a>,
) -> Result<ArmResult<(), Option<ReturnGroup<'a>>>, ClickError> {
    check_return_routes(
        root,
        step,
        routes,
        coverage,
        &ReturnPrefix::default(),
        checks,
        None,
    )
}

fn check_return_routes<'a>(
    root: &Proof<'a>,
    step: &DeferredPostExecutionTactic,
    routes: &[(bool, Vec<ReturnEdge>)],
    coverage: &ReturnCoverage,
    inherited: &ReturnPrefix<'a>,
    checks: &mut ReturnChecks<'a>,
    target: Option<ReturnTarget<'_, 'a>>,
) -> Result<ArmResult<(), Option<ReturnGroup<'a>>>, ClickError> {
    let mut cursors = routes
        .iter()
        .map(|(continues, route)| ReturnPath::new(*continues, route, ReturnEvidence::default()))
        .collect::<Vec<_>>();
    let joined = interpret_return_split(
        root.clone(),
        step,
        &mut cursors.iter_mut().collect::<Vec<_>>(),
        inherited,
        coverage,
        checks,
        target,
    )?;
    let mut evidence = Vec::with_capacity(cursors.len());
    for cursor in cursors {
        if let Some(path) = cursor
            .complete()
            .map_err(|reason| root.step_error(reason))?
        {
            evidence.push((path.body, path.choices));
        }
    }
    let continuation = joined.continuation.as_ref().map(|_| ());
    let group = if evidence.is_empty() && joined.continuation.is_none() {
        None
    } else {
        // Coverage identifies private exits. A checked proof operation
        // can still refute the remaining routes. Only their exhaustive
        // refutation establishes false for this group.
        let end = match joined.continuation {
            Some(end) => end,
            None if joined.departures.refuted => {
                let falsehood = SyntaxProposition::Value(crate::surface::bool_literal(false));
                let fact = root.lower_proposition_spelling(&falsehood)?;
                root.publish_restored_return_facts([(fact, falsehood)])?
            }
            None => return Err(root.step_error("return join lost a participating arm")),
        };
        Some(ReturnGroup {
            end,
            join: Arc::new(CheckedReturnJoin {
                bodies: evidence,
                exit: if continuation.is_some() {
                    ScopeCompletion::Rejoin
                } else {
                    ScopeCompletion::Refuted
                },
            }),
        })
    };
    Ok(ArmResult {
        continuation,
        departures: joined.departures,
        evidence: group,
    })
}

/// Visit one leaf at a time so each control node sees the checked facts left
/// by all preceding leaves. `call_depth` follows nested `outcomes` arms only;
/// sibling controls in the continuation keep their enclosing depth.
/// State belonging to checking one selected outcome. Its caller owns the
/// resumable sequence and all enclosing goal and continuation decisions.
struct ReturnOperations<'r, 'p> {
    capture: Option<&'r mut ExpansionCapture>,
    proof: &'r mut Option<Proof<'p>>,
    locals: &'r mut DeferredOutcomeLocals,
    choices: &'r mut Vec<SurfacePathChoice>,
    surface_tactics: &'r mut Vec<ProofTactic>,
    path_index: usize,
    routed_by_arm: bool,
}

impl<'a, 'p>
    SelectedOperations<
        'a,
        DeferredPostExecutionTactic,
        ReturnFrame,
        ReturnBoundary<'a>,
        Box<ReturnRestoration>,
    > for ReturnOperations<'_, 'p>
{
    type Goal = ReturnInterface<'p>;
    type Output = (&'a DeferredPostExecutionTactic, ReturnScopeAction);

    fn check_interface(
        &mut self,
        boundary: &ReturnBoundary<'a>,
        goal: &mut Option<Self::Goal>,
        step: &'a DeferredPostExecutionTactic,
    ) -> Result<bool, ClickError> {
        let choices = &*self.choices;
        let proof = &*self.proof;
        let assertions = match &boundary.locals {
            ArmLocals::Match { assertions, .. } => *assertions,
            ArmLocals::Proposition { .. } => match &choices[boundary.choice].selector {
                SurfacePathSelector::IfEnsuring(_, items)
                | SurfacePathSelector::Disjunction(_, Some(items)) => Some(items.as_ref()),
                _ => None,
            },
        };
        let Some(assertions) = assertions else {
            return Ok(false);
        };
        check_return_interface_step(
            required_outcome(proof)?,
            goal,
            || super::checked_drivers::return_interface_facts(assertions),
            step,
            None,
            self.capture.as_deref_mut(),
        )
    }
    fn resume(&mut self, goal: Self::Goal, joining: bool) -> Result<(), ClickError> {
        let (resumed, certificate) = goal.resume(joining)?;
        *self.proof = Some(resumed);
        self.surface_tactics.extend(certificate.to_proof_tactics());
        Ok(())
    }
    fn continuation_resolved(&self, site: usize) -> bool {
        self.proof
            .as_ref()
            .is_some_and(|proof| proof.return_continuation_resolved(site))
    }

    fn refuted(&self) -> bool {
        self.proof.as_ref().is_some_and(|p| p.facts().holds_false())
    }
    fn inline_restoration(step: &DeferredPostExecutionTactic) -> bool {
        matches!(
            step.tactic,
            PostExecutionTactic::CloseOpen { .. } | PostExecutionTactic::ImplicitSolve
        )
    }
    fn end(
        &mut self,
        boundary: ReturnBoundary<'a>,
        exit: ScopeCompletion,
    ) -> Result<(), ClickError> {
        let Self {
            proof,
            locals,
            choices,
            surface_tactics,
            ..
        } = self;
        let proof = &mut **proof;
        let keep_scope = match boundary.locals {
            ArmLocals::Proposition {
                bindings_before_arm,
            } => locals.checked_bindings != bindings_before_arm,
            ArmLocals::Match {
                outer_scope,
                source_index,
                assertions,
            } => {
                locals.enter(proof, usize::MAX, Some(&outer_scope));
                if exit == ScopeCompletion::Rejoin
                    && let Some(assertions) = assertions
                {
                    let root = required_outcome(proof)?
                        .clone()
                        .at_source_tactic(source_index);
                    *proof = Some(root.check_sole_arm_interface(assertions)?);
                }
                true
            }
        };
        let choice = boundary.choice;
        choices[choice].scope_end = Some(SurfaceScopeEnd {
            step_offset: surface_tactics.len(),
            nested_choices: choices.len() - choice - 1,
            keep_scope,
            exit,
        });

        Ok(())
    }
    fn step(
        &mut self,
        deferred: &'a DeferredPostExecutionTactic,
        frame: ReturnFrame,
        restoration: Option<ScopeExit<Box<ReturnRestoration>>>,
        joins_without_goal: bool,
    ) -> Result<
        Selection<'a, DeferredPostExecutionTactic, ReturnFrame, ReturnBoundary<'a>, Self::Output>,
        ClickError,
    > {
        let Self {
            proof,
            locals,
            choices,
            surface_tactics,
            path_index,
            routed_by_arm,
            ..
        } = self;
        let proof = &mut **proof;
        let routed_by_arm = *routed_by_arm;
        let ReturnFrame {
            depth: call_depth,
            scope: arm_scope,
        } = frame;
        if matches!(
            deferred.tactic,
            PostExecutionTactic::Leaf(ProofTactic::Finish)
        ) {
            surface_tactics.push(ProofTactic::Finish);
            return Ok(Selection::Finish);
        }
        let joined = if matches!(
            deferred.tactic,
            PostExecutionTactic::Match { .. } | PostExecutionTactic::If { .. }
        ) {
            required_outcome(proof)?.checked_return_join(deferred.source_index)
        } else {
            None
        };
        if let Some(join) = joined {
            let exit = join.exit;
            choices.push(SurfacePathChoice {
                occurrence: deferred.source_index,
                selector: SurfacePathSelector::Joined(join),
                value: true,
                tactic_offset: surface_tactics.len(),
                scope_end: None,
            });
            return Ok(Selection::Checked(exit));
        }
        if let PostExecutionTactic::Match { source, arms } = &deferred.tactic {
            let enclosing = deferred.lexical_bindings.as_ref().or(arm_scope.as_ref());
            let root = required_outcome(proof)?;
            let outer_scope;
            let (arm, bindings) =
                if let Some(selected) = root.checked_outcome_match_arm(deferred.source_index) {
                    outer_scope = enclosing.cloned().unwrap_or_else(|| root.lexical_scope());
                    (selected.written, selected.scope)
                } else {
                    // An unpartitioned match checks the state reached by
                    // its preceding proof tactics.
                    locals.enter(proof, deferred.source_index, enclosing);
                    let root = required_outcome(proof)?
                        .clone()
                        .at_source_tactic(deferred.source_index);
                    outer_scope = root.lexical_scope();
                    let (entered, arm, bindings) =
                        root.enter_decided_outcome_match(source).map_err(|error| {
                            error.with_context(format!("post-execution path {path_index}"))
                        })?;
                    *proof = Some(entered);
                    (arm, bindings)
                };

            let goal = SelectedGoal::Join {
                site: deferred.source_index,
                name: "match",
                interface: source.ensuring.is_some(),
            };
            let boundary = ReturnBoundary {
                choice: choices.len(),
                locals: ArmLocals::Match {
                    outer_scope,
                    source_index: deferred.source_index,
                    assertions: source.ensuring.as_deref(),
                },
            };
            choices.push(SurfacePathChoice {
                occurrence: deferred.source_index,
                selector: SurfacePathSelector::MatchArm(Arc::clone(source), arm),
                value: true,
                tactic_offset: surface_tactics.len(),
                scope_end: None,
            });
            let tactics = arms.get(arm).ok_or_else(|| {
                ClickError::new("a post-execution `match` path names an arm it does not have")
            })?;
            locals.enter(proof, deferred.source_index, Some(&bindings));
            return Ok(Selection::Enter {
                body: tactics,
                context: ReturnFrame {
                    depth: call_depth,
                    scope: Some(bindings),
                },
                boundary: Some((goal, boundary)),
                interface: None,
            });
        }
        let scope = deferred
            .lexical_bindings
            .clone()
            .or_else(|| arm_scope.clone());
        if let PostExecutionTactic::Open { .. } = &deferred.tactic {
            if required_outcome(proof)?
                .checked_sequence_step(deferred.source_index)
                .is_some()
            {
                return Ok(Selection::Yield((deferred, ReturnScopeAction::None)));
            }
            locals.enter(proof, deferred.source_index, scope.as_ref());
            return Ok(Selection::Yield((
                deferred,
                ReturnScopeAction::Enter(ReturnFrame {
                    depth: call_depth,
                    scope,
                }),
            )));
        }
        let (selector, value, arm, child_depth) = match &deferred.tactic {
            PostExecutionTactic::If {
                condition,
                disjunction,
                execution_route,
                ensuring,
                then_tactics,
                else_tactics,
            } => {
                let has_bindings = !locals.ends.is_empty();
                if has_bindings {
                    locals.enter(proof, deferred.source_index, scope.as_ref());
                }
                let mut scoped = proof
                    .as_ref()
                    .ok_or_else(|| {
                        ClickError::new("post-execution `if` has no focused outcome Proof")
                    })?
                    .clone()
                    .at_source_tactic(deferred.source_index);
                if !has_bindings && let Some(bindings) = &scope {
                    scoped = scoped.with_lexical_scope(bindings.clone());
                }
                let assertions = ensuring.as_ref().and_then(|check| match &check.tactic {
                    PostExecutionTactic::Ensuring(assertions) => Some(assertions.clone()),
                    _ => None,
                });
                if *disjunction
                    && let Some(have) = scoped
                        .focused_outcome_data()
                        .and_then(|data| data.case_obligations.get(&deferred.source_index))
                {
                    // Already proved before partitioning, with neither arm
                    // assumed. Retain its source without checking it again.
                    surface_tactics.extend(have.1.to_proof_tactics());
                }
                let value =
                    if let Some(value) = scoped.checked_bound_guard(deferred.source_index) {
                        Ok(value)
                    } else if *disjunction {
                        scoped.checked_outcome_cases_value(condition, *execution_route)
                    } else if deferred.reads_deferred_binding {
                        scoped.decide_outcome_if_from_facts(condition)
                    } else {
                        scoped.checked_outcome_if_value(condition, *execution_route)
                    }
                    .map_err(|error| {
                        error.with_context(format!("post-execution path {path_index}"))
                    })?;
                (
                    if *disjunction {
                        SurfacePathSelector::Disjunction(condition.clone(), assertions)
                    } else if let Some(assertions) = assertions {
                        SurfacePathSelector::IfEnsuring(condition.clone(), assertions)
                    } else {
                        SurfacePathSelector::Proposition(condition.clone())
                    },
                    value,
                    if value { then_tactics } else { else_tactics },
                    call_depth,
                )
            }
            PostExecutionTactic::CallOutcomes {
                returned_tactics,
                threw_tactics,
            } => {
                let proof = proof.as_ref().ok_or_else(|| {
                    ClickError::new("deferred call arm has no focused outcome Proof")
                })?;
                let focused = proof.clone().at_source_tactic(deferred.source_index);
                let returned = focused.checked_call_returned(call_depth)?;
                (
                    SurfacePathSelector::CallOutcome,
                    returned,
                    if returned {
                        returned_tactics
                    } else {
                        threw_tactics
                    },
                    call_depth + 1,
                )
            }
            _ => {
                locals.enter(proof, deferred.source_index, scope.as_ref());
                if joins_without_goal {
                    match &deferred.tactic {
                        PostExecutionTactic::Leaf(ProofTactic::Close) => {
                            required_outcome(proof)?.check_return_arm_contradiction()?;
                        }
                        PostExecutionTactic::Leaf(tactic) | PostExecutionTactic::Both(tactic)
                            if SourceContext::admits_return_arm_step(tactic, true)
                                && !SourceContext::admits_return_arm_step(tactic, false) =>
                        {
                            return Err(required_outcome(proof)?.step_error(
                                "use `finish()` before proving the contract in a joining arm",
                            ));
                        }
                        _ => {}
                    }
                }
                return Ok(Selection::Yield((
                    deferred,
                    restoration.map_or(ReturnScopeAction::None, ReturnScopeAction::Exit),
                )));
            }
        };
        let terminal_route = matches!(
            deferred.tactic,
            PostExecutionTactic::If {
                execution_route: Some(_),
                ..
            }
        );
        if routed_by_arm && terminal_route {
            return Ok(Selection::Enter {
                body: arm,
                context: ReturnFrame {
                    depth: child_depth,
                    scope,
                },
                boundary: None,
                interface: None,
            });
        }
        let boundary = matches!(
            selector,
            SurfacePathSelector::Proposition(_)
                | SurfacePathSelector::IfEnsuring(..)
                | SurfacePathSelector::Disjunction(..)
        )
        .then(|| {
            let goal = if terminal_route {
                SelectedGoal::Contract
            } else {
                SelectedGoal::Join {
                    site: deferred.source_index,
                    name: if matches!(selector, SurfacePathSelector::Disjunction(..)) {
                        "cases"
                    } else {
                        "if"
                    },
                    interface: matches!(
                        deferred.tactic,
                        PostExecutionTactic::If {
                            ensuring: Some(_),
                            ..
                        }
                    ),
                }
            };
            (
                goal,
                ReturnBoundary {
                    choice: choices.len(),
                    locals: ArmLocals::Proposition {
                        bindings_before_arm: locals.checked_bindings,
                    },
                },
            )
        });
        choices.push(SurfacePathChoice {
            occurrence: deferred.source_index,
            selector,
            value,
            tactic_offset: surface_tactics.len(),
            scope_end: None,
        });
        if terminal_route {
            // Expansion uses a logical split to select the remaining proof
            // of each terminal execution path. Each arm owns its contract
            // suffix, including the closers added after resource restoration.
            surface_tactics.push(ProofTactic::Finish);
        }
        let interface = match &deferred.tactic {
            PostExecutionTactic::If { ensuring, .. } => ensuring.as_deref(),
            _ => None,
        };
        if interface.is_some() {
            locals.enter(proof, deferred.source_index, scope.as_ref());
        }
        Ok(Selection::Enter {
            body: arm,
            context: ReturnFrame {
                depth: child_depth,
                scope,
            },
            boundary,
            interface,
        })
    }
}

/// Routing compares written tactics and capture slices them at written offsets.
/// Normalize only on demand, sharing the result across claims and leaf retries.
struct PostTactics {
    written: Vec<ProofTactic>,
    normalized: std::cell::OnceCell<Result<ProofCertificate, CertificateError>>,
}

impl PostTactics {
    fn new(written: Vec<ProofTactic>) -> Self {
        Self {
            written,
            normalized: Default::default(),
        }
    }

    fn steps(&self) -> Result<&[ProofStep], CertificateError> {
        self.normalized
            .get_or_init(|| ProofCertificate::from_proof_tactics(&self.written))
            .as_ref()
            .map(ProofCertificate::steps)
            .map_err(Clone::clone)
    }

    fn suffix(&self, tail: &Self) -> Result<Vec<ProofStep>, String> {
        let invalid = |error| format!("path contained a non-simple tactic: {error}");
        let mut steps = self.steps().map_err(invalid)?.to_vec();
        steps.extend_from_slice(tail.steps().map_err(|mut error| {
            // This route diagnoses one contiguous script, including its prefix.
            if let Some(CertificatePathSegment::Tactic(index)) = error.path.first_mut() {
                *index += self.written.len();
            }
            invalid(error)
        })?);
        Ok(steps)
    }
}

/// One non-refuted exit, in execution order. Loop returns have their own
/// certificate owner and never participate in this routing.
struct PostExecutionPath {
    index: usize,
    body: PostTactics,
    grouped: PostTactics,
    per_claim: Vec<PostTactics>,
    choices: Vec<SurfacePathChoice>,
    outcome: Option<bool>,
    terminal: Option<Result<Vec<SurfacePathChoice>, String>>,
}

impl PostExecutionPath {
    fn closer(&self, claim: Option<usize>) -> &PostTactics {
        match claim {
            Some(index) => &self.per_claim[index],
            None => &self.grouped,
        }
    }

    fn same_suffix(&self, other: &Self) -> bool {
        self.body.written == other.body.written
            && self.grouped.written == other.grouped.written
            && self
                .per_claim
                .iter()
                .map(|c| &c.written)
                .eq(other.per_claim.iter().map(|c| &c.written))
    }

    fn requires_scope(&self) -> bool {
        self.choices.iter().any(|choice| {
            matches!(
                choice.selector,
                SurfacePathSelector::Open(..) | SurfacePathSelector::Joined(..)
            ) || choice
                .scope_end
                .is_some_and(|end| end.keep_scope || end.exit != ScopeCompletion::Rejoin)
        })
    }

    fn alternative(&self, claim: Option<usize>) -> Result<SurfaceAlternative<'_>, String> {
        let mut steps = self
            .body
            .steps()
            .map_err(|error| format!("post-execution path is not simple: {error}"))?
            .to_vec();
        steps.extend_from_slice(
            self.closer(claim)
                .steps()
                .map_err(|error| format!("post-execution closer is not simple: {error}"))?,
        );
        Ok(SurfaceAlternative {
            steps,
            choices: &self.choices,
            boolean_return: None,
            terminal_choices: None,
        })
    }
}

fn synthesize_post_execution_paths(
    paths: &[PostExecutionPath],
    claim: Option<usize>,
    has_written_choices: bool,
) -> Result<Vec<ProofStep>, String> {
    let alternatives = paths
        .iter()
        .map(|path| {
            let mut alternative = path.alternative(claim)?;
            // Written cases use their own routes first. Statement guards remain
            // available when we retry inside each retained execution leaf.
            if !has_written_choices {
                alternative.terminal_choices = path.terminal.as_ref();
            }
            Ok::<_, String>(alternative)
        })
        .collect::<Result<Vec<_>, _>>()?;
    synthesize_surface_alternatives_with_returns(alternatives)
}

fn checked_boolean_return(outcome: &FunctionOutcome) -> Option<bool> {
    let FunctionOutcome::Return { value, .. } = outcome else {
        return None;
    };
    match &**value {
        crate::kernel::ExecutionValue::Native(ProgramValue::Bool(word)) => {
            word.bool_constant_value()
        }
        crate::kernel::ExecutionValue::Shared(term) => match term.node() {
            crate::kernel::KernelTermNode::BoolLiteral(result) => Some(*result),
            _ => None,
        },
        _ => None,
    }
}

/// Serialize deferred proof cases separately inside each leaf of the retained
/// C-execution surface. A proof-level case split applies after execution, so
/// two outcomes that take one proof arm from different C branches may need
/// different closers; the C branch already separates them, and no proof-level
/// condition exists to split them again. Each leaf receives the proof cases
/// synthesized from exactly the outcomes that reach it.
fn append_post_execution_paths_by_surface_leaf(
    steps: &mut Vec<ProofStep>,
    paths: &[PostExecutionPath],
    claim: Option<usize>,
    mut branch_path: impl FnMut(usize) -> Option<Vec<bool>>,
    boolean_return: impl Fn(usize) -> Option<bool>,
) -> Result<(), String> {
    let mut groups = BTreeMap::<Vec<bool>, Vec<_>>::new();
    for path in paths {
        let branch = branch_path(path.index)
            .ok_or_else(|| "an outcome has no retained surface branch path".to_string())?;
        groups.entry(branch).or_default().push(path);
    }
    for (branch, members) in groups {
        let keep_scopes = members.iter().any(|path| path.requires_scope());
        let alternatives = members
            .into_iter()
            .map(|path| {
                let mut alternative = path.alternative(claim)?;
                alternative.boolean_return = boolean_return(path.index);
                alternative.terminal_choices = path.terminal.as_ref();
                Ok::<_, String>(alternative)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let suffix = synthesize_surface_alternatives_with_returns(alternatives)?;
        append_surface_steps_at_step_branch_path(steps, &branch, suffix, keep_scopes)?;
    }
    Ok(())
}

fn diagnostic_claim_label(function_block: &FunctionBlock, claim: &FunctionClaimRef<'_>) -> String {
    let label = function_claim_label(function_block, claim);
    let statement = diagnostic_claim_statement(claim);
    match &claim.clause().refinement {
        Some(origin) => format!("{label} ({}): {statement}", origin.describe()),
        None => format!("{label}: {statement}"),
    }
}

fn claim_failure_subject(claim: &FunctionClaimRef<'_>, label: &str) -> String {
    match &claim.clause().refinement {
        Some(origin) => format!("`{label}` ({})", origin.describe()),
        None => format!("`{label}`"),
    }
}

fn diagnostic_claim_statement(claim: &FunctionClaimRef<'_>) -> String {
    match claim.clause().ensure() {
        Ensure::Resource(resource) => {
            crate::surface::validation::describe_resource_clause(resource)
        }
        Ensure::Proposition(proposition) => {
            crate::surface::diagnostics::describe_click_proposition(proposition)
        }
    }
}

/// The terminal diagnostic when all checked drivers declined.
fn checked_driver_refusal(
    proof_label: &str,
    claim_labels: &[String],
    decline: Decline,
) -> ClickError {
    if decline == Decline::OutcomesAfterExit {
        return ClickError::new(format!(
            "`{proof_label}`: `outcomes` requires a maybe-throwing call at the execution frontier"
        ))
        .with_failed_tactic("outcomes");
    }
    if decline == Decline::RegionDepth {
        return ClickError::new(format!(
            "`{proof_label}`: checked execution-region recursion exceeds the supported depth of {MAX_CHECKED_PROOF_REGION_RECURSION}. This bound counts active recursive regions, not written proof nesting; completed early-return cases run iteratively. Move an inner `match`, `branch`, or proof `if` into a contracted helper, or prove part of it in a `have`."
        )).with_kind(ClickErrorKind::Unsupported);
    }
    if decline == Decline::ShortOfExit {
        // The written shape is supported; what stopped the drivers is a path
        // the proof left open. Say which, rather than calling the shape
        // unimplemented, since the fix is in the proof script.
        return ClickError::new(format!(
            "`{proof_label}`: a `branch` or proof `if` split the path, one arm returned, and the tactics after the split ran out before the continuing arm reached the function exit, so that path is still open. The proof after the split runs inside the continuing arm; finish it there (for example with `step_until(function.exit);`), or check the continuation's last tactics."
        )).with_proof_refusal(crate::surface::ProofRefusal::IncompleteProof);
    }
    let claim_description = if claim_labels.len() == 1 {
        format!("the contract claim `{}`", claim_labels[0])
    } else {
        let labels = claim_labels
            .iter()
            .map(|label| format!("`{label}`"))
            .collect::<Vec<_>>()
            .join(", ");
        format!("these {} contract claims: {labels}", claim_labels.len())
    };
    // A structural decline names the tactic it reached; a bare shape
    // decline has no tactic to name.
    let reached = match decline {
        Decline::Unplaced { tactic, index } => format!(
            ": the structural driver reached the `{tactic}` at tactic {index} and could not place what its arms or continuation hold there, and no driver reported a tactic it refused"
        ),
        _ => ", and none reported a tactic it refused. Click could not identify why verification stopped".to_string(),
    };
    ClickError::new(format!(
        "`{proof_label}`: no checked proof driver accepts this proof script's shape for {claim_description}{reached}."
    )).with_kind(ClickErrorKind::Internal)
}

pub(in crate::surface) enum TacticTarget<'a, 'c> {
    Single(&'a FunctionClaimRef<'c>, &'a crate::surface::ClaimId),
    Group(&'a [FunctionClaimRef<'c>]),
}

#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn prove_claims_by_tactics(
    mut expansion_capture: Option<&mut ExpansionCapture>,
    source_path: &str,
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    target: TacticTarget<'_, '_>,
    function_environment: &ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    theorem_environment: &TheoremEnvironment,
    function_source_registry: Arc<FunctionSourceRegistry>,
    tactics: &[ProofTactic],
    tactic_source: ProofTacticSource,
) -> Result<ClaimProofResult, ClickError> {
    let group_label;
    let (claims, proof_label, grouped) = match target {
        TacticTarget::Single(claim, label) => (std::slice::from_ref(claim), label, false),
        TacticTarget::Group(claims) => {
            group_label = function_block.contract_claim_label();
            if claims.is_empty() {
                return Err(ClickError::new(format!(
                    "`{group_label}` grouped proof has no contract claims"
                )));
            }
            (claims, &group_label, true)
        }
    };
    if tactics.is_empty() {
        let qualifier = if grouped { "grouped " } else { "" };
        return Err(ClickError::new(format!(
            "`{proof_label}` has an empty {qualifier}explicit proof script"
        )));
    }
    if crate::surface::sorry_outside_have_bodies(tactics) {
        return Err(ClickError::new(format!(
            "`{proof_label}` uses `sorry` outside a `have` body; `sorry` is only allowed as a complete contract proof body or a complete `have` body"
        )));
    }
    let _automation_scope = super::implicit_solve_scope::ClaimScope::enter(proof_label);
    let _local_layouts =
        super::surface_synthesis::LocalStructLayoutScope::enter(parsed_function, function_block);
    let _program_functions =
        super::surface_synthesis::ProgramFunctionSynthesisScope::enter(function_environment);
    let program = build_internal_proof_with_source(tactics, proof_label.as_str(), tactic_source)?;
    let generated_by_source_index = match tactic_source {
        ProofTacticSource::SourceSyntax => None,
        ProofTacticSource::GeneratedBy { source_index } => Some(source_index),
    };
    let caller_source_owner =
        CallerSourceOwnerId::ordinary(source_path, function_block.signature().name());
    let InitialClaimContext {
        opened_entry: shared_entry,
        state,
        arguments,
        pure_facts,
        entry_fact_origins,
        mut surface_propositions,
        entry_separation_sources,
    } = function_source_registry
        .claim_entries()
        .get_or_build(source_path, function_block, || {
            initial_claim_context_with_caller_owner(
                function_block,
                parsed_function,
                resource_environment,
                spec_definitions,
                proof_label.printed(),
                Some(&caller_source_owner),
            )
        })
        .map_err(|error| {
            classify_contract_entry_error(error.at_declaration(function_block.signature().name()))
        })?;
    // The contract's entry models are on every path from the caller state,
    // spelled `old(c.rank)`.
    let mut state = state;
    state.record_model_field_origins(crate::surface::lowering::entry_model_field_origins(
        function_block,
    ));
    // A shared context was built for an earlier claim; name this function's
    // parameters for diagnostics as building it would have.
    crate::surface::proof_diagnostics::render::enter_ambient_naming(
        ParameterBinding::new(parsed_function.parameters(), &arguments),
        &state,
    );
    crate::surface::diagnostics::enter_ambient_object_fields(parsed_function);
    let opened_entry = shared_entry
        .get_or_open(|| {
            let function = annotated_function_with_assumptions(
                function_block,
                parsed_function,
                &state,
                &arguments,
                spec_definitions,
                resource_environment,
                Some(ResourceFrameEntry {
                    assumptions: &assumptions_from_propositions(&pure_facts),
                    checked_entry_state: None,
                }),
            )?;
            let mut state = canonical_claim_caller_state(
                state,
                function_block.structural_clauses().any_loop(),
                &function,
                &arguments,
                &pure_facts,
                proof_label.printed(),
            )?;
            for (name, range) in &entry_separation_sources.named_ranges {
                state = state
                    .bind_contract_memory_input(*name, range)
                    .map_err(|error| {
                        contract_entry_runtime_refusal(
                            ClickError::new(crate::surface::diagnostics::describe_runtime_error(
                                &error,
                                ParameterBinding::new(parsed_function.parameters(), &arguments),
                            )),
                            &error,
                        )
                    })?;
            }
            let state = install_borrowed_contract_inputs(
                state,
                &function,
                &pure_facts,
                ParameterBinding::new(parsed_function.parameters(), &arguments),
                proof_label.printed(),
            )?;
            let entry = crate::kernel::proof::OpenedContractEntry::open(
                &state,
                &function,
                &arguments,
                &pure_facts,
                function_environment,
            )
            .map_err(|error| {
                let diagnostic = ClickError::new(format!(
                    "could not open contract entry for `{proof_label}`: {}",
                    crate::surface::diagnostics::describe_runtime_error(
                        &error,
                        ParameterBinding::new(parsed_function.parameters(), &arguments),
                    ),
                ));
                contract_entry_runtime_refusal(diagnostic, &error)
            })?;
            entry
                .open_contract_root(function_source_registry.program())
                .map_err(|message| {
                    ClickError::new(format!(
                        "could not initialize the contract proof for `{proof_label}`: {message}"
                    ))
                    .with_kind(ClickErrorKind::Internal)
                })
        })
        .map_err(classify_contract_entry_error)?;
    // Every clause uses the function produced by this generative entry.
    // Re-lowering a sibling clause can allocate different binder identities.
    let function = opened_entry.function().clone();
    let state = opened_entry.caller_state().clone();
    let function_entry_state = opened_entry.entry_state().clone();
    let entry_fact_origins = opened_entry
        .source_origins()
        .iter()
        .map(|origin| match origin {
            Some(crate::kernel::proof::OpenedEntryFactSource::SourceFact(index)) => {
                entry_fact_origins[*index].clone()
            }
            Some(crate::kernel::proof::OpenedEntryFactSource::Requirement(outer_ordinal)) => {
                EntryFactOrigin::Requirement {
                    source_id: RequirementSourceId {
                        owner: caller_source_owner.clone(),
                        outer_ordinal: *outer_ordinal,
                    },
                    role: RequirementFactRole::Principal {
                        unfolding_path: Vec::new(),
                    },
                }
            }
            None => EntryFactOrigin::Derived,
        })
        .collect::<Vec<_>>();
    let pure_facts = PureFactList::from_store(opened_entry.facts());
    let caller_requirement_index = CallerRequirementIndex::from_entry_facts_elaborated(
        caller_source_owner.clone(),
        function_block,
        parsed_function.parameters(),
        &pure_facts,
        &entry_fact_origins,
        crate::kernel::MemoryStateIdentity::of(state.memory()),
        Some(spec_definitions.predicates),
    );
    // Entry opening owns the final resource-count lineage and source facts.
    // Retain those products directly rather than their pre-opening identities.
    for (fact, origin) in pure_facts.iter().zip(&entry_fact_origins) {
        let EntryFactOrigin::Requirement {
            source_id,
            role: RequirementFactRole::Principal { unfolding_path },
        } = origin
        else {
            continue;
        };
        if !unfolding_path.is_empty() {
            continue;
        }
        let Some(Requirement::Proposition(surface)) =
            function_block.requires().get(source_id.outer_ordinal)
        else {
            continue;
        };
        surface_propositions.record_lowering(surface, fact)?;
        surface_propositions.record_lowering(
            &SyntaxProposition::At {
                selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                proposition: Box::new(surface.clone()),
            },
            fact,
        )?;
    }
    let completion = opened_entry.contract_root().cloned();
    let root_attempt = completion.as_ref().map(|root| root.begin_attempt());
    let strategy_root = root_attempt.as_ref().map(|attempt| attempt.root().clone());
    let entry_context = Arc::new(ProofEntryContext {
        completion,
        strategy_root,
        cases: opened_entry.prepared_cases().clone(),
        state: state.clone(),
        arguments: arguments.clone(),
        pure_facts: pure_facts.clone(),
        contract_value_parameters: spec_definitions
            .predicates
            .contract_value_parameters
            .clone(),
    });
    // The proof of a function that declares an expression `decreases` measure
    // steps under that function's recursion anchor, which is what makes a
    // self-call raise the descent obligations. The opened execution core binds
    // that context before any statements run; outcome completion retains it.
    let anchored_function_environment =
        crate::kernel::program_execution_environment_with_recursion_anchor_reporting(
            function_environment.clone(),
            &function,
            &state,
            &arguments,
        )
        .map_err(|error| {
            crate::surface::verification::termination_analysis_error(
                &error,
                format!("`{proof_label}`: {error}"),
            )
        })?;
    let function_environment = &anchored_function_environment;
    let proof_site = proof_site_for_claims(function_block, claims, grouped);
    let nested_tactic_capture = expansion_capture
        .as_deref()
        .and_then(|capture| capture.nested_for_site(proof_site.as_ref()));
    let source_layout = SourceExecutionLayout::for_function(parsed_function)?;
    let _spelling = crate::surface::diagnostics::SourcePathSpellingScope::enter(&source_layout);
    // Function-wide indexes belong to claim setup. A loop reads these shared
    // results without charging its tactic for scanning other statements.
    if source_layout.loop_body_entry(0).is_some() {
        source_layout.loop_region_count(|| count_loop_regions(parsed_function));
        function.prepare_loop_proofs();
    }
    let constants = ExecutionProofConstants {
        proof_site,
        source_layout,
        execution_start_facts: Arc::new(pure_facts.clone()),
        caller_requirement_index: Arc::new(caller_requirement_index),
        caller_source_owner: Some(caller_source_owner),
        function_entry_state: Some(function_entry_state),
        parameter_index: Some((
            parsed_function.parameters().as_ptr() as usize,
            Arc::new(crate::surface::ParameterIndex::new(
                parsed_function.parameters(),
            )),
        )),
        parameter_naming: Some((
            parsed_function.parameters().as_ptr() as usize,
            arguments.as_ptr() as usize,
            Arc::new(crate::surface::ParameterNaming::new(
                parsed_function.parameters(),
                &arguments,
            )),
        )),
        entry_context: Some(entry_context),
        function_source_registry,
        grouped_contract: grouped,
        invariant_body_context: None,
        nested_tactic_capture,
        case_binders: crate::kernel::proof::CaseBinderAllocator::for_proof_session(),
    };
    let frontier = ExecutionFrontier::default();
    let mut recorded_states =
        RecordedStates::new().with_source_layout(constants.source_layout.clone());
    if (!entry_separation_sources.facts.is_empty() || !entry_separation_sources.ranges.is_empty())
        && let Some(point) = state.observation_point_id()
    {
        recorded_states.entry_separation_sources = Some((point, entry_separation_sources));
    }
    // The contract's own binders name their instances for the whole proof.
    bind_contract_scope_names(&mut recorded_states, function_block);
    record_current_statement_entry(
        &frontier,
        &mut recorded_states,
        &state,
        function_block,
        &function,
        &arguments,
        proof_label,
        0,
        "proof entry",
    )?;
    let mut initial = ExecutionProofState::at_entry(
        state,
        frontier,
        recorded_states,
        surface_propositions,
        PersistentSequence::default(),
    );
    initial.core = opened_entry
        .into_execution_core_with_environment(function_environment)
        .map_err(ClickError::new)?;
    let direct_proof = try_check_function_proof(
        &initial,
        &pure_facts,
        &constants,
        &program,
        generated_by_source_index,
        expansion_capture.as_deref_mut(),
        function_block,
        parsed_function,
        proof_label,
        function_environment,
        spec_definitions,
        resource_environment,
        theorem_environment,
        &function,
        &arguments,
    )?;
    if let Ok(proof) = direct_proof {
        // All paths belong to this proof. Share the source and the
        // resulting certificate across the theorems it issues.
        let block = Arc::new(function_block.clone());
        let script = Arc::from(tactics);
        let theorems = crate::instrumentation::measure_operation(
            function_block.signature().name(),
            function_block.contract_claim_label().as_str(),
            "proof context finishing",
            || {
                finish_ordered_proof(
                    expansion_capture,
                    proof,
                    source_path,
                    &block,
                    parsed_function,
                    claims,
                    grouped,
                    spec_definitions,
                    resource_environment,
                    function_environment,
                    &function,
                    &arguments,
                    &script,
                )
            },
        )?;
        #[cfg(test)]
        FLAT_PROOF_UNITS.with(|units| units.set(units.get() + 1));
        if let Some(attempt) = root_attempt {
            attempt.commit();
        }
        return Ok(ClaimProofResult {
            theorems: distinct_path_theorems(theorems, claims.len()),
        });
    }
    let claim_labels = claims
        .iter()
        .map(|claim| diagnostic_claim_label(function_block, claim))
        .collect::<Vec<_>>();
    let decline = direct_proof.err().unwrap_or(Decline::Shape);
    Err(
        checked_driver_refusal(proof_label.printed(), &claim_labels, decline)
            .at_declaration(function_block.signature().name()),
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn prove_claims_by_implicit_tail(
    expansion_capture: Option<&mut ExpansionCapture>,
    source_path: &str,
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    claims: &[FunctionClaimRef<'_>],
    function_environment: &ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    theorem_environment: &TheoremEnvironment,
    function_source_registry: Arc<FunctionSourceRegistry>,
) -> Result<Vec<VerifiedProgramTheorem>, ClickError> {
    let mut tactics = vec![ProofTactic::SmartExecute];
    if !claims.is_empty() {
        if let Some(split) = entry_type_resource_split(function_block, claims, resource_environment)
        {
            tactics = vec![split];
        }
        tactics.push(ProofTactic::ImplicitSolve);
    }

    let verified = prove_claims_by_tactics(
        expansion_capture,
        source_path,
        function_block,
        parsed_function,
        TacticTarget::Group(claims),
        function_environment,
        spec_definitions,
        resource_environment,
        theorem_environment,
        function_source_registry,
        &tactics,
        ProofTacticSource::GeneratedBy { source_index: 0 },
    )?;
    Ok(verified.theorems)
}

/// The implicit tail's split at entry on a conditional resource the function
/// takes, when a claim reads the entry state: `if c { unfold(R(x)); ... }
/// else { unfold(R(x)); }`, each arm executing to the exit.
///
/// A resource whose body is `if c { owns S(..); }` holds its contents
/// only on one side of `c`. When a claim reads those contents at entry,
/// unfolding there supplies facts that relate those reads to the ones
/// the program makes after a store. Splitting there is one case analysis
/// on the resource's own condition. Expansion writes out both arms,
/// and the closer folds at the exit.
fn entry_type_resource_split(
    function_block: &FunctionBlock,
    claims: &[FunctionClaimRef<'_>],
    resource_environment: &ResourceEnvironment,
) -> Option<ProofTactic> {
    let reads_entry = claims.iter().any(|claim| match claim.clause().ensure() {
        Ensure::Proposition(proposition) => proposition_contains_old_expression(proposition),
        Ensure::Resource(_) => false,
    });
    if !reads_entry {
        return None;
    }
    function_block.requires().iter().find_map(|requirement| {
        let Requirement::Resource(
            resource @ ResourceClause::Declared {
                kind: ResourceKind::Composite,
                name,
                arguments,
                ..
            },
        ) = requirement
        else {
            return None;
        };
        let definition = resource_environment.get(name)?;
        let body = definition.composite_body()?;
        let condition = body.condition()?;
        let [
            inner @ ResourceClause::Declared {
                arguments: fields, ..
            },
        ] = body.contains()
        else {
            return None;
        };
        // A Boolean split cannot bind an enum's payload. Leave its
        // resource folded for a call that takes the whole value. A match
        // supplies the constructor when a proof needs to open it.
        if fields.iter().any(|field| {
            matches!(
                field,
                SyntaxTerm::ProgramExpression(crate::kernel::ProgramExpression::EnumField { .. })
            )
        }) {
            return None;
        }
        if definition.parameters().len() != arguments.len() {
            return None;
        }
        let substitutions = definition
            .parameters()
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| (parameter.name.as_str(), argument.clone()))
            .collect::<BTreeMap<&str, SyntaxTerm>>();
        let condition =
            crate::surface::lowering::substitute_click_proposition(condition, &substitutions)
                .ok()?;
        let inner = crate::surface::verification::substitute_resource_clause_for_summary(
            inner,
            &substitutions,
        )
        .ok()?;
        let mut outer = resource.clone();
        if let ResourceClause::Declared { access, .. } = &mut outer {
            *access = ResourceAccessMode::Own;
        }
        let mut inner = inner;
        if let ResourceClause::Declared { access, .. } = &mut inner {
            *access = ResourceAccessMode::Own;
        }
        Some(ProofTactic::If(ProofIf {
            condition,
            ensuring: None,
            then_tactics: vec![
                ProofTactic::UnfoldResource(outer.clone()),
                ProofTactic::UnfoldResource(inner),
                ProofTactic::SmartExecute,
            ],
            else_tactics: vec![
                ProofTactic::UnfoldResource(outer),
                ProofTactic::SmartExecute,
            ],
        }))
    })
}

/// A written script followed by the implicit tail every script ends with: a
/// closer at a live frontier executes the C that remains, and at function
/// exit it closes what is still open, as the implicit closer does. A script
/// that ends in `match`, `outcomes`, `both` or structural induction ends in
/// its arms, each with its own implicit closer, so nothing is appended after
/// it. The tail of a proof `if` or `cases` runs from the continuation
/// that its live arms reach. An arm that finishes keeps its own proof.
/// Returns whether the tail was appended.
pub(super) fn with_implicit_tail(tactics: &[ProofTactic]) -> (Vec<ProofTactic>, bool) {
    let mut tactics = tactics.to_vec();
    let ends_linearly = !matches!(
        tactics.last(),
        None | Some(
            ProofTactic::ImplicitSolve
                | ProofTactic::Match(_)
                | ProofTactic::CallOutcomes(_)
                | ProofTactic::Both(_)
                | ProofTactic::All(_)
        )
    );
    if ends_linearly {
        tactics.push(ProofTactic::ImplicitSolve);
    }
    (tactics, ends_linearly)
}

/// An explicit grouped proof script. The completed proof unit is accepted
/// directly; retained evidence is serialized only for expansion.
#[allow(clippy::too_many_arguments)]
pub(in crate::surface) fn prove_claims_by_grouped_script(
    expansion_capture: Option<&mut ExpansionCapture>,
    source_path: &str,
    function_block: &FunctionBlock,
    parsed_function: &crate::languages::interface::ImportedFunction,
    claims: &[FunctionClaimRef<'_>],
    function_environment: &ExecutionEnvironment,
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    theorem_environment: &TheoremEnvironment,
    function_source_registry: Arc<FunctionSourceRegistry>,
    tactics: &[ProofTactic],
) -> Result<Vec<VerifiedProgramTheorem>, ClickError> {
    let verified = prove_claims_by_tactics(
        expansion_capture,
        source_path,
        function_block,
        parsed_function,
        TacticTarget::Group(claims),
        function_environment,
        spec_definitions,
        resource_environment,
        theorem_environment,
        function_source_registry,
        tactics,
        ProofTacticSource::SourceSyntax,
    )?;
    Ok(verified.theorems)
}

/// Claim acceptance and presentation are separate. Every closed claim retains
/// a checked proposition, exact resource production, or vacuous checked path.
mod exit_claim {
    use super::*;

    #[derive(Clone, Debug)]
    pub(super) enum ClaimCertificate {
        Claim(Vec<ProofTactic>),
        GroupedTransition,
        ExactCheck,
    }

    #[derive(Clone)]
    enum ClaimEvidence<'e> {
        Proposition(crate::kernel::proof::CheckedProposition),
        Resource(CheckedResourceClaim<'e>),
        Vacuous(&'e CheckedFunctionExecution),
    }

    #[derive(Clone)]
    pub(super) struct ClosedClaim<'e> {
        key: FunctionContractClaimKey,
        path_index: usize,
        certificate: ClaimCertificate,
        evidence: ClaimEvidence<'e>,
    }

    impl ClosedClaim<'_> {
        pub(super) fn claim_tactics(&self) -> &[ProofTactic] {
            match &self.certificate {
                ClaimCertificate::Claim(tactics) => tactics,
                ClaimCertificate::GroupedTransition | ClaimCertificate::ExactCheck => &[],
            }
        }
        /// The kernel evidence this closure gives the claim's goal on the
        /// outcome Proof. A vacuous closure gives none: a path that reaches
        /// an outcome holds its vacuous claims from the start.
        pub(super) fn goal_evidence(&self) -> Option<crate::kernel::proof::ClaimGoalEvidence> {
            use crate::kernel::proof::{ClaimGoalEvidence, ClaimResourceReceipt};
            match &self.evidence {
                ClaimEvidence::Proposition(checked) => {
                    Some(ClaimGoalEvidence::Proposition(checked.clone()))
                }
                ClaimEvidence::Resource(checked) => {
                    Some(ClaimGoalEvidence::Resource(ClaimResourceReceipt {
                        returned_resources: checked.returned_resources().clone(),
                        defers_resource_transition: checked.defers_resource_transition(),
                    }))
                }
                ClaimEvidence::Vacuous(_) => None,
            }
        }
        pub(super) fn validate_for(
            &self,
            execution: &CheckedFunctionExecution,
            path_index: usize,
            key: &FunctionContractClaimKey,
        ) -> Result<(), ClickError> {
            let matches = self.path_index == path_index
                && &self.key == key
                && match &self.evidence {
                    ClaimEvidence::Proposition(_) => true,
                    ClaimEvidence::Resource(checked) => checked.matches(execution, path_index, key),
                    ClaimEvidence::Vacuous(checked) => std::ptr::eq(*checked, execution),
                };
            if matches {
                Ok(())
            } else {
                Err(ClickError::new(
                    "claim closure evidence belongs to a different claim or execution path",
                ))
            }
        }
    }

    #[derive(Clone)]
    pub(super) enum ClaimClosure<'e> {
        Open(Option<ClickError>),
        Closed(ClosedClaim<'e>),
    }
    impl Default for ClaimClosure<'_> {
        fn default() -> Self {
            Self::Open(None)
        }
    }
    impl<'e> ClaimClosure<'e> {
        pub(super) fn is_closed(&self) -> bool {
            matches!(self, Self::Closed(_))
        }
        pub(super) fn closed(&self) -> Option<&ClosedClaim<'e>> {
            match self {
                Self::Closed(closed) => Some(closed),
                _ => None,
            }
        }
        pub(super) fn require_evidence(
            &self,
            execution: &CheckedFunctionExecution,
            path_index: usize,
            key: &FunctionContractClaimKey,
        ) -> Result<&ClosedClaim<'e>, ClickError> {
            let closed = self
                .closed()
                .ok_or_else(|| ClickError::new("claim has no checked completion evidence"))?;
            closed.validate_for(execution, path_index, key)?;
            Ok(closed)
        }
        pub(super) fn last_error(&self) -> Option<&ClickError> {
            match self {
                Self::Open(error) => error.as_ref(),
                _ => None,
            }
        }
        pub(super) fn record_failure(&mut self, message: ClickError) {
            if let Self::Open(error) = self {
                *error = Some(message);
            }
        }

        /// A claim closed inside the proof that earlier deferred tactics
        /// opened. Those tactics are already in the path's surface proof, so
        /// the claim contributes only `tactics`, what followed them.
        pub(super) fn by_continued_proposition(
            key: FunctionContractClaimKey,
            path_index: usize,
            tactics: Vec<ProofTactic>,
            checked: crate::kernel::proof::CheckedProposition,
        ) -> Self {
            Self::proposition(key, path_index, ClaimCertificate::Claim(tactics), checked)
        }

        pub(super) fn by_checked_proposition(
            key: FunctionContractClaimKey,
            path_index: usize,
            certificate: &ProofCertificate,
            checked: crate::kernel::proof::CheckedProposition,
        ) -> Self {
            Self::proposition(
                key,
                path_index,
                ClaimCertificate::Claim(certificate.to_proof_tactics()),
                checked,
            )
        }
        pub(super) fn by_grouped_proposition(
            key: FunctionContractClaimKey,
            path_index: usize,
            _certificate: &ProofCertificate,
            checked: crate::kernel::proof::CheckedProposition,
        ) -> Self {
            Self::proposition(
                key,
                path_index,
                ClaimCertificate::GroupedTransition,
                checked,
            )
        }
        pub(super) fn by_exact_check_completing(
            key: FunctionContractClaimKey,
            path_index: usize,
            checked: crate::kernel::proof::CheckedProposition,
        ) -> Self {
            Self::proposition(key, path_index, ClaimCertificate::ExactCheck, checked)
        }
        fn proposition(
            key: FunctionContractClaimKey,
            path_index: usize,
            certificate: ClaimCertificate,
            checked: crate::kernel::proof::CheckedProposition,
        ) -> Self {
            Self::Closed(ClosedClaim {
                key,
                path_index,
                certificate,
                evidence: ClaimEvidence::Proposition(checked),
            })
        }
        pub(super) fn resource(
            certificate: ClaimCertificate,
            checked: CheckedResourceClaim<'e>,
        ) -> Self {
            Self::Closed(ClosedClaim {
                key: checked.claim_key().clone(),
                path_index: checked.path_index(),
                certificate,
                evidence: ClaimEvidence::Resource(checked),
            })
        }
        /// Vacuity is read only from the kernel-created execution theorem for
        /// this path, never from a caller's boolean or serialized closer.
        pub(super) fn vacuous(
            execution: &'e CheckedFunctionExecution,
            path_index: usize,
            key: FunctionContractClaimKey,
            certificate: ClaimCertificate,
        ) -> Result<Self, ClickError> {
            let path = execution
                .paths()
                .get(path_index)
                .ok_or_else(|| ClickError::new("vacuous claim has no checked path"))?;
            let Proposition::ProgramFunctionVerifies { outcome, .. } =
                implication_body(path.theorem().proposition())
            else {
                return Err(ClickError::new(
                    "vacuous claim has no checked function outcome",
                ));
            };
            if !matches!(
                (&key, outcome),
                (_, FunctionOutcome::VerificationDiverges)
                    | (
                        FunctionContractClaimKey::Ensure(_),
                        FunctionOutcome::Throw { .. }
                    )
                    | (
                        FunctionContractClaimKey::ExceptionalEnsure(_),
                        FunctionOutcome::Return { .. }
                    )
            ) {
                return Err(ClickError::new(
                    "checked outcome does not make this claim vacuous",
                ));
            }
            Ok(Self::Closed(ClosedClaim {
                key,
                path_index,
                certificate,
                evidence: ClaimEvidence::Vacuous(execution),
            }))
        }
    }
}

use exit_claim::{ClaimCertificate, ClaimClosure, ClosedClaim};

/// Contract closing constructs the kernel obligation for this postcondition
/// at the checked outcome. Its evaluation requirements are ordinary proof
/// obligations, and its completion retains the clause it establishes.
fn contract_closing_goal<'a>(
    function: &'a ProgramFunction,
    retained_entry: Option<&crate::kernel::RetainedClosingEntry>,
    target: Option<&FunctionContractClaimTarget>,
    pre_state: &ExecutionState,
    arguments: &[ProgramExpression],
    outcome: &FunctionOutcome,
    assumptions: &PureFactContext,
    return_context: &mut Option<Option<crate::kernel::FunctionEnsureGoalContext<'a>>>,
    claim: Option<FunctionClaimRef<'_>>,
) -> Result<Option<crate::kernel::ContractClaimGoal>, ClickError> {
    // None denotes a structural claim or a proof-local clause of a function
    // without a reusable contract, not a failed postcondition construction.
    // Registered postconditions always return a kernel goal or an error.
    let Some(target) = target else {
        return Ok(None);
    };
    if !matches!(
        target,
        FunctionContractClaimTarget::EnsureProposition(_)
            | FunctionContractClaimTarget::ExceptionalEnsureProposition(_)
    ) {
        return Ok(None);
    }
    // The clause as written names the claim; its position is the caller's
    // claim, which messages around this one already print.
    let claim_label = match claim {
        Some(claim @ FunctionClaimRef::Ensure(..)) => {
            format!("ensures {}", diagnostic_claim_statement(&claim))
        }
        Some(claim @ FunctionClaimRef::ExceptionalEnsure(..)) => {
            format!("exceptional ensures {}", diagnostic_claim_statement(&claim))
        }
        None => format!("a postcondition of `{}`", function.name()),
    };
    let mut goals = match target {
        FunctionContractClaimTarget::EnsureProposition(contract_index) => return_context
            .get_or_insert_with(|| {
                crate::instrumentation::measure_operation(
                    function.name(),
                    "explicit return closer",
                    "return claim state preparation",
                    || match retained_entry {
                        Some(entry) => {
                            crate::kernel::FunctionEnsureGoalContext::from_retained_entry(
                                function,
                                entry,
                                outcome,
                                assumptions,
                            )
                        }
                        None => crate::kernel::FunctionEnsureGoalContext::new(
                            function,
                            pre_state,
                            arguments,
                            outcome,
                            assumptions,
                        ),
                    },
                )
            })
            .as_ref()
            .ok_or_else(|| {
                ClickError::new(
                    "contract closing could not construct the postcondition's entry and exit views",
                )
                .with_kind(ClickErrorKind::Internal)
            })?
            .goals(*contract_index)
            .map_err(|reason| closing_goal_error(&format!("`{claim_label}`"), reason))?,
        FunctionContractClaimTarget::ExceptionalEnsureProposition(contract_index) => {
            match retained_entry {
                Some(entry) => crate::kernel::program_function_exceptional_ensure_goals_from_entry(
                    function,
                    *contract_index,
                    entry,
                    outcome,
                    assumptions,
                ),
                None => crate::kernel::program_function_exceptional_ensure_goals(
                    function,
                    *contract_index,
                    pre_state,
                    arguments,
                    outcome,
                    assumptions,
                ),
            }
            .map_err(|reason| closing_goal_error(&format!("`{claim_label}`"), reason))?
        }
        _ => return Ok(None),
    };
    if goals.is_empty() {
        return Err(ClickError::new(format!(
            "contract closing could not evaluate `{claim_label}` at this outcome",
        ))
        .with_proof_refusal(ProofRefusal::IncompleteProof));
    }
    if goals.len() != 1 {
        return Err(ClickError::new(format!(
            "contract closing produced {} evaluation paths for `{claim_label}`; establish the selecting condition before closing this claim",
            goals.len(),
        )).with_proof_refusal(ProofRefusal::IncompleteProof));
    }
    Ok(goals.pop())
}

fn closing_goal_error(claim: &str, reason: crate::kernel::EnsureGoalRefusal) -> ClickError {
    use crate::kernel::{EnsureGoalRefusal, ExecutionLimit};
    let diagnostic = ClickError::new(format!("contract closing for {claim}: {reason}"));
    match reason {
        EnsureGoalRefusal::MissingClause(_)
        | EnsureGoalRefusal::MissingExceptionalClause(_)
        | EnsureGoalRefusal::EntryUnavailable
        | EnsureGoalRefusal::ExpectedThrow
        | EnsureGoalRefusal::Stopped(
            ExecutionLimit::Deadline
            | ExecutionLimit::ExpressionSteps
            | ExecutionLimit::StatementSteps
            | ExecutionLimit::FunctionCalls
            | ExecutionLimit::LoopUnrolls
            | ExecutionLimit::KernelVariables { .. }
            | ExecutionLimit::MatchBinderVariables { .. }
            | ExecutionLimit::ExecutionIdentityBesideLiveState
            | ExecutionLimit::QuantifierDoesNotClose,
        ) => diagnostic.with_kind(ClickErrorKind::Internal),
        EnsureGoalRefusal::Stopped(
            ExecutionLimit::GuardedConjunctionTooLong
            | ExecutionLimit::SymbolicPointerConditional
            | ExecutionLimit::UnsupportedMatchArmResult { .. }
            | ExecutionLimit::PointerWordCallArgument
            | ExecutionLimit::WidenedMatchOperand
            | ExecutionLimit::MemoryReadInSignedWideReading
            | ExecutionLimit::UnsupportedPureFunctionResult(_),
        ) => diagnostic.with_kind(ClickErrorKind::Unsupported),
        EnsureGoalRefusal::Stopped(
            ExecutionLimit::BoolArithmetic
            | ExecutionLimit::BoolComparedWithInteger
            | ExecutionLimit::BoolOrdered
            | ExecutionLimit::PureFunctionArity { .. }
            | ExecutionLimit::PureFunctionArgumentType(_)
            | ExecutionLimit::IntegerConversionOutOfRange(_)
            | ExecutionLimit::MixedBoolArms
            | ExecutionLimit::LoopIterationsUnbound,
        ) => diagnostic.with_proof_refusal(ProofRefusal::Contract),
        EnsureGoalRefusal::Unavailable(_)
        | EnsureGoalRefusal::Stopped(
            ExecutionLimit::Paths
            | ExecutionLimit::ResourceFieldInstanceUnavailable
            | ExecutionLimit::AuthorityCountNeedsExactPointer
            | ExecutionLimit::AuthorityCountNeedsResolvedMember
            | ExecutionLimit::AuthorityCountNeedsOwnership
            | ExecutionLimit::AuthorityCountLentToWorker
            | ExecutionLimit::AuthorityCountPendingLockedWorker
            | ExecutionLimit::DisjunctionRightUndefined,
        ) => diagnostic.with_proof_refusal(ProofRefusal::IncompleteProof),
    }
}

/// The retained contract judgment for an explicit closer. Definition
/// exposure happens through local proof steps inside that judgment.
fn contract_closing_goal_forms<'a>(
    function: &'a ProgramFunction,
    retained_entry: Option<&crate::kernel::RetainedClosingEntry>,
    target: Option<&FunctionContractClaimTarget>,
    pre_state: &ExecutionState,
    arguments: &[ProgramExpression],
    outcome: &FunctionOutcome,
    assumptions: &PureFactContext,
    return_context: &mut Option<Option<crate::kernel::FunctionEnsureGoalContext<'a>>>,
    claim: Option<FunctionClaimRef<'_>>,
) -> Result<Vec<Option<crate::kernel::ContractClaimGoal>>, ClickError> {
    crate::instrumentation::measure_operation(
        function.name(),
        "explicit return closer",
        "return claim goal lowering",
        || {
            contract_closing_goal(
                function,
                retained_entry,
                target,
                pre_state,
                arguments,
                outcome,
                assumptions,
                return_context,
                claim,
            )
        },
    )
    .map(|form| vec![form])
}

/// Requires the checked outcome from which contract closing opens its goals.
fn required_outcome<'p, 'a>(root: &'p Option<Proof<'a>>) -> Result<&'p Proof<'a>, ClickError> {
    root.as_ref()
        .ok_or_else(|| ClickError::new("operation requires a retained outcome Proof"))
}

fn focus_claim_goal<'a>(
    root: &Proof<'a>,
    kernel_goal: Option<crate::kernel::ContractClaimGoal>,
    source_key: &FunctionContractClaimKey,
    surface_goal: &SyntaxProposition,
) -> Result<Proof<'a>, ClickError> {
    match kernel_goal {
        Some(goal) => root.driver().open_contract_claim(&goal, surface_goal),
        // Structural claims and proof-local clauses have no reusable kernel
        // postcondition. A failed registered postcondition construction is an
        // Err and cannot reach this path.
        None => root.focus_source_contract_claim(source_key, surface_goal),
    }
}

/// Which claim proof a step is applied to: the proof a `rewrite` left the
/// claim on, or a goal freshly focused from the outcome Proof.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ClaimProofOrigin {
    Rewritten,
    Fresh,
}

/// A step that applied to a claim, with the certificate it adds to the claim
/// proof it continued.
struct ClaimStepApplied<'a> {
    proof: Proof<'a>,
    certificate: ProofCertificate,
}

/// A step that applied to none of a claim's goals. `error` is the last
/// refusal, if any goal was tried.
struct ClaimStepMiss {
    error: Option<ClickError>,
    origin: ClaimProofOrigin,
}

/// Applies one written step to a proposition claim. A claim a `rewrite` left
/// on its own proof is continued there and nowhere else, after that proof
/// takes up the outcome's current state from `root`. Otherwise each
/// candidate goal is focused from `root` in turn until the step applies.
/// `step` returns an outer error to abort the tactic, and an inner one to
/// refuse the goal it was given.
fn apply_claim_step<'a>(
    rewritten: Option<&(Proof<'a>, ProofCheckpoint<'a>)>,
    root: Option<&Proof<'a>>,
    source_key: &FunctionContractClaimKey,
    surface_goal: &SyntaxProposition,
    candidates: impl FnOnce() -> Result<Vec<Option<crate::kernel::ContractClaimGoal>>, ClickError>,
    step: impl Fn(&Proof<'a>, ClaimProofOrigin) -> Result<Result<Proof<'a>, ClickError>, ClickError>,
) -> Result<Result<ClaimStepApplied<'a>, ClaimStepMiss>, ClickError> {
    if let Some((rewritten, checkpoint)) = rewritten {
        let rewritten = match root {
            Some(root) => rewritten.refresh_outcome_from(root)?,
            None => rewritten.clone(),
        };
        return match step(&rewritten, ClaimProofOrigin::Rewritten)? {
            Ok(proof) => Ok(Ok(ClaimStepApplied {
                certificate: proof.certificate_since(checkpoint)?,
                proof,
            })),
            Err(error) => {
                check_verification_deadline()?;
                Ok(Err(ClaimStepMiss {
                    error: Some(error),
                    origin: ClaimProofOrigin::Rewritten,
                }))
            }
        };
    }
    let candidates = candidates()?;
    let Some(root) = root else {
        return Ok(Err(ClaimStepMiss {
            error: None,
            origin: ClaimProofOrigin::Fresh,
        }));
    };
    let mut last_error = None;
    for goal in candidates {
        let focused = match goal {
            Some(goal) => root.driver().open_contract_claim(&goal, surface_goal)?,
            None => root.focus_source_contract_claim(source_key, surface_goal)?,
        };
        match step(&focused, ClaimProofOrigin::Fresh)? {
            Ok(proof) => {
                return Ok(Ok(ClaimStepApplied {
                    certificate: proof.certificate(),
                    proof,
                }));
            }
            Err(error) => last_error = Some(error),
        }
    }
    check_verification_deadline()?;
    Ok(Err(ClaimStepMiss {
        error: last_error,
        origin: ClaimProofOrigin::Fresh,
    }))
}

/// Starts a result-aware proof for the same claim the ordinary closers focus.
fn begin_outcome_claim_proof<'a>(
    outcome_root: &Proof<'a>,
    function: &ProgramFunction,
    pre_state: &ExecutionState,
    arguments: &[ProgramExpression],
    outcome: &FunctionOutcome,
    claims: &[FunctionClaimRef<'_>],
    rewrite_claim_equalities: &[Vec<SyntaxProposition>],
    tactic: &str,
) -> Result<(usize, SyntaxProposition, Proof<'a>), ClickError> {
    let (claim_index, surface_goal) = focused_proposition_claim(outcome_root, claims, tactic)?;
    let claim_key = claims[claim_index].key();
    let kernel_goal = contract_closing_goal(
        function,
        outcome_root
            .execution_context()
            .and_then(|context| context.constants.entry_context.as_ref())
            .map(|entry| entry.cases.closing_entry()),
        outcome_root
            .claim_goals()
            .and_then(|goals| goals.target(&claim_key)),
        pre_state,
        arguments,
        outcome,
        outcome_root.facts().assumptions(),
        &mut None,
        Some(claims[claim_index]),
    )?;
    let mut proof = focus_claim_goal(outcome_root, kernel_goal, &claim_key, surface_goal)?;
    for equality in &rewrite_claim_equalities[claim_index] {
        proof = proof
            .driver()
            .apply_step(ProofStep::Rewrite(equality.clone()))?;
    }
    Ok((claim_index, surface_goal.clone(), proof))
}

/// Closes one proposition claim from the outcome Proof by the direct logical
/// closure: the implicit closer of a claim with no `by` block. Rewrites and
/// applied as an explicit claim body would apply them. A
/// goal the fixed-state lowering cannot express, or that the closure does not
/// reach, is a miss; only a deadline is an error.
/// The implicit closer of a proposition claim: the claim goal is the
/// kernel's lowering of the contract ensure at the outcome, closed by the
/// direct logical closure or, when that does not apply, by the smart `close()`
/// search whose certificate is checked like an explicit one. Either way the
/// completion retains the contract claim it proves. When neither closes the
/// claim the reason names what stood in the way: the goal's lowering, a
/// rewrite that did not apply, or the goal left unclosed with the sides it
/// evaluated to and the checked proof context. The context is reported, not a
/// guess at which step was missing.
#[allow(clippy::too_many_arguments)]
/// How far [`close_claim_directly_from_outcome`] searches for a closure.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ClaimClosureSearch<'p> {
    /// Explain why the claim is open without searching.
    None,
    /// `deduce`: only the listed premises.
    Restricted(&'p [SyntaxProposition]),
    /// The direct logical closure, then `close()`.
    Solve,
}

fn close_claim_directly_from_outcome<'a>(
    outcome_root: &Proof<'a>,
    function: &ProgramFunction,
    claim: &FunctionClaimRef<'_>,
    pre_state: &ExecutionState,
    outcome: &FunctionOutcome,
    surface_goal: &SyntaxProposition,
    rewrite_equalities: &[SyntaxProposition],
    claim_label: &str,
    path_index: usize,
    entry_facts: &(impl PropositionSource + ?Sized),
    execution_paths: &[crate::kernel::FunctionExecutionCandidate],
    parameter_binding: ParameterBinding<'_>,
    spec_definitions: SpecDefinitions<'_>,
    // How far to search before explaining a failure. An explicit closer's
    // failure explanation has already searched and must not search again.
    closure_search: ClaimClosureSearch<'_>,
    failed_attempt: Option<&Proof<'a>>,
) -> Result<Result<Proof<'a>, ClickError>, ClickError> {
    let surface = describe_click_proposition(surface_goal);
    let subject = || claim_failure_subject(claim, claim_label);
    let failure = |reason: String| {
        Ok(Err(ClickError::new(format!(
            "`ensures {surface}` failed for {} path {path_index}: {reason}",
            subject()
        ))))
    };
    if !claim.applies_to(outcome) {
        return failure(describe_function_outcome(outcome, parameter_binding));
    }
    let root = failed_attempt.unwrap_or(outcome_root).clone();
    let kernel_goal = failed_attempt
        .is_none()
        .then(|| {
            contract_closing_goal(
                function,
                root.execution_context()
                    .and_then(|context| context.constants.entry_context.as_ref())
                    .map(|entry| entry.cases.closing_entry()),
                root.claim_goals()
                    .and_then(|goals| goals.target(&claim.key())),
                pre_state,
                parameter_binding.arguments,
                outcome,
                root.facts().assumptions(),
                &mut None,
                Some(*claim),
            )
        })
        .transpose()?
        .flatten();
    let listed_goal = failed_attempt
        .and_then(Proof::goal)
        .cloned()
        .or_else(|| kernel_goal.as_ref().map(|goal| goal.proposition().clone()));
    let mut proof = if let Some(failed) = failed_attempt {
        failed.clone()
    } else {
        match focus_claim_goal(&root, kernel_goal, &claim.key(), surface_goal) {
            Ok(proof) => proof,
            Err(error) => {
                check_verification_deadline()?;
                // A missed domain is an ordinary open proof obligation. Keep
                // its exact goal and checked context through the claim wrapper;
                // converting it to a summary string loses both in the report.
                let reason = if error.unresolved_requirement().is_some() {
                    format!("unclosed goal: {surface}")
                } else {
                    "could not lower the claim goal".to_string()
                };
                return Ok(Err(error
                    .with_context(format!(
                        "`ensures {surface}` failed for {} path {path_index}: {reason}",
                        subject()
                    ))
                    .with_failing_path(path_index)));
            }
        }
    };
    if failed_attempt.is_none() {
        for equality in rewrite_equalities {
            proof = match proof
                .driver()
                .apply_step(ProofStep::Rewrite(equality.clone()))
            {
                Ok(next) => next,
                Err(error) => {
                    check_verification_deadline()?;
                    return failure(format!(
                        "rewrite `{}` did not apply: {}",
                        describe_click_proposition(equality),
                        error.raw_summary()
                    ));
                }
            };
        }
    }
    let mut search = super::attempt::search_scope("claim outcome closure");
    if let ClaimClosureSearch::Restricted(premises) = closure_search {
        let selected = crate::surface::proof::ProofSearch::try_deduce(&(proof), premises);
        check_verification_deadline()?;
        if let Some(completed) = selected
            && completed.is_complete()
        {
            search.succeed();
            return Ok(Ok(completed));
        }
    } else if closure_search != ClaimClosureSearch::None {
        if let Some(completed) =
            crate::surface::proof::ProofSearch::try_direct_logical_closure(&(proof))?
            && completed.is_complete()
        {
            search.succeed();
            return Ok(Ok(completed));
        }
        if let Some(completed) = crate::surface::proof::ProofSearch::try_solve_closure(&(proof))?
            && completed.is_complete()
        {
            search.succeed();
            return Ok(Ok(completed));
        }
        check_verification_deadline()?;
    }
    check_verification_deadline()?;
    // One label set for the whole report: a read of the outcome state is
    // the bare place, a read of the entry memory is `old(...)`, and any
    // other memory a value reads is a `<state A>` defined after the context.
    let mut labels =
        crate::surface::proof_diagnostics::render::MemoryStateLabels::naming(parameter_binding);
    if let FunctionOutcome::Return { state, .. } | FunctionOutcome::Throw { state, .. } = outcome {
        labels.register_current_state(state);
    }
    if let Some(view) = proof.outcome_fixed_state_view() {
        labels.register_scope_names(view.fixed_state.recorded_states.scope_names());
    }
    if let FunctionOutcome::Return { value, .. } = outcome {
        labels.source_retained_result(value);
    }
    // A value the outcome state no longer names may be what a local held
    // at a statement boundary this path recorded, which an `ensures` cites
    // as `at(region(N).entry, x)`.
    if let Some(view) = proof.outcome_fixed_state_view() {
        super::proof_object::register_recorded_state_names(
            &mut labels,
            view.fixed_state.recorded_states,
        );
    }
    // A comparison reports what each side evaluates to at the outcome, by
    // the same kernel evaluation every proof-side expression gets. Two
    // distinct load variables over one address render identically, so that
    // case names the surface spellings and which state each reads.
    let evaluated_sides = match (surface_goal, outcome) {
        (
            SyntaxProposition::Comparison { left, right, .. },
            FunctionOutcome::Return { value, state },
        ) => {
            let values = parameter_values(parameter_binding).unwrap_or_default();
            let array_refs = array_refs_for_parameters(
                parameter_binding.parameters,
                &values,
                &state.program_point(),
            );
            let evaluate = |expression: &SyntaxTerm| {
                evaluate_fixed_state_program_value(
                    expression,
                    root.facts().assumptions(),
                    ContractEnvironment::new(&values, &array_refs)
                        .with_parameters(parameter_binding),
                    Default::default(),
                    FixedStateFrame::new(pre_state, state, None, &RecordedStates::new())
                        .with_retained_result(value),
                    spec_definitions,
                    &BTreeSet::new(),
                )
                .ok()
                // What a read of a stored cell evaluates to is the value
                // stored there (the read-over-write authority).
                .map(crate::kernel::read_over_write_execution_value)
                .map(StoredProgramValue::from)
            };
            match (evaluate(left), evaluate(right)) {
                (Some(kernel_left), Some(kernel_right)) => {
                    let rendered_left =
                        crate::surface::proof_diagnostics::render::source_stored_value(
                            &kernel_left,
                            &mut labels,
                        );
                    let rendered_right =
                        crate::surface::proof_diagnostics::render::source_stored_value(
                            &kernel_right,
                            &mut labels,
                        );
                    // Two reads of one address of different kinds are two
                    // values whatever happened in between: say that, and not
                    // which state or store set them apart.
                    if let Some(mismatch) = crate::surface::diagnostics::describe_load_kind_mismatch(
                        &kernel_left,
                        &kernel_right,
                        parameter_binding,
                        Some(root.facts().assumptions()),
                    ) {
                        format!(
                            "; left side evaluated to {rendered_left}, right side evaluated to \
                             {rendered_right}; {mismatch}"
                        )
                    } else {
                        // Which state a side reads, as the reader would name it.
                        // Both branches below need it: one to say the two sides
                        // read different states, the other to say what a value
                        // may have changed *since*.
                        let state_role = |expression: &SyntaxTerm| {
                            if contains_old_expression(expression) {
                                "function entry"
                            } else if contains_at_expression(expression) {
                                "a recorded state"
                            } else {
                                "the outcome state"
                            }
                        };
                        if crate::surface::diagnostics::same_cell_at_different_points(
                            &kernel_left,
                            &kernel_right,
                        ) {
                            let surface_left = describe_contract_expression(left);
                            let surface_right = describe_contract_expression(right);
                            // Each side's memory, named by the point its read
                            // is recorded at. A side whose point has no
                            // retained name is described by the state its
                            // spelling reads.
                            let recorded = proof
                                .outcome_fixed_state_view()
                                .map(|view| view.fixed_state.recorded_states);
                            let scope = recorded
                                .map(|recorded| recorded.scope_names().clone())
                                .unwrap_or_default();
                            let read_memory = |value: &StoredProgramValue| {
                                crate::surface::diagnostics::describe_read_memory(
                                    value,
                                    pre_state.observation_point_id(),
                                    state.observation_point_id(),
                                    recorded,
                                )
                            };
                            let (left_role, right_role, program_point_note) = match (
                                read_memory(&kernel_left),
                                read_memory(&kernel_right),
                            ) {
                                (Some(left_memory), Some(right_memory)) => {
                                    let note = if left_memory == right_memory {
                                        format!(
                                            "`{surface_left}` and `{surface_right}` both read {}",
                                            left_memory.memory
                                        )
                                    } else {
                                        format!(
                                            "`{surface_left}` reads {}; `{surface_right}` reads {}",
                                            left_memory.memory, right_memory.memory
                                        )
                                    };
                                    (left_memory.since, right_memory.since, note)
                                }
                                _ => {
                                    let left_role = state_role(left);
                                    let right_role = state_role(right);
                                    let note = if left_role == right_role {
                                        format!(
                                            "`{surface_left}` and `{surface_right}` both read {left_role}"
                                        )
                                    } else {
                                        format!(
                                            "`{surface_left}` reads {left_role}, `{surface_right}` reads {right_role}"
                                        )
                                    };
                                    (left_role.to_string(), right_role.to_string(), note)
                                }
                            };
                            // Both sides read one address at two program points,
                            // which is the resource tracker's question: it names
                            // the step in between that broke the chain.
                            let tracked = describe_two_sided_version_mismatch(
                                &kernel_left,
                                &kernel_right,
                                &left_role,
                                &right_role,
                                parameter_binding,
                                &scope,
                            )
                            .map(|mismatch| format!("; {mismatch}"))
                            .unwrap_or_default();
                            format!(
                                "; the two sides read the same address in different memory states ({program_point_note}){tracked}"
                            )
                        } else {
                            // A side still standing as a load did not survive the
                            // body. The tracker names the step its walk stopped
                            // at: the repair is a resource or a `separate`, not
                            // another tactic.
                            // A side that is a model field did not survive either,
                            // and its versions are values in two saved states
                            // rather than points on the memory history, so the
                            // tracker is asked about the two states this claim
                            // compares.
                            let scope = proof
                                .outcome_fixed_state_view()
                                .map(|view| view.fixed_state.recorded_states.scope_names().clone())
                                .unwrap_or_default();
                            let model_field = |value: &StoredProgramValue, role: &str| {
                                describe_model_field_mismatch(
                                    value,
                                    state,
                                    pre_state,
                                    if role == "the outcome state" {
                                        "function entry"
                                    } else {
                                        role
                                    },
                                    parameter_binding,
                                    &scope,
                                )
                            };
                            // A separation the path already states is not
                            // offered again as the repair.
                            let stated_facts = root.facts().propositions().collect::<Vec<_>>();
                            let recorded = proof
                                .outcome_fixed_state_view()
                                .map(|view| view.fixed_state.recorded_states);
                            let unseparated =
                                crate::surface::diagnostics::describe_pointer_provenance_mismatch(
                                    &kernel_left,
                                    &kernel_right,
                                    pre_state.observation_point_id(),
                                    state.observation_point_id(),
                                    recorded,
                                    parameter_binding,
                                )
                                .or_else(|| {
                                    describe_read_address_mismatch(
                                        &kernel_left,
                                        &kernel_right,
                                        parameter_binding,
                                    )
                                })
                                .map(|mismatch| format!("; {mismatch}"))
                                .or_else(|| {
                                    describe_unseparated_write(
                                        &kernel_left,
                                        &stated_facts,
                                        parameter_binding,
                                        &scope,
                                    )
                                })
                                .or_else(|| {
                                    describe_unseparated_write(
                                        &kernel_right,
                                        &stated_facts,
                                        parameter_binding,
                                        &scope,
                                    )
                                })
                                .or_else(|| {
                                    model_field(&kernel_left, state_role(left))
                                        .or_else(|| model_field(&kernel_right, state_role(right)))
                                        .map(|mismatch| format!("; {mismatch}"))
                                })
                                .unwrap_or_default();
                            format!(
                                "; left side evaluated to {rendered_left}, right side evaluated to {rendered_right}{unseparated}"
                            )
                        }
                    }
                }
                _ => String::new(),
            }
        }
        _ => String::new(),
    };
    // Which checked step is missing is not knowable here, so the diagnostic
    // also reports the checked proof context every other failure path
    // reports, rather than guessing at the absent reasoning.
    let resource_facts: &[ResourceFact] = match outcome {
        FunctionOutcome::Return { state, .. } | FunctionOutcome::Throw { state, .. } => {
            state.resources().facts()
        }
        FunctionOutcome::VerificationDiverges
        | FunctionOutcome::UndefinedBehavior(_)
        | FunctionOutcome::RuntimeError(_) => &[],
    };
    // The pure facts listed are those bearing on the goal, so a premise the
    // closure lacked is not pushed past the item limit by unrelated ones.
    let path_facts = root.facts().propositions().cloned().collect::<Vec<_>>();
    let context = describe_goal_proof_context(
        listed_goal.as_ref(),
        &path_facts,
        &path_case_facts(entry_facts, execution_paths, path_index),
        resource_facts,
        &mut labels,
        &|fact| proof.round_trip_source_text(fact),
    );
    // A read of a cell a store dropped after the store search missed names
    // that store and the fact that keeps the cell.
    let store_separation_miss = listed_goal
        .as_ref()
        .and_then(|goal| proof.store_separation_miss_for_goal(goal))
        .map(|(miss, _)| {
            format!(
                "\n{}",
                crate::surface::proof::smart_closures::describe_recorded_store_separation_miss(
                    &miss,
                    root.facts(),
                )
            )
        })
        .unwrap_or_default();
    let error = proof.step_error(format!(
        "`ensures {surface}` failed for {} path {path_index}: unclosed goal: {surface}{evaluated_sides}{store_separation_miss}\n{context}", subject()
    ));
    let refusal = match closure_search {
        ClaimClosureSearch::None => crate::surface::ProofRefusal::IncompleteProof,
        ClaimClosureSearch::Restricted(_) | ClaimClosureSearch::Solve => {
            crate::surface::ProofRefusal::UnsuccessfulSearch
        }
    };
    Ok(Err(error
        .with_proof_refusal(refusal)
        .with_search_failures(search.finish())
        .with_failing_path(path_index)))
}

/// The conditions that make one execution path the case it is: each C
/// branch condition, implicit-tail case split, and proof `if` case that sets
/// its checked path apart from another -- a condition fact of
/// `paths[path_index]` that some other path lacks. A fact the execution
/// started from -- an entry `requires`, or a `have` before the first step --
/// is never among them: every path has it.
fn path_case_facts(
    entry_facts: &(impl PropositionSource + ?Sized),
    paths: &[crate::kernel::FunctionExecutionCandidate],
    path_index: usize,
) -> Vec<Proposition> {
    use std::collections::BTreeSet;
    fn is_condition(fact: &Proposition) -> bool {
        match fact {
            Proposition::ConditionIs(..) => true,
            Proposition::Not(inner) => is_condition(inner),
            Proposition::And(left, right)
            | Proposition::Or(left, right)
            | Proposition::Implies(left, right) => is_condition(left) && is_condition(right),
            _ => false,
        }
    }
    let Some(path) = paths.get(path_index) else {
        return Vec::new();
    };
    // An entry conjunction is assumed conjunct by conjunct.
    let mut entry = BTreeSet::new();
    let mut pending = entry_facts.propositions().collect::<Vec<_>>();
    while let Some(fact) = pending.pop() {
        if let Proposition::And(left, right) = fact {
            pending.push(left);
            pending.push(right);
        }
        entry.insert(fact);
    }
    let others = paths
        .iter()
        .enumerate()
        .filter(|(index, _)| *index != path_index)
        .map(|(_, other)| {
            other
                .facts()
                .iter()
                .map(|fact| fact.proposition())
                .collect::<BTreeSet<_>>()
        })
        .collect::<Vec<_>>();
    let mut listed = BTreeSet::new();
    let mut cases = Vec::new();
    for fact in path.facts().iter().map(|fact| fact.proposition()) {
        if is_condition(fact)
            && !entry.contains(fact)
            && others.iter().any(|other| !other.contains(fact))
            && listed.insert(fact)
        {
            cases.push(fact.clone());
        }
    }
    cases
}

/// Serializes retained checked Proof lineage as surface steps. This is a
/// structural serialization, not a semantic search or reconstruction.
fn surface_steps_from_checked_proof(proof: &Proof<'_>) -> Result<Vec<ProofStep>, ClickError> {
    ProofCertificate::from_steps(proof.certificate().steps().to_vec())
        .map(ProofCertificate::into_steps)
}

pub(super) fn proof_case_fact_conflicts(
    fact: &Proposition,
    assumptions: &PureFactContext,
) -> Result<bool, ()> {
    let conflicts = fact_conflicts_with_assumptions(fact, assumptions);
    if conflicts && crate::kernel::pure_fact_context_is_inconsistent(assumptions) {
        return Err(());
    }
    Ok(conflicts)
}

/// One claim's own proof after execution, opened by a goal refinement and
/// continued by the tactics after it.
struct OpenedClaimProof<'a> {
    claim_index: usize,
    surface_goal: SyntaxProposition,
    proof: Proof<'a>,
    /// An `intro` opened a scope: a later `have` extends this proof, and a
    /// closer that does not apply to it is read against the claims instead.
    /// A proof only `witness` opened commits to that
    /// choice, so a closer that does not apply to it is an error: reading it
    /// against the claims could close one without the witness.
    introduces_scope: bool,
}

impl<'a> OpenedClaimProof<'a> {
    fn with_proof(&self, proof: Proof<'a>) -> Self {
        Self {
            claim_index: self.claim_index,
            surface_goal: self.surface_goal.clone(),
            proof,
            introduces_scope: self.introduces_scope,
        }
    }

    /// Whether a closer that does not apply here is read against the claims.
    fn falls_back_on_miss(&self) -> bool {
        self.introduces_scope
    }
}

/// The root each claim of an outcome path is focused from: the path's
/// evolving outcome `Proof`. A path that returned always has one; a path
/// that threw, diverged or failed may have none.
fn outcome_claim_root<'a>(
    outcome_proof: &Option<Proof<'a>>,
    outcome: &FunctionOutcome,
    proof_label: &str,
    path_index: usize,
) -> Result<Option<Proof<'a>>, ClickError> {
    match (outcome_proof.as_ref(), outcome) {
        (Some(evolving), _) => Ok(Some(evolving.clone())),
        (None, FunctionOutcome::Return { .. }) => Err(ClickError::new(format!(
            "`{proof_label}` path {path_index}: missing retained outcome Proof"
        ))),
        (
            None,
            FunctionOutcome::Throw { .. }
            | FunctionOutcome::VerificationDiverges
            | FunctionOutcome::UndefinedBehavior(_)
            | FunctionOutcome::RuntimeError(_),
        ) => Ok(None),
    }
}

/// Plans the certificate a post-execution `arithmetic using` cites on a
/// fresh claim goal and applies it. The outer error refuses the step: a
/// premise that does not lower or is not exactly available. The inner
/// result is the step's own outcome.
fn apply_post_execution_arithmetic_using<'a>(
    focused: &Proof<'a>,
    surface_premises: &[SyntaxProposition],
) -> Result<Result<Proof<'a>, ClickError>, ClickError> {
    let kernels = surface_premises
        .iter()
        .map(|premise| {
            focused.lower_cited_surface_proposition(premise, "post-execution arithmetic premise")
        })
        .collect::<Result<Vec<_>, _>>()?;
    for (premise_index, premise) in kernels.iter().enumerate() {
        if !focused
            .facts()
            .listed_premise_available(premise, &[], false)
        {
            return Err(focused.step_error(format!(
                "post-execution `deduce` premise {premise_index} is not exactly available"
            )));
        }
    }
    Ok((|| -> Result<_, ClickError> {
        let goal = focused.goal().ok_or_else(|| {
            focused.step_error("post-execution arithmetic requires a proposition goal")
        })?;
        let surface_goal = &focused.goal_spelling().ok_or_else(|| {
            focused.step_error("post-execution arithmetic requires a source goal")
        })?;
        let pairs = kernels
            .into_iter()
            .zip(surface_premises.iter().cloned())
            .collect::<Vec<_>>();
        let kernel_premises = pairs
            .iter()
            .map(|(kernel, _)| kernel.clone())
            .collect::<Vec<_>>();
        if crate::kernel::proof::arithmetic_special::signed_definedness_query(goal).is_some() {
            return crate::surface::proof::ProofSearch::try_restricted_signed_definedness_closure(
                focused, &pairs,
            )?
            .ok_or_else(|| {
                focused
                    .step_error("post-execution signed definedness needs explicit operand bounds")
            });
        }
        use crate::surface::checking::ArithmeticPlan;
        let plan = crate::surface::checking::arithmetic_plans(goal, &kernel_premises, false)
            .next()
            .ok_or_else(|| {
                focused.step_error("post-execution arithmetic step could not be constructed")
            })?;
        match plan {
            ArithmeticPlan::Special(plan) => {
                let certificate = crate::surface::checking::special_plan_to_surface(
                    &plan,
                    surface_premises,
                    surface_goal,
                );
                let plan = &certificate;
                return crate::surface::proof::ProofSearch::apply_specialized_composition(
                    focused, plan,
                )?
                .ok_or_else(|| {
                    focused.step_error(
                        "post-execution specialized arithmetic needs explicit intermediate facts",
                    )
                });
            }
            ArithmeticPlan::IntegerAffine(plan) => {
                let retained_state = surface_program_point_selector(surface_goal);
                let integer_pairs = if let Some(selector) = retained_state {
                    pairs
                        .iter()
                        .map(|(kernel, surface)| {
                            surface_at_program_point(surface, &selector)
                                .map(|anchored| (kernel.clone(), anchored))
                        })
                        .collect::<Result<Vec<_>, _>>()
                        .map_err(|error| {
                            focused.step_error(format!(
                                "post-execution Integer premise state could not be serialized: {error}"
                            ))
                        })?
                } else {
                    pairs.clone()
                };
                if let Some(closed) = attempt::candidate_outcome(
                    crate::surface::proof::ProofSearch::apply_integer_composition(
                        focused,
                        &plan,
                        &integer_pairs,
                        surface_goal,
                        &[],
                    ),
                )?
                .flatten()
                {
                    return Ok(closed);
                }
                Err(focused
                    .step_error("post-execution Integer arithmetic needs an ordinary composition"))
            }
            ArithmeticPlan::SignedInt32(plan) => {
                let certificate = focused
                    .signed_plan_to_surface(&plan, &pairs, surface_goal)
                    .ok_or_else(|| {
                        focused.step_error(
                            "post-execution signed arithmetic step could not be transcribed",
                        )
                    })?;
                return crate::surface::proof::ProofSearch::apply_signed_interval_composition(
                    focused,
                    &certificate,
                )?
                .ok_or_else(|| {
                    focused.step_error(
                        "post-execution signed arithmetic needs explicit intermediate bounds",
                    )
                });
            }
        }
    })())
}

/// Supplies missing ordinary output tokens with the same checked step that
/// expansion will write at the return.
fn prepare_produced_tokens<'a>(
    function: &ProgramFunction,
    claims: &[FunctionClaimRef<'_>],
    closures: &[ClaimClosure<'_>],
    outcome: &mut FunctionOutcome,
    outcome_proof: &mut Option<Proof<'a>>,
    surface_closers: &mut Vec<ProofTactic>,
) -> Result<(), ClickError> {
    if function.resource_constructors().is_empty() || super::proof_object::implicit_solve_disabled()
    {
        return Ok(());
    }
    for (claim, closure) in claims.iter().zip(closures) {
        if closure.is_closed()
            || !matches!(claim.key(), FunctionContractClaimKey::Ensure(_))
            || claim.clause().borrowed()
        {
            continue;
        }
        let Ensure::Resource(
            resource @ ResourceClause::Declared {
                access: crate::surface::ResourceAccessMode::Own,
                kind: crate::surface::ResourceKind::Token,
                name,
                ..
            },
        ) = claim.clause().ensure()
        else {
            continue;
        };
        if !function
            .contract_interface()
            .is_ordinary_abstract_family(name)
        {
            continue;
        }
        let FunctionOutcome::Return { state, value } = &*outcome else {
            return Ok(());
        };
        let current = required_outcome(outcome_proof)?;
        let ProofContext::Execution(context) = current.context.as_ref() else {
            continue;
        };
        let (guard, deferred) = current.outcome_resource_guard(function, claim.key())?;
        if guard == Some(false) || deferred {
            continue;
        }
        let Ok(expected) = lower_resource_clause_at_state_with_result(
            resource,
            context.parameter_binding(),
            state,
            value,
        ) else {
            continue;
        };
        if state
            .resources()
            .satisfies_fact(&expected, current.facts().assumptions())
        {
            continue;
        }

        // The creation step checks that this exact token is authorized.
        let before = current.checkpoint();
        let step = ProofStep::CreateResource(resource.clone());
        let Ok(constructed) = current.driver().apply_step(step) else {
            check_verification_deadline()?;
            continue;
        };
        *outcome = constructed.focused_outcome_state()?;
        surface_closers.extend(constructed.certificate_since(&before)?.to_proof_tactics());
        *outcome_proof = Some(constructed);
    }
    Ok(())
}

/// The units of a claimed `n of r(..)` beyond those the outcome holds, when
/// it holds some of them and both counts are literal.
fn units_still_to_fold(
    claimed: &ResourceClause,
    current: &Proof<'_>,
    outcome: &FunctionOutcome,
) -> Option<ResourceClause> {
    let ResourceClause::Quantified { resource, .. } = claimed else {
        return None;
    };
    let (ProofContext::Execution(context), FunctionOutcome::Return { state, value }) =
        (current.context.as_ref(), outcome)
    else {
        return None;
    };
    let lower = |clause| {
        lower_resource_clause_at_state_with_result(
            clause,
            context.parameter_binding(),
            state,
            value,
        )
        .ok()
    };
    // Calls return units one at a time, so add up what is held.
    let held = state
        .resources()
        .owned_units_of(lower(resource)?.resource())
        .filter(|held| *held > 0)?;
    let missing = lower(claimed)?
        .owned_quantity()?
        .checked_sub(held)
        .filter(|missing| *missing > 0)?;
    if missing == 1 {
        return Some(resource.as_ref().clone());
    }
    Some(ResourceClause::Quantified {
        quantity: SyntaxTerm::ProgramExpression(crate::kernel::program_expression::int32_literal(
            missing,
        )),
        resource: resource.clone(),
    })
}

/// Folds each open resource claim of a returned path whose fold checks on
/// the path's outcome `Proof`, recording the fold for expansion as a
/// written `fold` after execution is recorded.
#[allow(clippy::too_many_arguments)]
fn fold_produced_resources<'a>(
    claims: &[FunctionClaimRef<'_>],
    closures: &[ClaimClosure<'_>],
    outcome: &mut FunctionOutcome,
    outcome_proof: &mut Option<Proof<'a>>,
    capturing_this_tactic: bool,
    path_grouped_surface_closers: &mut Vec<ProofTactic>,
    path_deferred_capture_tactics: &mut Vec<ProofTactic>,
) -> Result<(), ClickError> {
    for (claim_index, claim) in claims.iter().enumerate() {
        if closures[claim_index].is_closed() {
            continue;
        }
        let Ensure::Resource(resource) = claim.clause().ensure() else {
            continue;
        };
        let fold = ProofTactic::FoldResource(resource.clone());
        let Some(step) = SourceContext::PostExecution.leaf_step(&fold) else {
            continue;
        };
        let current = required_outcome(outcome_proof)?;
        // Direct abstract outputs use the separate guarded preparation above.
        if let ResourceClause::Declared { name, .. } = resource
            && let ProofContext::Execution(context) = current.context.as_ref()
            && context
                .function
                .contract_interface()
                .is_ordinary_abstract_family(name)
        {
            continue;
        }
        // An already-held exact resource needs no new fold or certificate
        // node. This lookup only selects whether to attempt a new operation.
        if let (ProofContext::Execution(context), FunctionOutcome::Return { state, value }) =
            (current.context.as_ref(), &*outcome)
            && let Ok(held) = lower_resource_clause_at_state_with_result(
                resource,
                context.parameter_binding(),
                state,
                value,
            )
            && state.resources().contains_exact_representation(&held)
        {
            continue;
        }
        let before = current.checkpoint();
        // Where the whole count does not fold, the units not yet held may.
        let rest = units_still_to_fold(resource, current, outcome).map(ProofTactic::FoldResource);
        let rest = rest
            .as_ref()
            .and_then(|rest| SourceContext::PostExecution.leaf_step(rest));
        let folded = std::iter::once(step)
            .chain(rest)
            .find_map(|step| current.driver().apply_step(step).ok());
        let Some(folded) = folded else {
            check_verification_deadline()?;
            continue;
        };
        *outcome = folded.focused_outcome_state()?;
        let added = folded.certificate_since(&before)?.to_proof_tactics();
        if capturing_this_tactic {
            path_deferred_capture_tactics.extend(added.iter().cloned());
        }
        // Folding changes the shared outcome before any claim closes. Its
        // checked steps belong to the path prefix for individual claims too.
        path_grouped_surface_closers.extend(added);
        *outcome_proof = Some(folded);
    }
    Ok(())
}

/// Closes claims after execution with written or implicit `close()`, or
/// with `deduce`: a claim proof the
/// earlier tactics opened, a divergent path's claims, the claims of a
/// grouped proof together, and then each claim on its own. `Ok(())` means
/// the path's tactics continue after this closer; a closer that leaves a
/// claim it acts on open is refused.
#[allow(clippy::too_many_arguments)]
fn close_post_execution_claims_with_solve<'a, 'e, 'f>(
    post_tactic: &PostExecutionTactic,
    deferred: &DeferredPostExecutionTactic,
    tactic_index: &usize,
    path_index: usize,
    proof_label: &str,
    require_explicit_closers: bool,
    function_block: &std::sync::Arc<FunctionBlock>,
    parsed_function: &crate::languages::interface::ImportedFunction,
    function: &'f ProgramFunction,
    arguments: &[ProgramExpression],
    claims: &[FunctionClaimRef<'_>],
    spec_definitions: SpecDefinitions<'_>,
    parameter_binding: ParameterBinding<'_>,
    pre_state: &ExecutionState,
    contract_pre_state: &ExecutionState,
    proof_context: &ExecutionProofContext<'_>,
    execution: &FunctionExecutionCandidates,
    completed_execution: &'e CheckedFunctionExecution,
    entry_pure_facts: &PureFactList,
    path_capture: Option<&DeferredTacticCapture>,
    path_requirements: &PureFactStore,
    rewrite_claim_equalities: &[Vec<SyntaxProposition>],
    rewritten_claim_proofs: &[Option<(Proof<'a>, ProofCheckpoint<'a>)>],
    outcome: &mut FunctionOutcome,
    // The path's shared return views: valid while `outcome` and
    // `path_requirements` are unchanged, so a transition here clears them.
    return_claim_context: &mut Option<Option<crate::kernel::FunctionEnsureGoalContext<'f>>>,
    outcome_proof: &mut Option<Proof<'a>>,
    opened_claim: &mut Option<OpenedClaimProof<'a>>,
    closures: &mut Vec<ClaimClosure<'e>>,
    resource_transition_applied: &mut bool,
    pending_resource_transition_error: &mut Option<String>,
    path_surface_post_tactics: &mut Vec<ProofTactic>,
    path_grouped_surface_closers: &mut Vec<ProofTactic>,
    path_deferred_capture_tactics: &mut Vec<ProofTactic>,
) -> Result<(), ClickError> {
    let restricted_premises = match post_tactic {
        PostExecutionTactic::Deduce(deduce) => Some(deduce.premises.as_slice()),
        _ => None,
    };
    let closer_name = if restricted_premises.is_some() {
        "deduce"
    } else if matches!(post_tactic, PostExecutionTactic::ImplicitSolve) {
        "implicit tail"
    } else if matches!(post_tactic, PostExecutionTactic::Leaf(ProofTactic::Close)) {
        "close"
    } else {
        "solve"
    };
    // An implicit tail schedules the same solver for each pending claim.
    let implicit_closer = matches!(post_tactic, PostExecutionTactic::ImplicitSolve);
    // The closer an omitted one stands for has
    // nothing to do on a path whose own tactics
    // already closed every claim.
    if implicit_closer && closures.iter().all(|closure| closure.is_closed()) {
        return Ok(());
    }
    // Like the other checked-only refusals, this refuses a written or
    // implicit proof step: a tactic error, not an unclassified failure.
    if crate::surface::proof::implicit_solve_scope::checked_only() {
        return Err(ClickError::new(format!(
            "`{proof_label}`: checked-only verification forbids {closer_name}; write its proof steps explicitly"
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::Tactic));
    }
    // A written solve selects one goal; the implicit tail schedules all goals.
    let main_claim = main_goal_claim(outcome_proof, closures)?;
    let acts_on = |claim_index: usize| implicit_closer || Some(claim_index) == main_claim;
    let capturing_this_tactic =
        path_capture.is_some_and(|capture| capture.tactic_index == *tactic_index);
    // A scalar result claim can have a counterexample in the retained exit
    // facts before any resource work. Only the single untouched claim is
    // eligible here, so a refusal has no preceding claim steps to retain.
    if restricted_premises.is_none()
        && !*resource_transition_applied
        && matches!(outcome, FunctionOutcome::Return { .. })
        && !function.contract_effect_claim_required()
        && function.resource_requires().is_empty()
        && function.resource_ensures().is_empty()
        && opened_claim.is_none()
        && claims.len() == 1
        && acts_on(0)
        && !closures[0].is_closed()
        && rewrite_claim_equalities[0].is_empty()
        && rewritten_claim_proofs[0].is_none()
        && let Ensure::Proposition(surface_goal @ SyntaxProposition::Comparison { left, right, .. }) =
            claims[0].clause().ensure()
        && [left, right].into_iter().any(|term| {
            matches!(
                term,
                SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
            )
        })
        && let Some(root) = outcome_proof.as_ref()
        && root.focused_outcome_data().is_some_and(|data| {
            data.core.state.resources().is_empty() && data.core.effect_facts.is_empty()
        })
        && let Ok(goal) = contract_closing_goal(
            function,
            proof_context
                .constants
                .entry_context
                .as_ref()
                .map(|entry| entry.cases.closing_entry()),
            root.claim_goals()
                .and_then(|goals| goals.target(&claims[0].key())),
            pre_state,
            arguments,
            outcome,
            root.facts().assumptions(),
            &mut None,
            Some(claims[0]),
        )
        && let Ok(proof) = focus_claim_goal(root, goal, &claims[0].key(), surface_goal)
        && let Some(goal) = proof.goal()
        && let Some(value) =
            crate::kernel::search::proposition_search::shared_signed_value_counterexample(
                proof.facts().assumptions(),
                goal,
            )
    {
        let surface = describe_click_proposition(surface_goal);
        let claim_label = function_claim_label(function_block, &claims[0]);
        let error = proof.step_error(format!(
            "`ensures {surface}` failed for `{claim_label}` path {path_index}: the goal is false when the signed variables are {value}"
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch)
        .with_failing_path(path_index);
        return Err(error.with_context(format!(
            "`{proof_label}` path {path_index}, tactic {tactic_index}: checked outcome `{closer_name}` did not retain a complete transition for every pending claim"
        )));
    }
    // Written and implicit unrestricted solves prepare resource outputs.
    // A refused construction or fold leaves ownership unchanged, so the
    // claim check can report the missing resource.
    if restricted_premises.is_none()
        && !*resource_transition_applied
        && matches!(outcome, FunctionOutcome::Return { .. })
    {
        // An individual claim keeps its own closer, so retain construction
        // in the path's preceding tactics to replay it before that closer.
        let construction_tactics = if proof_context.constants.grouped_contract {
            &mut *path_grouped_surface_closers
        } else {
            path_surface_post_tactics
        };
        let before_construction = construction_tactics.len();
        prepare_produced_tokens(
            function,
            claims,
            closures,
            outcome,
            outcome_proof,
            construction_tactics,
        )?;
        if capturing_this_tactic {
            path_deferred_capture_tactics
                .extend(construction_tactics[before_construction..].iter().cloned());
        }
        fold_produced_resources(
            claims,
            closures,
            outcome,
            outcome_proof,
            capturing_this_tactic,
            path_grouped_surface_closers,
            path_deferred_capture_tactics,
        )?;
    }
    // Read the outcome's resources through the
    // contract's checked transition before closing
    // claims against it, so a produced or returned
    // resource is visible to a resource ensure with
    // no `frame`. The kernel certified this exit
    // already; a transition that does not apply yet
    // (an open composite still to fold) leaves the
    // body's own context in place.
    if !*resource_transition_applied
        && matches!(
            outcome,
            FunctionOutcome::Return { .. } | FunctionOutcome::Throw { .. }
        )
        && !crate::kernel::program_function_return_resources_definitionally_established(
            pre_state,
            function,
            arguments,
            outcome,
            &assumptions_from_propositions(path_requirements),
        )
    {
        // The body does not hold what the contract
        // returns; the resource ensures report the
        // missing fact against the body's context.
        *pending_resource_transition_error = Some(
            "the body outcome does not establish the contract's returned resources".to_string(),
        );
    } else if !*resource_transition_applied
        && matches!(
            outcome,
            FunctionOutcome::Return { .. } | FunctionOutcome::Throw { .. }
        )
    {
        match required_outcome(outcome_proof)?.apply_outcome_contract_resources() {
            Ok(transitioned) => {
                *outcome = transitioned.focused_outcome_state()?;
                *return_claim_context = None;
                *resource_transition_applied = true;
                *outcome_proof = Some(transitioned);
            }
            Err(error) => {
                *pending_resource_transition_error = Some(error.raw_summary().to_string());
            }
        }
    }
    let opened_closure = match take_opened_claim(opened_claim, closures) {
        None => None,
        Some(opened) => {
            let claim_index = opened.claim_index;
            let proof = opened
                .proof
                .refresh_outcome_from(required_outcome(outcome_proof)?)?;
            // The tactics before this `close()` opened the
            // claim's proof; what `close()` itself adds is
            // only what follows them.
            let before_solve = proof.checkpoint();
            let selected = if let Some(premises) = restricted_premises {
                let selected = crate::surface::proof::ProofSearch::try_deduce(&(proof), premises);
                check_verification_deadline()?;
                selected
            } else if let Some(completed) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(&(proof))?
            {
                Some(completed)
            } else {
                crate::surface::proof::ProofSearch::try_solve_closure(&(proof))?
            };
            match selected {
                Some(completed) => Some((claim_index, before_solve, completed)),
                None if opened.falls_back_on_miss() => {
                    *opened_claim = Some(opened.with_proof(proof));
                    None
                }
                None => {
                    let claim_label = function_claim_label(function_block, &claims[claim_index]);
                    return Err(ClickError::new(format!(
                        "`{proof_label}` path {path_index}, tactic {tactic_index}: checked outcome `{closer_name}` did not complete the retained claim proof for `{claim_label}`"
                    )).with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch));
                }
            }
        }
    };
    if let Some((claim_index, before_solve, completed)) = opened_closure {
        if !completed.is_complete() {
            return Err(ClickError::new(format!(
                "`{proof_label}` path {path_index}, tactic {tactic_index}: retained claim proof remained incomplete after `close()`"
            )));
        }
        // The steps are checked inside the proof
        // the earlier tactics opened, so `close()`
        // stands for what it adds there, in the
        // claim's surface proof and in its own
        // expansion alike.
        let added = completed
            .certificate_since(&before_solve)?
            .to_proof_tactics();
        if capturing_this_tactic {
            path_deferred_capture_tactics.extend(added.iter().cloned());
        }
        // A grouped proof's expansion is written
        // from the path's closers, so what `close()`
        // added to the opened claim belongs there
        // too; otherwise the expanded proof stops
        // at the tactic that opened the claim.
        path_grouped_surface_closers.extend(added.iter().cloned());
        record_claim_closure(
            outcome_proof,
            closures,
            claims,
            completed_execution,
            path_index,
            claim_index,
            ClaimClosure::by_continued_proposition(
                claims[claim_index].key(),
                path_index,
                Vec::new(),
                completed.completed_proposition()?,
            ),
        )?;
        return Ok(());
    }
    // A divergent path has no outcome to prove
    // claims against. Its checked execution theorem
    // supplies vacuity evidence for each selected claim.
    if matches!(&outcome, FunctionOutcome::VerificationDiverges) {
        let certificate = ProofCertificate::from_proof_tactics(&[
            ProofTactic::CloseByFact,
        ])
        .map_err(|error| {
            ClickError::new(format!(
                "`{proof_label}` path {path_index}, tactic {tactic_index}: divergence produced an invalid known certificate: {error}"
            ))
        })?;
        for (claim_index, closure) in closures.iter_mut().enumerate() {
            if closure.is_closed() || !acts_on(claim_index) {
                continue;
            }
            *closure = ClaimClosure::vacuous(
                completed_execution,
                path_index,
                claims[claim_index].key(),
                ClaimCertificate::Claim(certificate.to_proof_tactics()),
            )?;
            if proof_context.constants.grouped_contract {
                path_grouped_surface_closers.extend(certificate.to_proof_tactics());
            }
            if capturing_this_tactic {
                path_deferred_capture_tactics.extend(certificate.to_proof_tactics());
            }
        }
        return Ok(());
    }
    // A trailing `close()` after execution may have
    // no contract work left (for example, a
    // resource-only release whose `frame` already
    // discharged every obligation).  Treat that as
    // the empty Proof transition instead of
    // constructing a legacy exit context solely to
    // discover an empty pending set.
    if claims
        .iter()
        .enumerate()
        .all(|(claim_index, _)| closures[claim_index].is_closed())
    {
        return Ok(());
    }
    // Plan claim scopes on the same retained outcome. A
    // bounded miss leaves that immutable ancestor intact.
    if let FunctionOutcome::Return { .. } | FunctionOutcome::Throw { .. } = &outcome {
        let mut direct_claims = Vec::new();
        // Exact resource checks return evidence separately
        // from the proposition scopes in this group.
        let mut direct_resource_claims = Vec::new();
        let mut direct_resource_evidence = BTreeMap::new();
        for (claim_index, claim) in claims.iter().enumerate() {
            if closures[claim_index].is_closed() || !acts_on(claim_index) {
                continue;
            }
            {
                let ensure_clause = claim.clause();
                {
                    match ensure_clause.ensure() {
                        Ensure::Proposition(surface_goal) => {
                            // A rewritten claim proves the
                            // original form with its
                            // recorded rewrites proof_candidate
                            // inside the checked scope.
                            direct_claims.push((
                                claim_index,
                                surface_goal.clone(),
                                rewrite_claim_equalities[claim_index].clone(),
                            ));
                        }
                        Ensure::Resource(resource) => {
                            direct_resource_claims.push((
                                claim_index,
                                resource.clone(),
                                ensure_clause.borrowed(),
                            ));
                        }
                    }
                }
            }
        }
        if !direct_resource_claims.is_empty() {
            for (claim_index, _, _) in &direct_resource_claims {
                let claim_label = function_claim_label(function_block, &claims[*claim_index]);
                let checked = required_outcome(outcome_proof)?.check_outcome_resource_claim(completed_execution, claims[*claim_index]).map_err(|error| {
                    if error.kind() == ClickErrorKind::Internal {
                        return error;
                    }
                    error.with_prefix(format!(
                        "`{proof_label}` path {path_index} left `{claim_label}` unproved; establish the facts and resources it needs before the end of the proof (claim index {claim_index})\nlast closing attempt:\n"
                    ))
                })?;
                direct_resource_evidence.insert(*claim_index, checked);
            }
        }
        if direct_claims.is_empty() && !direct_resource_claims.is_empty() {
            let tactics = direct_resource_evidence
                .values()
                .map(|_| ProofTactic::CloseByFact)
                .collect::<Vec<_>>();
            let certificate =
                ProofCertificate::from_proof_tactics(&tactics)
                    .map_err(|error| {
                        ClickError::new(format!(
                            "`{proof_label}` path {path_index}, tactic {tactic_index}: resource `close()` produced an invalid surface certificate: {error}"
                        ))
                    })?;
            if proof_context.constants.grouped_contract {
                for (claim_index, _, _) in &direct_resource_claims {
                    record_claim_closure(
                        outcome_proof,
                        closures,
                        claims,
                        completed_execution,
                        path_index,
                        *claim_index,
                        ClaimClosure::resource(
                            ClaimCertificate::GroupedTransition,
                            direct_resource_evidence
                                .remove(claim_index)
                                .ok_or_else(|| {
                                    ClickError::new(
                                        "grouped resource claim is missing its checked evidence",
                                    )
                                })?,
                        ),
                    )?;
                }
                path_grouped_surface_closers.extend(certificate.to_proof_tactics());
            } else {
                for (claim_index, _, _) in &direct_resource_claims {
                    record_claim_closure(
                        outcome_proof,
                        closures,
                        claims,
                        completed_execution,
                        path_index,
                        *claim_index,
                        ClaimClosure::resource(
                            ClaimCertificate::Claim(certificate.to_proof_tactics()),
                            direct_resource_evidence
                                .remove(claim_index)
                                .ok_or_else(|| {
                                    ClickError::new(
                                        "resource claim is missing its checked evidence",
                                    )
                                })?,
                        ),
                    )?;
                }
            }
            if capturing_this_tactic {
                path_deferred_capture_tactics.extend(certificate.to_proof_tactics());
            }
            return Ok(());
        }
        if !direct_claims.is_empty() {
            let direct_certificate = crate::kernel::with_search_attempt_rollback(|| {
                let mut attempt = || -> Result<
                            Option<(
                                Proof<'_>,
                                ProofCertificate,
                                Vec<crate::kernel::proof::CheckedProposition>,
                            )>,
                            ClickError,
                        > {
            // The evolving outcome proof supplies
            // the grouped obligation root when the
            // path derived a goal; its outcome proof data
            // carries the statement-entry anchor.
            let mut direct_proof = required_outcome(outcome_proof)?.clone();

            // The grouped closure exports only
            // work after this checkpoint; earlier
            // drained tactics on an evolving root
            // are recorded by their own tactics.
            let direct_base = direct_proof.checkpoint();
            let mut selected = true;
            for (claim_index, surface_goal, equalities) in &direct_claims {
                // Each proposition gets its own scope. Any local unfolding
                // belongs inside that scope, exactly where replay runs it.
                let scope_surface_goal = surface_goal.clone();
                let mut scope = match direct_proof.driver().open_have(scope_surface_goal) {
                    Ok(scope) => scope,
                    Err(error) => {
                        if let Err(stop) = check_verification_deadline() {
                            return Err(direct_proof.attach_step_diagnostic(stop)
                                .with_unlowered_goal(describe_click_proposition(surface_goal)));
                        }
                        if !require_explicit_closers {
                            selected = false;
                            break;
                        }
                        // A claim whose goal cannot be stated never
                        // closes. Its own refusal names it and the
                        // lowering error; the other claims of the group,
                        // which it would otherwise leave unclosed, are
                        // not reported.
                        let claim_label =
                            function_claim_label(function_block, &claims[*claim_index]);
                        let reason = match outcome_proof.as_ref() {
                            Some(root) => close_claim_directly_from_outcome(
                                root,
                                function,
                                &claims[*claim_index],
                                pre_state,
                                outcome,
                                surface_goal,
                                equalities,
                                claim_label.printed(),
                                path_index,
                                &*entry_pure_facts,
                                execution.paths(),
                                parameter_binding,
                                spec_definitions,
                                ClaimClosureSearch::None,
                                None,
                            )?
                            .err(),
                            None => None,
                        };
                        return Err(reason.unwrap_or(error).with_context(format!(
                            "`{proof_label}` path {path_index}, tactic {tactic_index}: checked outcome `{closer_name}` did not retain a complete transition for every pending claim"
                        )));
                    }
                };
                let mut rewrites_applied = true;
                for equality in equalities {
                    match scope.driver().apply_step(ProofStep::Rewrite(
                        equality.clone(),
                    )) {
                        Ok(next) => scope = next,
                        Err(_) => {
                            check_verification_deadline()?;
                            rewrites_applied = false;
                            break;
                        }
                    }
                }
                if !rewrites_applied {
                    selected = false;
                    break;
                }
                let mut search = attempt::search_scope("checked outcome closure");
                let (selected_scope, checks) = crate::surface::proof_diagnostics::capture_check_observations(|| -> Result<_, ClickError> {
                    Ok(if let Some(premises) = restricted_premises {
                    let selected = (scope).driver().try_deduce(premises);
                    check_verification_deadline()?;
                    selected
                } else if let Some(scope) = (scope).driver().try_direct_logical_closure()? {
                    Some(scope)
                } else {
                    (scope).driver().try_solve_closure_after_logical_miss()?
                })
                });
                let selected_scope = match selected_scope {
                    Ok(selected) => selected,
                    Err(error) => return Err(scope.body().attach_step_diagnostic(error)
                        .with_check_observations(checks)
                        .with_search_failures(search.finish())),
                };
                let Some(scope) = selected_scope else {
                    check_verification_deadline()
                        .map_err(|error| scope.body().attach_step_diagnostic(error))?;
                    if !require_explicit_closers {
                        selected = false;
                        break;
                    }
                    let claim_index = direct_claims
                        .iter()
                        .find(|(_, candidate, _)| {
                            candidate == surface_goal
                        })
                        .map(|(claim_index, _, _)| *claim_index)
                        .expect("the scope goal came from direct_claims");
                    let claim_label = function_claim_label(function_block, &claims[claim_index],
                    );
                    // A restricted miss must stay restricted even
                    // while explaining it: do not launch an
                    // ambient proof search for diagnostic detail.
                    let detail = match (restricted_premises, outcome_proof.as_ref()) {
                        (Some(_), _) => "\nThe current goal could not be proved from only the listed premises.".to_string(),
                        (None, Some(root)) => close_claim_directly_from_outcome(
                            root,
                            function,
                            &claims[claim_index],
                            pre_state,
                            outcome,
                            surface_goal,
                            equalities,
                            claim_label.printed(),
                            path_index,
                            &*entry_pure_facts,
                            execution.paths(),
                            parameter_binding,
                            spec_definitions,
                            ClaimClosureSearch::None,
                            Some(scope.body()),
                        )?
                        .err()
                        .map(|reason| format!("\n{}", reason.raw_summary()))
                        .unwrap_or_default(),
                        (None, None) => String::new(),
                    };
                    let transition_detail = pending_resource_transition_error
                        .as_ref()
                        .map(|error| {
                            format!(
                                "\nthe contract resource transition did not apply to this outcome: {error}"
                            )
                        })
                        .unwrap_or_default();
                    // step_error already names the current proof. Keep a
                    // separate origin only when the outcome came from another one.
                    let origin = if scope.body().claim_label().printed() == proof_label {
                        String::new()
                    } else {
                        format!("`{proof_label}` ")
                    };
                    return Err(scope.body().step_error(format!(
                        "{origin}path {path_index}, tactic {tactic_index}: checked outcome `{closer_name}` search did not retain a complete proof for `{claim_label}`{detail}{transition_detail}",
                    )).with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch).with_check_observations(checks).with_search_failures(search.finish()));
                };
                search.succeed();
                let joined = scope.join()?;
                direct_proof = joined;
            }
            if !selected {
                return Ok(None);
            }
            let mut surface_goals = Vec::new();
            for (_, goal, _) in &direct_claims {
                surface_goals.push(goal.clone());
            }
            let completed = if surface_goals.is_empty() {
                (
                    direct_proof.certificate_since(&direct_base)?,
                    Vec::new(),
                )
            } else {
                let claim_goals = direct_claims
                    .iter()
                    .map(|(claim_index, _, _)| {
                        contract_closing_goal_forms(
                            function,
                            proof_context.constants.entry_context.as_ref().map(|entry| entry.cases.closing_entry()),
                            outcome_proof.as_ref().and_then(Proof::claim_goals).and_then(|goals| goals.target(&claims[*claim_index].key())),
                            contract_pre_state,
                            arguments,
                            outcome,
                            &assumptions_from_propositions(
                                path_requirements,
                            ),
                            return_claim_context, Some(claims[*claim_index]),
                        ).map(|forms| forms.into_iter().flatten().collect())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                direct_proof.driver().complete_fixed_state_obligations_since(
                    &direct_base,
                    &surface_goals,
                    &claim_goals,
                    &direct_claims.iter().map(|(index, _, _)| claims[*index].key()).collect::<Vec<_>>(),
                )?
            };
            // Keep the checked authority for the original claims,
            // but close the rewritten goals in the expanded proof.
            // Use bare `close()` closers when they also close the rewritten
            // goals. Otherwise keep the certificate with the checked claim
            // closers in contract order, including any ownership claims.
            if proof_context.constants.grouped_contract
                && direct_resource_claims.is_empty()
                && !direct_claims.is_empty()
                && direct_claims.iter().all(|(index, _, _)| {
                        rewritten_claim_proofs[*index]
                            .as_ref()
                            .is_some_and(|(proof, _)| {
                                proof.driver().apply_step(ProofStep::CloseByFact).is_ok()
                            })
                    })
            {
                let mut tactics = direct_proof
                    .certificate_since(&direct_base)?
                    .to_proof_tactics();
                // Each written closer discharges only the next claim.
                tactics.extend(std::iter::repeat_n(ProofTactic::CloseByFact, direct_claims.len()));
                let certificate = ProofCertificate::from_proof_tactics(&tactics)
                    .map_err(|error| ClickError::new(format!(
                        "checked residual closure is not simple: {error}"
                    )))?;
                return Ok(Some((direct_proof, certificate, completed.1)));
            }
            Ok(Some((direct_proof, completed.0, completed.1)))
                        };
                let outcome = attempt();
                let keep = matches!(&outcome, Ok(Some(_)));
                (outcome, keep)
            })?;
            if let Some((completed_root, certificate, checked_propositions)) = direct_certificate {
                *outcome_proof = Some(completed_root);
                if checked_propositions.len() != direct_claims.len() {
                    return Err(ClickError::new(format!(
                        "`{proof_label}` path {path_index}, tactic {tactic_index}: completed proposition authority did not match the checked claim set"
                    )));
                }
                // Each exact resource witness owns its
                // claim key. Serialize its explicit closer
                // after the checked proposition scopes.
                let certificate = if direct_resource_claims.is_empty() {
                    certificate
                } else {
                    let mut tactics = certificate.to_proof_tactics();
                    tactics.extend(
                        direct_resource_evidence
                            .values()
                            .map(|_| ProofTactic::CloseByFact),
                    );
                    ProofCertificate::from_proof_tactics(&tactics)
                        .map_err(|error| {
                            ClickError::new(format!(
                                "`{proof_label}` path {path_index}, tactic {tactic_index}: grouped resource closer was invalid: {error}"
                            ))
                        })?
                };
                for ((claim_index, _, _), checked_proposition) in
                    direct_claims.into_iter().zip(checked_propositions)
                {
                    record_claim_closure(
                        outcome_proof,
                        closures,
                        claims,
                        completed_execution,
                        path_index,
                        claim_index,
                        ClaimClosure::by_grouped_proposition(
                            claims[claim_index].key(),
                            path_index,
                            &certificate,
                            checked_proposition,
                        ),
                    )?;
                }
                for (claim_index, _, _) in &direct_resource_claims {
                    record_claim_closure(
                        outcome_proof,
                        closures,
                        claims,
                        completed_execution,
                        path_index,
                        *claim_index,
                        ClaimClosure::resource(
                            ClaimCertificate::GroupedTransition,
                            direct_resource_evidence
                                .remove(claim_index)
                                .ok_or_else(|| {
                                    ClickError::new(
                                        "grouped resource claim is missing its checked evidence",
                                    )
                                })?,
                        ),
                    )?;
                }
                path_grouped_surface_closers.extend(certificate.to_proof_tactics());
                if capturing_this_tactic {
                    path_deferred_capture_tactics.extend(certificate.to_proof_tactics());
                }
                return Ok(());
            }
        }
    }
    // A claim of a per-claim proof that the scopes
    // above did not close is tried as its own
    // kernel goal, with the facts the kernel
    // lowered it under, as the implicit closer at
    // the end of the proof tries it. A restricted
    // `close()` still cites only its listed premises.
    if !require_explicit_closers {
        let search = match restricted_premises {
            Some(premises) => ClaimClosureSearch::Restricted(premises),
            None => ClaimClosureSearch::Solve,
        };
        for (claim_index, claim) in claims.iter().enumerate() {
            if closures[claim_index].is_closed() || !acts_on(claim_index) {
                continue;
            }
            let Some(root) = outcome_proof.clone() else {
                continue;
            };
            let Ensure::Proposition(surface_goal) = claim.clause().ensure() else {
                continue;
            };
            let claim_label = function_claim_label(function_block, claim);
            let completed = match close_claim_directly_from_outcome(
                &root,
                function,
                claim,
                pre_state,
                outcome,
                surface_goal,
                &rewrite_claim_equalities[claim_index],
                claim_label.printed(),
                path_index,
                entry_pure_facts,
                execution.paths(),
                parameter_binding,
                spec_definitions,
                search,
                None,
            )? {
                Ok(completed) => completed,
                Err(reason) => {
                    closures[claim_index].record_failure(reason);
                    continue;
                }
            };
            // The closure is the exact check the end
            // of the proof makes, so it prints no
            // steps: an expanded proof closes the
            // claim the same way.
            record_claim_closure(
                outcome_proof,
                closures,
                claims,
                completed_execution,
                path_index,
                claim_index,
                ClaimClosure::by_checked_proposition(
                    claim.key(),
                    path_index,
                    &completed.certificate(),
                    completed.completed_proposition()?,
                ),
            )?;
        }
    }
    if (0..claims.len())
        .all(|claim_index| closures[claim_index].is_closed() || !acts_on(claim_index))
    {
        return Ok(());
    }
    // The implicit closer at the end of a
    // per-claim proof leaves a claim it does not
    // close for the path-end check, which names
    // it. A written closer that leaves a claim it
    // acts on open is refused here.
    if !require_explicit_closers && deferred.source_index == usize::MAX {
        return Ok(());
    }
    let mut reasons = Vec::new();
    let mut searched = false;
    for (claim_index, claim) in claims.iter().enumerate() {
        if closures[claim_index].is_closed() || !acts_on(claim_index) {
            continue;
        }
        let Some(root) = outcome_proof.as_ref() else {
            continue;
        };
        let ensure_clause = claim.clause();
        let Ensure::Proposition(surface_goal) = ensure_clause.ensure() else {
            continue;
        };
        if let Some(reason) = closures[claim_index].last_error()
            && reason.proof_refusal() == Some(crate::surface::ProofRefusal::UnsuccessfulSearch)
        {
            searched = true;
            reasons.push(reason.clone());
            continue;
        }
        let claim_label = function_claim_label(function_block, claim);
        if let Err(reason) = close_claim_directly_from_outcome(
            root,
            function,
            claim,
            pre_state,
            outcome,
            surface_goal,
            &rewrite_claim_equalities[claim_index],
            claim_label.printed(),
            path_index,
            entry_pure_facts,
            execution.paths(),
            ParameterBinding::new(parsed_function.parameters(), arguments),
            spec_definitions,
            ClaimClosureSearch::None,
            None,
        )? {
            reasons.push(reason);
        }
    }
    let summary = format!(
        "`{proof_label}` path {path_index}, tactic {tactic_index}: checked outcome `{closer_name}` did not retain a complete transition for every pending claim"
    );
    // One claim's refusal keeps its checked context: the goal and the
    // premises it saw.
    if reasons.len() == 1 && pending_resource_transition_error.is_none() {
        return Err(reasons.remove(0).with_context(summary));
    }
    let mut reasons = reasons
        .iter()
        .map(|reason| reason.raw_summary().to_owned())
        .collect::<Vec<_>>();
    if let Some(error) = &pending_resource_transition_error {
        reasons.push(format!(
            "the contract resource transition did not apply to this outcome: {error}"
        ));
    }
    let detail = if reasons.is_empty() {
        String::new()
    } else {
        format!("\n{}", reasons.join("\n"))
    };
    let error = ClickError::new(format!("{summary}{detail}"));
    Err(if searched {
        error.with_proof_refusal(crate::surface::ProofRefusal::UnsuccessfulSearch)
    } else {
        error
    })
}

/// Takes the opened claim proof to continue, dropping one whose claim a
/// closer has since closed through the claims.
fn take_opened_claim<'a>(
    opened_claim: &mut Option<OpenedClaimProof<'a>>,
    closures: &[ClaimClosure],
) -> Option<OpenedClaimProof<'a>> {
    opened_claim
        .take()
        .filter(|opened| !closures[opened.claim_index].is_closed())
}

/// Continues the claim proof that earlier deferred tactics opened with a
/// closer, rather than starting over at the claims. `Ok(Some(certificate))`
/// means the closer applied there, with the checked steps it recorded: a
/// completed proof closes its claim, an incomplete one stays open. `Ok(None)`
/// means the caller reads the closer against the claims instead, because no
/// proof was open or because the closer did not apply to one that falls back
/// on a miss.
fn continue_outcome_claim_proof<'a>(
    opened_claim: &mut Option<OpenedClaimProof<'a>>,
    closures: &mut [ClaimClosure],
    claims: &[FunctionClaimRef<'_>],
    outcome_proof: &mut Option<Proof<'a>>,
    execution: &CheckedFunctionExecution,
    path_index: usize,
    apply: impl FnOnce(&Proof<'a>) -> Result<Proof<'a>, ClickError>,
) -> Result<Option<ProofCertificate>, ClickError> {
    let Some(opened) = take_opened_claim(opened_claim, closures) else {
        return Ok(None);
    };
    let claim_index = opened.claim_index;
    let refreshed = opened
        .proof
        .refresh_outcome_from(required_outcome(outcome_proof)?)?;
    let before = refreshed.checkpoint();
    match apply(&refreshed) {
        Ok(proof) => {
            let certificate = proof.certificate_since(&before)?;
            if proof.is_complete() {
                record_claim_closure(
                    outcome_proof,
                    closures,
                    claims,
                    execution,
                    path_index,
                    claim_index,
                    ClaimClosure::by_continued_proposition(
                        claims[claim_index].key(),
                        path_index,
                        Vec::new(),
                        proof.completed_proposition()?,
                    ),
                )?;
            } else {
                *opened_claim = Some(opened.with_proof(proof));
            }
            Ok(Some(certificate))
        }
        Err(_) if opened.falls_back_on_miss() => {
            *opened_claim = Some(opened.with_proof(refreshed));
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

/// Whether a post-execution leaf refines one claim's goal and so runs on that
/// claim's existence proof rather than on the path's outcome proof.
/// The main goal a written closer acts on after execution: the first open
/// claim, in contract order. A resource claim (`owns`, `produces`) is a goal
/// like a proposition claim; `close()` closes it when the instance is held.
///
/// The outcome `Proof` holds the claim goals of a path that has one. A
/// divergent path has none, and its closures say which claims are open.
fn main_goal_claim(
    outcome_proof: &Option<Proof<'_>>,
    closures: &[ClaimClosure],
) -> Result<Option<usize>, ClickError> {
    match outcome_proof {
        Some(proof) => Ok(match proof.first_open_outcome_goal()? {
            Some(crate::kernel::proof::OutcomeGoal::Claim { position, .. }) => Some(position),
            Some(crate::kernel::proof::OutcomeGoal::Closing(_)) | None => None,
        }),
        None => Ok(closures.iter().position(|closure| !closure.is_closed())),
    }
}

fn focused_proposition_claim<'c>(
    root: &Proof<'_>,
    claims: &[FunctionClaimRef<'c>],
    tactic: &str,
) -> Result<(usize, &'c SyntaxProposition), ClickError> {
    let Some(crate::kernel::proof::OutcomeGoal::Claim { position, .. }) =
        root.first_open_outcome_goal()?
    else {
        return Err(root.step_error(format!("`{tactic}` requires an open claim")));
    };
    let Ensure::Proposition(goal) = claims[position].clause().ensure() else {
        return Err(root.step_error(format!(
            "`{tactic}` requires the focused claim to be a proposition"
        )));
    };
    Ok((position, goal))
}

/// Records a claim's closure on the path. On a path with an outcome `Proof`
/// it also closes that claim's goal there, so the outcome `Proof` decides
/// which claims are still open; a closure the goal refuses is an error.
fn record_claim_closure<'e>(
    outcome_proof: &mut Option<Proof<'_>>,
    closures: &mut [ClaimClosure<'e>],
    claims: &[FunctionClaimRef<'_>],
    execution: &CheckedFunctionExecution,
    path_index: usize,
    claim_index: usize,
    closure: ClaimClosure<'e>,
) -> Result<(), ClickError> {
    if let Some(proof) = outcome_proof.as_ref() {
        let key = claims[claim_index].key();
        let evidence = closure
            .require_evidence(execution, path_index, &key)?
            .goal_evidence()
            .ok_or_else(|| {
                proof.step_error("a path that reaches an outcome does not hold a claim vacuously")
            })?;
        *outcome_proof = Some(proof.close_claim_goal(&key, evidence)?);
    }
    closures[claim_index] = closure;
    Ok(())
}

/// A closer written when every proposition claim on the path is closed.
fn no_open_goal(closer: &str) -> String {
    format!("`{closer}` has no goal to close: every claim on this path is already closed")
}

/// Resolve private suffixes by their checked arm identities in one pass.
/// A shared continuation is appended once, outside the rejoining split.
fn append_departures(
    steps: &mut [ProofStep],
    suffixes: &mut BTreeMap<usize, Vec<ProofStep>>,
    scope: Option<&EnclosingOpen<'_>>,
) -> Result<(), String> {
    fn visit(
        proof: &mut ProofCertificate,
        suffixes: &mut BTreeMap<usize, Vec<ProofStep>>,
        scope: Option<&EnclosingOpen<'_>>,
    ) -> Result<(), String> {
        append_departures(proof.steps_mut(), suffixes, scope)?;
        if let Some(ids) = proof.departures.take() {
            let paths = ids
                .iter()
                .map(|id| {
                    suffixes
                        .remove(id)
                        .ok_or_else(|| "missing checked departure".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()?;
            if !paths.is_empty() {
                append_execution_paths_in_scope(proof.steps_mut(), &paths, true, scope)?;
            }
        }
        Ok(())
    }
    for step in steps {
        crate::instrumentation::record_deterministic_work(1);
        match step {
            ProofStep::If {
                then_proof,
                else_proof,
                ..
            }
            | ProofStep::Branch {
                then_proof,
                else_proof,
                ..
            }
            | ProofStep::Cases {
                left_proof: then_proof,
                right_proof: else_proof,
                ..
            }
            | ProofStep::CallOutcomes {
                returned_proof: then_proof,
                threw_proof: else_proof,
                ..
            } => {
                visit(then_proof, suffixes, scope)?;
                visit(else_proof, suffixes, scope)?;
            }
            ProofStep::Match {
                arms, continuation, ..
            } => {
                for arm in arms {
                    visit(&mut arm.proof, suffixes, scope)?;
                }
                if let Some(tail) = continuation {
                    visit(tail, suffixes, scope)?;
                }
            }
            ProofStep::Dispatch { arms, .. } => {
                for arm in arms {
                    visit(arm, suffixes, scope)?;
                }
            }
            ProofStep::Open {
                resource, proof, ..
            } => {
                let enclosing = EnclosingOpen {
                    resource,
                    parent: scope,
                };
                visit(proof, suffixes, Some(&enclosing))?;
            }
            _ => {}
        }
    }
    Ok(())
}

impl PostExecutionTactic {
    pub(in crate::surface::proof) fn enters_contract_cursor(&self) -> bool {
        match self {
            Self::Leaf(tactic) => {
                opens_outcome_claim_scope(tactic)
                    || matches!(
                        tactic,
                        ProofTactic::Close
                            | ProofTactic::CloseByFact
                            | ProofTactic::Finish
                            | ProofTactic::ArithmeticUsing(_)
                    )
            }
            Self::Both(_)
            | Self::Deduce(_)
            | Self::Solve
            | Self::ImplicitSolve
            | Self::CloseOpen { .. }
            | Self::CallOutcomes { .. }
            | Self::Match { .. }
            | Self::If { .. } => true,
            _ => false,
        }
    }
}

fn opens_outcome_claim_scope(tactic: &ProofTactic) -> bool {
    if matches!(
        tactic,
        ProofTactic::If(_) | ProofTactic::Cases(_) | ProofTactic::Match(_)
    ) {
        return true;
    }
    matches!(
        tactic,
        ProofTactic::Witness(_)
            | ProofTactic::Intro
            | ProofTactic::IntroAs(_)
            | ProofTactic::IntroBinder(_)
            | ProofTactic::IntroBlock { .. }
    )
}

/// One outcome issues one theorem per claim. Multiple outcomes can
/// establish the exact same theorem, so retain the first copy in path order.
fn distinct_path_theorems(
    theorems: Vec<VerifiedProgramTheorem>,
    claim_count: usize,
) -> Vec<VerifiedProgramTheorem> {
    if theorems.len() <= claim_count {
        return theorems;
    }
    let mut positions = BTreeMap::<_, Vec<usize>>::new();
    let mut distinct = Vec::with_capacity(theorems.len());
    for theorem in theorems {
        let claim = match &theorem.claim {
            VerifiedClaim::Ensure { index, .. } => (false, *index),
            VerifiedClaim::ExceptionalEnsure { index, .. } => (true, *index),
        };
        let issued = positions
            .entry((claim, theorem.theorem.clone()))
            .or_default();
        if !issued.iter().any(|&i| distinct[i] == theorem) {
            issued.push(distinct.len());
            distinct.push(theorem);
        }
    }
    distinct
}

fn finish_ordered_proof<'a>(
    mut expansion_capture: Option<&mut ExpansionCapture>,
    proof: Proof<'a>,
    source_path: &str,
    function_block: &std::sync::Arc<FunctionBlock>,
    parsed_function: &crate::languages::interface::ImportedFunction,
    claims: &[FunctionClaimRef<'_>],
    require_explicit_closers: bool,
    spec_definitions: SpecDefinitions<'_>,
    resource_environment: &ResourceEnvironment,
    function_environment: &ExecutionEnvironment,
    function: &ProgramFunction,
    arguments: &[ProgramExpression],
    certificate_tactics: &std::sync::Arc<[ProofTactic]>,
) -> Result<Vec<VerifiedProgramTheorem>, ClickError> {
    let parameter_binding = ParameterBinding::new(parsed_function.parameters(), arguments);
    let binding_ends = std::cell::OnceCell::new();
    let proof_label = if require_explicit_closers {
        function_block.contract_claim_label()
    } else {
        function_claim_label(function_block, &claims[0])
    };
    // The drain re-enters the proof-object substrate exactly once: the
    // terminal execution context becomes an execution-frontier `Proof` whose
    // typed outcome goals own each returning path's result, state, fact
    // context, and any effect selection not already consumed by a checked
    // frontier frame. This lets source-ordered result/resource operations run
    // before an explicit outcome frame without moving semantic authority back
    // into the drain. A context that is not at a returning function exit
    // derives no outcome substrate and finalizes through the same checked
    // view unchanged.
    // Derivation is unconditional: every result-aware tactic kind consumes
    // goals now, and the working-set parity invariant below must hold for
    // every drain before its working vector is finalized.
    let direct_view = proof.finalization_view()?;
    resume_deferred_tactic_expansion_capture(
        expansion_capture.as_deref_mut(),
        &direct_view.execution.presentation.expansion,
        direct_view.context.constants.proof_site.as_ref(),
    )?;
    let (state, frontier, proof_execution, proof_context, branch_path) = (
        direct_view.state,
        direct_view.frontier,
        direct_view.execution,
        direct_view.context,
        direct_view.branch_path,
    );
    // Frontier-loop frame authority is established from the proof's original
    // entry context.  The terminal fact vector also contains body/post
    // observations, which may legitimately discharge later obligations but
    // must never make an entry-dependent resource transition evaluable.
    let entry_pure_facts = proof_context.constants.execution_start_facts.clone();
    proof_execution
        .core
        .validate_execution_evidence_shapes()
        .map_err(|message| ClickError::new(format!("{proof_label}: {message}")))?;
    let retained_surface = {
        let record = &proof_execution.presentation.surface_record;
        let mut retained = ProofCertificateBuilder {
            path_choices: record.path_choices.clone(),
            blocker: record.blocker.clone(),
            ..ProofCertificateBuilder::default()
        };
        retained.steps = surface_steps_from_checked_proof(&proof)?;
        retained
    };
    // A terminal partition owns its outcome routes even when a resource
    // scope wraps its certificate. Its private restorations must be attached
    // to the same leaves as the corresponding outcome proofs.
    let mut surface_frontier = retained_surface.steps.last();
    while let Some(ProofStep::Open {
        proof,
        deferred_tail: None,
        ..
    }) = surface_frontier
    {
        surface_frontier = proof.steps().last();
    }
    // A finished scoped split owns its contract proof inside each arm.
    // Moving even a common suffix outside the scope restores resources
    // before the arm's own checked folds.
    let scoped_exit = matches!(
        proof_execution.presentation.continuation,
        ExecutionContinuation::PrivateArms(_)
    );
    let routed_by_arm = scoped_exit
        || matches!(
            surface_frontier,
            Some(
                ProofStep::Match {
                    continuation: Some(_),
                    ..
                } | ProofStep::Dispatch { .. }
            )
        );
    // Every certified path and every claim on it carries the same retained
    // certificate, so it is admitted once and shared. Rebuilding it per
    // (path, claim) made a finished proof cost the certificate's size times
    // the number of paths times the number of claims.
    let retained_certificate = retained_surface
        .blocker
        .is_none()
        .then(|| ProofCertificate::from_steps(retained_surface.steps.clone()))
        .transpose()?;
    let pre_state = frontier.execution_start_state(state);
    let frontier_function_block = (!proof_execution
        .presentation
        .frontier_loop_clauses
        .is_empty())
    .then(|| {
        function_block.with_bound_frontier_loop_clauses(
            &proof_execution.presentation.frontier_loop_clauses.to_vec(),
        )
    });
    let frontier_function = frontier_function_block
        .as_ref()
        .map(|frontier_function_block| {
            annotated_function_with_assumptions(
                frontier_function_block,
                parsed_function,
                pre_state,
                arguments,
                spec_definitions,
                resource_environment,
                Some(ResourceFrameEntry {
                    assumptions: &assumptions_from_propositions(&*entry_pure_facts),
                    checked_entry_state: proof_context.constants.function_entry_state.as_ref(),
                }),
            )
        })
        .transpose()?;
    let frontier_function_environment = (!proof_execution.core.frontier_loop_rules.is_empty())
        .then(|| {
            function_environment
                .clone()
                .with_verified_loop_rules(proof_execution.core.frontier_loop_rules.to_vec())
        });
    let function = frontier_function.as_ref().unwrap_or(function);
    let function_environment = frontier_function_environment
        .as_ref()
        .unwrap_or(function_environment);
    let claim_targets: BTreeMap<_, _> = function
        .contract_claims()
        .iter()
        // A proof-local clause may mention execution states, which cannot
        // occur in a reusable contract. Such a function has no modular
        // proposition contract to register: prove its source clauses as local
        // obligations. Never confuse failure to open a registered goal with
        // this decision, made from the function's declared contract support.
        .filter(|claim| {
            function.opaque_contract_supported()
                || !matches!(
                    claim.target(),
                    FunctionContractClaimTarget::EnsureProposition(_)
                        | FunctionContractClaimTarget::ExceptionalEnsureProposition(_)
                )
        })
        .map(|claim| {
            crate::instrumentation::record_deterministic_work(1);
            (claim.key().clone(), claim.target().clone())
        })
        .collect();
    let result = (|| {
        let execution = frontier.execution().ok_or_else(|| {
            ClickError::new(format!(
                "`{proof_label}` execution proof must reach function exit with `step()` or `step_until(function.exit)`"
            ))
        })?;
        let call_edges = proof_execution
            .presentation
            .call_outcome_edges
            .as_ref()
            .filter(|edges| edges.len() == execution.paths().len());
        if execution.paths().is_empty() {
            return Err(ClickError::new(format!(
                "execution proof could not prove any complete execution path for `{proof_label}`"
            )));
        }
        // Checked statement steps apply verified loop rules; a loop with no
        // rule can only be stepped concretely or avoided by a checked path.
        // Keep that semantics even when no loop was reached. Calling it
        // `Verify` in that case incorrectly suggests that an unreachable
        // frame-annotated loop might have been summarized.
        let execution_semantics = ExecutionSemantics::APPLY_VERIFIED_RULES;
        let execution_mode = if proof_execution.core.concrete_loop_execution {
            FunctionContractExecutionMode::ExecuteLoops
        } else {
            FunctionContractExecutionMode::VerifyLoops
        };
        // The proof object composes the checked execution from its retained
        // traces, every step of which it checked when recorded, under the
        // contract's own entry assumptions; every path carries its case
        // facts itself. Nothing executes the body again to decide whether
        // the proof was valid.
        let completed_execution = crate::instrumentation::measure_operation(
            function_block.signature().name(),
            proof_label.as_str(),
            "proof completion",
            || {
                proof_execution
                    .core
                    .checked_function_execution(
                        execution,
                        function,
                        entry_pure_facts.context(),
                        function_environment.clone(),
                        execution_semantics,
                        execution_mode,
                    )
                    .map_err(|reason| {
                        ClickError::new(format!(
                            "`{proof_label}`: the proof object could not complete its checked function execution: {reason}"
                        ))
                    })
            },
        )?;
        let (mut outcome_substrate, _, outcome_branches) =
            proof.split_checked_function_outcomes(&completed_execution)?;
        let resource_prefix = claims
            .iter()
            .filter_map(|claim| match claim_targets.get(&claim.key()) {
                Some(FunctionContractClaimTarget::EnsureResource(index)) => Some(index + 1),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        // ABI-generated resource claims (for example construction-return
        // storage) have no written clause or separate source proof. Once
        // this proof reaches the last written resource clause, include the
        // complete generated boundary too. With no written resource clauses,
        // that is the ordinary body proof's obligation.
        let last_written_resource = claim_targets
            .iter()
            .filter_map(|(key, target)| {
                crate::instrumentation::record_deterministic_work(1);
                match (key, target) {
                    (
                        FunctionContractClaimKey::Ensure(source_index),
                        FunctionContractClaimTarget::EnsureResource(index),
                    ) if *source_index < function_block.ensures().len() => Some(index + 1),
                    _ => None,
                }
            })
            .max()
            .unwrap_or(0);
        let resource_prefix = if resource_prefix >= last_written_resource {
            function.resource_ensures().len()
        } else {
            resource_prefix
        };
        let closing_context = crate::kernel::ContractClosingContext::for_resource_prefix(
            &completed_execution,
            resource_prefix,
            pre_state,
        );
        let mut contract_owner = outcome_substrate.open_contract_execution(
            completed_execution.clone(),
            proof_context
                .constants
                .entry_context
                .as_ref()
                .and_then(|entry| entry.strategy_root.as_ref()),
            outcome_branches.values().copied(),
        )?;
        let mut verified = Vec::new();
        let mut post_paths = Vec::with_capacity(execution.paths().len());
        let mut continuations = crate::surface::proof::driver::branching::Continuations::default();
        // Distinct terminal outcomes can share one written execution leaf:
        // a summarized loop, or a scalar result decided at return. Keep a
        // post-execution selector only when both outcomes decide it below.
        let shared_terminal_leaf = execution.paths().len() == 2
            && !matches!(
                through_single_arm_matches(&retained_surface.steps).last(),
                Some(
                    ProofStep::If { .. }
                        | ProofStep::Cases { ensuring: None, .. }
                        | ProofStep::Match { .. }
                        | ProofStep::CallOutcomes { .. }
                        | ProofStep::Open { .. }
                )
            );
        let terminal_outcome_selector = (execution.paths().len() == 2
            && (0..2).all(|index| proof_execution.loop_return_proof(index).is_none())
            && (shared_terminal_leaf
                || (0..2).any(|index| {
                    proof_execution
                        .core
                        .pending_loop_return_loop_index(index)
                        .is_some()
                })))
        .then(|| {
            claims
                .iter()
                .find_map(|claim| match claim.clause().ensure() {
                    Ensure::Proposition(SyntaxProposition::Or(left, _)) => {
                        Some(left.as_ref().clone())
                    }
                    _ => None,
                })
                .or_else(|| {
                    shared_terminal_leaf
                        .then(|| {
                            claims
                                .iter()
                                .find_map(|claim| match claim.clause().ensure() {
                                    Ensure::Proposition(SyntaxProposition::Implies(left, _)) => {
                                        Some(left.as_ref().clone())
                                    }
                                    _ => None,
                                })
                        })
                        .flatten()
                })
                .or_else(|| {
                    // Conditional scalar values can split at return without
                    // a written C branch. Their guard distinguishes the
                    // outcomes; an earlier frame equality holds on both.
                    shared_terminal_leaf
                        .then(|| {
                            claims
                                .iter()
                                .find_map(|claim| match claim.clause().ensure() {
                                    Ensure::Proposition(SyntaxProposition::Comparison {
                                        left,
                                        right,
                                        ..
                                    }) => [left, right].into_iter().find_map(|expression| {
                                        match expression {
                                            SyntaxTerm::If { condition, .. } => {
                                                Some(condition.as_ref().clone())
                                            }
                                            _ => None,
                                        }
                                    }),
                                    _ => None,
                                })
                        })
                        .flatten()
                })
                .or_else(|| {
                    // A scalar return can fork without a written C branch.
                    // Its checked postcondition can select distinct endings
                    // just as an OR arm or implication guard does. Each
                    // outcome must independently decide opposite sides below.
                    shared_terminal_leaf
                        .then(|| {
                            claims
                                .iter()
                                .find_map(|claim| match claim.clause().ensure() {
                                    Ensure::Proposition(proposition) => Some(proposition.clone()),
                                    _ => None,
                                })
                        })
                        .flatten()
                })
        })
        .flatten();
        let mut loop_return_closures = Vec::new();
        let mut deferred_capture_tactics_by_path = Vec::with_capacity(execution.paths().len());
        let mut deferred_capture_prefixes_by_path = Vec::with_capacity(execution.paths().len());
        let mut deferred_capture_branches_by_path = Vec::with_capacity(execution.paths().len());
        // Whether the implicit exact closer of a single-claim proof would
        // have discharged every open proposition claim on the path without
        // surface tactics. Consulted only when the captured expansions
        // disagree across paths (see the stitch below).
        let mut implicit_closure_by_path = Vec::with_capacity(execution.paths().len());
        let mut batch_capture_paths =
            BTreeMap::<usize, Vec<(usize, Vec<ProofTactic>, (usize, usize))>>::new();

        let mut batch_implicit_closure = BTreeMap::new();
        let mut batch_captures = imbl::OrdMap::new();
        let mut selected_capture = None;

        // Every theorem below carries this one execution until the finished
        // execution replaces it for all of them at once.
        let provisional_checked_execution = std::sync::Arc::new(completed_execution.clone());
        crate::instrumentation::measure_operation(
            function_block.signature().name(),
            proof_label.as_str(),
            "execution path finishing",
            || -> Result<(), ClickError> {
                'execution_path: for (path_index, path) in execution.paths().iter().enumerate() {
                    let loop_return = proof_execution.loop_return_proof(path_index);
                    // A departing arm owns its post-return script and its
                    // selected source sites. The surviving arm can continue
                    // with different sites at the same local tactic index.
                    let departure = proof_execution.arm_departure(path_index);
                    let (path_batch_captures, path_capture) = if let Some(arm) = departure {
                        (
                            &arm.expansion.batch_deferred_captures,
                            arm.expansion.deferred_tactic_capture.as_ref(),
                        )
                    } else if let Some(returned) = loop_return {
                        (&returned.batch_captures, returned.capture.as_ref())
                    } else {
                        let cursor = &proof_execution.presentation.expansion;
                        (
                            &cursor.batch_deferred_captures,
                            cursor.deferred_tactic_capture.as_ref(),
                        )
                    };
                    let refuted_path =
                        matches!(path.outcome(), FunctionOutcome::VerificationDiverges)
                            && proof_execution.core.path_is_refuted(path_index);
                    let empty_post_tactics = PersistentSequence::default();
                    let post_execution_tactics = if refuted_path {
                        &empty_post_tactics
                    } else if let Some(arm) = departure {
                        &arm.tactics
                    } else {
                        loop_return
                            .map_or(&proof_execution.presentation.post_execution_tactics, |p| {
                                &p.tactics
                            })
                    };
                    // Entry resource rewrites may precede the first C step.
                    // Contract `old` still denotes the original function entry,
                    // not the rewritten representation where execution began.
                    let contract_pre_state = proof_execution
                        .core
                        .entry_caller_state()
                        .unwrap_or(pre_state);
                    let _path_preparation_timing = crate::instrumentation::OperationTiming::new(
                        function_block.signature().name(),
                        proof_label.as_str(),
                        "execution path preparation",
                    );
                    let focused_outcome = if let Some(goal) = outcome_branches.get(&path_index) {
                        Some(outcome_substrate.focus_branch(*goal)?)
                    } else if matches!(path.outcome(), FunctionOutcome::VerificationDiverges) {
                        None
                    } else {
                        // The outcome derivation rejected this candidate under
                        // an exact contradictory path fact; it owns no goal.
                        continue 'execution_path;
                    };
                    let mut path_grouped_surface_closers = Vec::new();
                    let mut path_surface_post_tactics = Vec::new();
                    let mut path_deferred_capture_tactics = Vec::new();
                    let mut path_deferred_capture_prefix = (0, 0);
                    // Read the checked facts attached to this outcome. The
                    // joined frontier only holds facts shared by all arms.
                    let path_base_facts = if let Some(outcome) = &focused_outcome {
                        outcome.facts().clone()
                    } else {
                        proof_execution
                            .core
                            .pending_loop_return_pure_facts(path_index)
                            .cloned()
                            .unwrap_or_else(|| proof.facts().clone())
                    };
                    // What the path still owes at exit: the obligations the
                    // kernel filed on the way to its outcome, converting the
                    // returned value to the function's type among them,
                    // under a context that reasons only exactly. An exact
                    // fact of the path's base discharges one, and so does
                    // the checked derivation over that base that discharges
                    // a statement's prerequisite under the implicit tail
                    // (`certified_statement_transitions`, the retained
                    // policy): the bare prover verdict is not evidence, a
                    // derivation that checks is. A bound the facts decide
                    // against is refuted, not missing: no smaller step or
                    // listed premise supplies it, and the report names the
                    // facts that refute it.
                    let (missing_obligations, refuted_obligations) =
                        crate::instrumentation::measure_operation(
                            function_block.signature().name(),
                            proof_label.as_str(),
                            "path obligation lookup",
                            || {
                                let assumptions = path_base_facts.assumptions();
                                let mut missing = Vec::new();
                                let mut refuted = Vec::new();
                                for obligation in path.obligations() {
                                    let proposition = obligation.proposition();
                                    if exact_fact_is_available(proposition, &path_base_facts) {
                                        continue;
                                    }
                                    if let Proposition::ConditionIs(condition, value) = proposition
                                        && assumptions
                                            .decide_boolean_operand(condition.producer_view())
                                            == Some(!*value)
                                    {
                                        refuted.push(obligation.clone());
                                        continue;
                                    }
                                    if crate::kernel::search::ProofSearch::derive_proposition(
                                        assumptions,
                                        proposition,
                                    )
                                    .is_some_and(|derivation| derivation.check(assumptions))
                                    {
                                        continue;
                                    }
                                    missing.push(obligation.clone());
                                }
                                (missing, refuted)
                            },
                        );
                    if let Some(refuted) = refuted_obligations.first() {
                        let message = describe_refuted_proof_obligation(
                            refuted,
                            &path_base_facts.to_vec(),
                            parameter_binding,
                        );
                        return Err(proof.execution_obligation_error(
                            &proof_label,
                            path_index,
                            refuted,
                            path_base_facts,
                            message,
                        ));
                    }
                    if let Some(missing) = missing_obligations.first() {
                        let message = describe_missing_proof_obligations(
                            &missing_obligations,
                            &path_base_facts.to_vec(),
                            pre_state.resources().facts(),
                            parameter_binding,
                            path.facts(),
                        );
                        return Err(proof.execution_obligation_error(
                            &proof_label,
                            path_index,
                            missing,
                            path_base_facts,
                            message,
                        ));
                    }
                    let mut outcome = path.outcome().clone();
                    let mut outcome_proof = match focused_outcome {
                        Some(outcome) => outcome
                            .prepare_outcome_cases(&mut outcome_substrate, &mut contract_owner)?,
                        None => None,
                    };
                    if outcome_proof.is_none()
                        && !matches!(outcome, FunctionOutcome::VerificationDiverges)
                    {
                        continue 'execution_path;
                    }
                    // `None` marks a path-independent capture: an abstracted post-join
                    // path cannot decide the pre-join surface branches, and the tactic
                    // it carries belongs on every leaf.
                    let deferred_capture_branch_path = if let Some(deferred) = path_capture {
                        // Expansion follows the decisions retained at each split.
                        // A joined path has no single pre-join route; its suffix
                        // belongs on every leaf, as represented by None.
                        direct_view.surface_branch_path(path_index, &deferred.branch_skeleton)
                    } else {
                        Some(Vec::new())
                    };

                    if let Some(root) = outcome_proof.take() {
                        outcome_proof = Some(root.project_outcome_resources()?);
                    }
                    if let Some(root) = outcome_proof.take() {
                        let root = root.with_contract_return_counts(&completed_execution)?;
                        outcome = root.focused_outcome_state()?;
                        let contract_claims = claims.iter().map(|claim| {
                            let key = claim.key();
                            crate::instrumentation::record_deterministic_work(1);
                            let target = claim_targets.get(&key).cloned();
                            (key, target)
                        });
                        outcome_proof = Some(
                            root.open_contract_claim_goals(&closing_context, contract_claims)?,
                        );
                    }

                    // The body threw, but the function boundary refused this
                    // path, as it does when a live allocation is lost. No
                    // claim is vacuous on it; report the refusal itself.
                    if let Some(proof) = &outcome_proof
                        && claims.iter().any(|claim| claim.is_vacuous_for(&outcome))
                        && let Some(checked) = completed_execution.paths().get(path_index)
                        && let Proposition::ProgramFunctionVerifies {
                            outcome: FunctionOutcome::RuntimeError(error),
                            ..
                        } = implication_body(checked.theorem().proposition())
                    {
                        return Err(proof.contract_closing_error(
                            crate::kernel::ContractClosingRefusal::Runtime(error.clone()),
                        ));
                    }

                    let mut closures = claims
                        .iter()
                        .map(|claim| {
                            if refuted_path || claim.is_vacuous_for(&outcome) {
                                ClaimClosure::vacuous(
                                    &completed_execution,
                                    path_index,
                                    claim.key(),
                                    ClaimCertificate::ExactCheck,
                                )
                            } else {
                                Ok(ClaimClosure::default())
                            }
                        })
                        .collect::<Result<Vec<_>, ClickError>>()?;
                    let mut outcome_surface_propositions =
                        proof_execution.presentation.surface_propositions.clone();
                    // The ordered surface equalities each claim's goal was
                    // rewritten through, parallel to `rewritten_claim_proofs`.
                    // The direct Solve path checks them inside its checked
                    // `have` scope, preserving the original claim's
                    // checked completion through each rewrite.
                    let mut rewrite_claim_equalities: Vec<Vec<SyntaxProposition>> =
                        vec![Vec::new(); claims.len()];
                    // A claim goal rewritten on the retained outcome proof
                    // stays that proof, with the position after the rewrite:
                    // the closers after it continue the same derivation, so
                    // the completion they record is the claim goal the proof
                    // was rooted at, not the rewritten form.
                    let mut rewritten_claim_proofs: Vec<Option<(Proof<'_>, ProofCheckpoint<'_>)>> =
                        (0..claims.len()).map(|_| None).collect();
                    let path_requirements = outcome_proof
                        .as_ref()
                        .map_or_else(|| proof.facts().clone(), |root| root.facts().clone());
                    // An ungrouped top-level `witness` refines one
                    // result-aware claim. Retain that typed judgment between
                    // source operations; syntax is recorded only for surface
                    // attribution, never reapplied as a candidate certificate.
                    let mut opened_claim: Option<OpenedClaimProof<'_>> = None;
                    let mut has_return_resource_rewrite = false;
                    let mut closing_input = None;
                    // Frame closure also applies the contract's returned
                    // resource transition. Track that ownership transition
                    // separately from the return-count interpretation above:
                    // closing an open body must retain its owned resources
                    // until its invariant has been proved.
                    let mut resource_transition_applied = false;
                    // Why the contract's resource transition did not apply at
                    // the closing `close()`, reported when a claim then stays open.
                    let mut pending_resource_transition_error: Option<String> = None;
                    drop(_path_preparation_timing);
                    let _post_execution_timing = crate::instrumentation::OperationTiming::new(
                        function_block.signature().name(),
                        proof_label.as_str(),
                        "post-execution claim tactics",
                    );
                    let terminal_outcome_choice =
                        terminal_outcome_selector.as_ref().and_then(|condition| {
                            outcome_proof
                                .as_ref()?
                                .checked_outcome_if_value(condition, None)
                                .ok()
                        });
                    // The implicit closer follows the script's last tactic,
                    // and diagnostics number it so.
                    let implicit_closer_index = post_execution_tactics
                        .iter()
                        .map(|deferred| deferred.tactic_index + 1)
                        .max()
                        .unwrap_or(0);
                    let implicit_closer = DeferredPostExecutionTactic {
                        lexical_bindings: None,
                        reads_deferred_binding: false,
                        tactic_index: implicit_closer_index,
                        source_index: usize::MAX,
                        tactic: PostExecutionTactic::ImplicitSolve,
                    };
                    // Only an ordered drain that has no closing `close()` and no
                    // further state-sensitive operation of its own needs the
                    // transition up front. A control node defers the transition
                    // to the reached closer, since earlier tactics can decide
                    // which arm will run. An expanded proof closes its
                    // resource ensures with `close()` and never re-folds.
                    if !post_execution_tactics.iter().any(|deferred| {
                        matches!(
                            deferred.tactic,
                            PostExecutionTactic::If { .. }
                                | PostExecutionTactic::CallOutcomes { .. }
                                | PostExecutionTactic::Match { .. }
                                | PostExecutionTactic::Solve
                                | PostExecutionTactic::ImplicitSolve
                                | PostExecutionTactic::Deduce(_)
                                | PostExecutionTactic::Leaf(
                                    ProofTactic::PointLet { .. }
                                        | ProofTactic::FoldResource(_)
                                        | ProofTactic::CreateResource(_)
                                        | ProofTactic::ReleaseView(_)
                                        | ProofTactic::Iterated(_)
                                        | ProofTactic::UnfoldResource(_)
                                        | ProofTactic::DestroyResource(_)
                                        | ProofTactic::UnfoldWitnesses { .. }
                                        | ProofTactic::ObserveResource(_)
                                        | ProofTactic::ObserveSubject(_)
                                        | ProofTactic::UserTactic(_)
                                )
                                | PostExecutionTactic::ResourceStepProved(_)
                                | PostExecutionTactic::Open { .. }
                                | PostExecutionTactic::CloseOpen { .. }
                                | PostExecutionTactic::Ensuring(_)
                        )
                    }) {
                        // Read the outcome's resources through the contract's
                        // checked transition as soon as the body returns what the
                        // contract returns. Ownership, not a framing tactic, is what
                        // hands a produced or returned resource to a resource
                        // ensure, so every ordered closer sees the same transitioned
                        // context. A body that still has to fold an open composite
                        // does not satisfy the guard here; the closing `close()` runs
                        // the same transition once that fold has happened.
                        if matches!(outcome, FunctionOutcome::Return { .. } | FunctionOutcome::Throw { .. })
                            && crate::kernel::program_function_return_resources_definitionally_established(
                                pre_state,
                                function,
                                arguments,
                                &outcome,
                                &assumptions_from_propositions(&path_requirements),
                            )
                            && let Ok(transitioned) = required_outcome(&outcome_proof)?
                                .apply_outcome_contract_resources()
                        {
                            outcome = transitioned.focused_outcome_state()?;
                            resource_transition_applied = true;
                            outcome_proof = Some(transitioned);
                        }
                    }
                    // A whole-contract script that ends without closing every
                    // claim ends with `close()`, as an omitted proof does: the
                    // path's last step is the `close()` closer, which does
                    // nothing when the script's own tactics closed every
                    // claim. Its checked steps join the path's closers, so an
                    // expanded proof writes them out.
                    // An explicitly expanded fold in a returning arm uses
                    // the template captured by its enclosing open. Children
                    // have the same binder as the root. Only the full slot
                    // path identifies the scope that the fold can restore.
                    let mut named_open_templates = BTreeMap::new();
                    for deferred in post_execution_tactics.iter() {
                        if let PostExecutionTactic::CloseOpen {
                            resource: OpenTarget::Composite(ResourceClause::Named { binding, .. }),
                            restoration: Some(OpenResourceRestoration::Named(instance)),
                            ..
                        } = &deferred.tactic
                        {
                            named_open_templates.insert(binding.path_key()?, instance);
                        }
                    }
                    let mut return_sequence = ReturnSequence::new(
                        post_execution_tactics.iter(),
                        ReturnFrame::default(),
                        |step| {
                            matches!(
                                step.tactic,
                                PostExecutionTactic::CloseOpen {
                                    restoration: Some(_),
                                    ..
                                } | PostExecutionTactic::ImplicitSolve
                            )
                        },
                        require_explicit_closers.then_some(&implicit_closer),
                    );
                    // A capture belongs only to paths that actually reach its
                    // source occurrence, including through newly decided arms.
                    let mut visits_selected_capture = false;
                    let mut surface_post_choices = Vec::new();
                    let mut batch_previous_capture = None;
                    // Consecutive `close()` closers only discharge claims;
                    // they do not change the outcome or its ambient facts.
                    // A failed whole-contract transition must not be retried
                    // once per returned member in an expanded solve proof.
                    let mut known_transition_attempted = false;
                    // Exact closers discharge claims without changing the ambient
                    // outcome or facts. Share their lazily prepared return views,
                    // including a failed preparation, until another tactic runs.
                    let mut return_claim_context = None;
                    // The facts before each post-return tactic, by source
                    // tactic: a refused return fold names the tactic that
                    // introduced the fact it could not justify. Each entry
                    // shares the persistent fact store.
                    let mut post_return_facts = Vec::new();
                    let mut post_execution_count = 0;
                    let mut deferred_locals = DeferredOutcomeLocals::default();
                    let mut refuted_tail = None;
                    while let Some((deferred, scope_action)) = {
                        // A checked closer belongs at its source occurrence,
                        // before the next post-return tactic. Include it in
                        // the prefix used to place any subsequent proof cases.
                        path_surface_post_tactics.append(&mut path_grouped_surface_closers);
                        if let Some(tail) = refuted_tail.take() {
                            Some((tail, ReturnScopeAction::None))
                        } else {
                            return_sequence.next_selected(
                                &mut ReturnOperations {
                                    capture: expansion_capture.as_deref_mut().filter(|c| {
                                        direct_view.context.constants.proof_site.as_ref()
                                            == Some(&c.site)
                                    }),
                                    proof: &mut outcome_proof,
                                    locals: &mut deferred_locals,
                                    choices: &mut surface_post_choices,
                                    surface_tactics: &mut path_surface_post_tactics,
                                    path_index,
                                    routed_by_arm,
                                },
                                &mut continuations,
                            )?
                        }
                    } {
                        let post_execution_index = post_execution_count;
                        post_execution_count += 1;
                        visits_selected_capture |= path_capture.is_some_and(|capture| {
                            deferred.tactic_index == capture.tactic_index
                                && deferred.source_index == capture.source_index
                        });
                        if let Some(previous) = batch_previous_capture.take() {
                            batch_capture_paths.entry(previous).or_default().push((
                                path_index,
                                std::mem::take(&mut path_deferred_capture_tactics),
                                path_deferred_capture_prefix,
                            ));
                        }
                        let batch_capture = path_batch_captures.get(&deferred.source_index);
                        let path_capture = batch_capture.or(path_capture);
                        if let Some(capture) = batch_capture {
                            batch_captures.insert(deferred.source_index, capture.clone());
                            batch_previous_capture = Some(deferred.source_index);
                        }
                        let path_requirements = outcome_proof
                            .as_ref()
                            .map_or_else(|| proof.facts().clone(), |root| root.facts().clone());
                        if !matches!(
                            deferred.tactic,
                            PostExecutionTactic::Leaf(
                                ProofTactic::CloseByFact | ProofTactic::Close
                            )
                        ) {
                            known_transition_attempted = false;
                        }
                        if !matches!(
                            deferred.tactic,
                            PostExecutionTactic::Leaf(
                                ProofTactic::CloseByFact
                                    | ProofTactic::Close
                                    | ProofTactic::Enumerate
                                    | ProofTactic::ArithmeticUsing(_)
                            ) | PostExecutionTactic::Both(_)
                                // Solve closers clear the views themselves when
                                // they transition the outcome.
                                | PostExecutionTactic::Solve
                                | PostExecutionTactic::ImplicitSolve
                                | PostExecutionTactic::Deduce(_)
                        ) {
                            return_claim_context = None;
                        }
                        let tactic_index = &deferred.tactic_index;
                        let source_index = &deferred.source_index;
                        // Refutation skips the written continuation. Discharge
                        // its remaining contract goals with the checked closer,
                        // one per goal. Never invoke search on a dead route.
                        let post_tactic =
                            if matches!(deferred.tactic, PostExecutionTactic::ImplicitSolve)
                                && return_sequence.refuted_route()
                                && let Some(root) = &outcome_proof
                                && root.facts().holds_false()
                            {
                                if root.first_open_outcome_goal()?.is_none() {
                                    continue;
                                }
                                refuted_tail = Some(deferred);
                                &PostExecutionTactic::Leaf(ProofTactic::CloseByFact)
                            } else {
                                &deferred.tactic
                            };
                        post_return_facts.push((*source_index, path_requirements.clone()));
                        if path_capture.is_some_and(|capture| {
                            capture.tactic_index == *tactic_index
                                && capture.source_index == *source_index
                        }) {
                            path_deferred_capture_prefix = (
                                path_surface_post_tactics.len(),
                                path_grouped_surface_closers.len(),
                            );
                        }
                        // The scheduled tail has an expansion occurrence but
                        // no written tactic, just like the fallback closer.
                        let site = if matches!(post_tactic, PostExecutionTactic::ImplicitSolve) {
                            usize::MAX
                        } else {
                            *source_index
                        };
                        outcome_proof = outcome_proof.map(|proof| proof.at_source_tactic(site));
                        // Expansion still needs the checked certificate at this
                        // occurrence. No tactic runs on a successor's assumptions.
                        if let Some((next, checked)) = outcome_proof
                            .as_ref()
                            .and_then(|proof| proof.checked_sequence_step(*source_index))
                        {
                            if let PostExecutionTactic::Leaf(tactic) = post_tactic {
                                deferred_locals.record_leaf(
                                    outcome_proof.as_ref().expect("checked step has an outcome"),
                                    &next,
                                    tactic,
                                    *source_index,
                                    &binding_ends,
                                    certificate_tactics,
                                );
                            }
                            outcome_proof = Some(next);
                            for tactic in checked.to_proof_tactics() {
                                record_post_execution_surface_tactic(
                                    &mut path_surface_post_tactics,
                                    &mut path_deferred_capture_tactics,
                                    path_capture,
                                    post_execution_index,
                                    *tactic_index,
                                    tactic,
                                );
                            }
                            continue;
                        }
                        let (_origin, _timing) = time_return_step(
                            proof_label.as_str(),
                            *tactic_index,
                            *source_index,
                            post_tactic,
                            frontier.next_statement_index,
                        );
                        if matches!(
                            post_tactic,
                            PostExecutionTactic::ResourceStepProved(_)
                                | PostExecutionTactic::Open { .. }
                                | PostExecutionTactic::CloseOpen { .. }
                                | PostExecutionTactic::Leaf(
                                    ProofTactic::FoldResource(_)
                                        | ProofTactic::CreateResource(_)
                                        | ProofTactic::ReleaseView(_)
                                        | ProofTactic::Iterated(_)
                                        | ProofTactic::UnfoldResource(_)
                                        | ProofTactic::DestroyResource(_)
                                        | ProofTactic::UnfoldWitnesses { .. }
                                        | ProofTactic::ObserveResource(_)
                                        | ProofTactic::ObserveSubject(_)
                                        | ProofTactic::UserTactic(_)
                                )
                        ) {
                            closing_input = None;
                        }
                        let proposition_closer = match post_tactic {
                            PostExecutionTactic::Deduce(_) => Some("deduce"),
                            PostExecutionTactic::Leaf(tactic @ ProofTactic::ArithmeticUsing(_)) => {
                                Some(tactic_name(tactic))
                            }
                            PostExecutionTactic::Both(_) => Some("all"),
                            _ => None,
                        };
                        if let Some(closer) = proposition_closer
                            && let Some(root) = outcome_proof.as_ref()
                            && let Some(crate::kernel::proof::OutcomeGoal::Closing(kind)) =
                                root.first_open_outcome_goal()?
                        {
                            return Err(root.step_error(format!("`{closer}` requires a proposition goal; the current contract-closing goal is {}; use `close()` for this closing operation", kind.description())));
                        }
                        // A written `close()` and the implicit closer select the same closing goal.
                        // The implicit solver schedules that primitive for every omitted proof.
                        if matches!(
                            post_tactic,
                            PostExecutionTactic::Leaf(
                                ProofTactic::CloseByFact | ProofTactic::Close
                            ) | PostExecutionTactic::Solve
                                | PostExecutionTactic::ImplicitSolve
                        ) && !matches!(post_tactic, PostExecutionTactic::ImplicitSolve)
                            && prove_next_contract_closing_goal(
                                &mut outcome_proof,
                                &mut closing_input,
                                &completed_execution,
                                path_index,
                                has_return_resource_rewrite,
                                &post_return_facts,
                                ClosingProofMode::Explicit,
                            )?
                        {
                            record_post_execution_surface_tactic(
                                &mut path_grouped_surface_closers,
                                &mut path_deferred_capture_tactics,
                                path_capture,
                                post_execution_index,
                                *tactic_index,
                                ProofTactic::CloseByFact,
                            );
                            continue;
                        }
                        macro_rules! solve_outcome {
                            () => {{
                                close_post_execution_claims_with_solve(
                                    post_tactic,
                                    deferred,
                                    tactic_index,
                                    path_index,
                                    proof_label.printed(),
                                    require_explicit_closers,
                                    function_block,
                                    parsed_function,
                                    function,
                                    arguments,
                                    claims,
                                    spec_definitions,
                                    parameter_binding,
                                    pre_state,
                                    contract_pre_state,
                                    proof_context,
                                    execution,
                                    &completed_execution,
                                    &entry_pure_facts,
                                    path_capture,
                                    &path_requirements,
                                    &rewrite_claim_equalities,
                                    &rewritten_claim_proofs,
                                    &mut outcome,
                                    &mut return_claim_context,
                                    &mut outcome_proof,
                                    &mut opened_claim,
                                    &mut closures,
                                    &mut resource_transition_applied,
                                    &mut pending_resource_transition_error,
                                    &mut path_surface_post_tactics,
                                    &mut path_grouped_surface_closers,
                                    &mut path_deferred_capture_tactics,
                                )
                                .map_err(|mut error| {
                                    if error.verification_stopped()
                                        && error.proof_claim_label().is_none()
                                        && let Some(root) = &outcome_proof
                                    {
                                        if let Ok(Some(index)) =
                                            main_goal_claim(&outcome_proof, &closures)
                                        {
                                            error = error.with_unlowered_goal(
                                                diagnostic_claim_statement(&claims[index]),
                                            );
                                        }
                                        error = root.attach_step_diagnostic(error);
                                    }
                                    error
                                })?;
                            }};
                        }
                        match post_tactic {
                            PostExecutionTactic::Ensuring(assertions) => {
                                outcome_proof = Some(
                                    required_outcome(&outcome_proof)?
                                        .check_sole_arm_interface(assertions)?,
                                );
                            }
                            PostExecutionTactic::ResourceStepProved(ProofTactic::StepProved {
                                step,
                                proof,
                            }) => {
                                let Some(evolving) = outcome_proof.take() else {
                                    return Err(ClickError::new(format!(
                                        "`{proof_label}` path {path_index}, tactic {tactic_index}: typed outcome resource operation has no Proof goal"
                                    )));
                                };
                                let before = evolving.checkpoint();
                                let folded = super::checked_drivers::apply_source_step_proofs(
                                    &evolving,
                                    step,
                                    proof,
                                    *tactic_index,
                                )?;
                                has_return_resource_rewrite |=
                                    folded.execution().is_some_and(|execution| {
                                        execution
                                            .core
                                            .has_checked_return_resource_rewrite(path_index)
                                    });
                                outcome = folded.focused_outcome_state()?;
                                let surface_tactics =
                                    folded.certificate_since(&before)?.to_proof_tactics();
                                outcome_proof = Some(folded);
                                for tactic in surface_tactics {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic,
                                    );
                                }
                            }
                            PostExecutionTactic::ResourceStepProved(_) => {
                                unreachable!("a proved resource step wraps its `StepProved` tactic")
                            }
                            PostExecutionTactic::Leaf(tactic)
                                if opens_outcome_claim_scope(tactic)
                                    || opened_claim.is_some()
                                        && matches!(
                                            tactic,
                                            ProofTactic::Reveal(_)
                                                | ProofTactic::Rewrite(_)
                                                | ProofTactic::LetSatisfy(_)
                                                | ProofTactic::Instantiate { .. }
                                        ) =>
                            {
                                // Goal refinements open the claim's own proof.
                                // An obtain in that proof can use its local facts.
                                let opened = match opened_claim.take() {
                                    Some(active) => active,
                                    None => {
                                        let (claim_index, surface_goal, proof) = begin_outcome_claim_proof(
                                            outcome_proof.as_ref().ok_or_else(|| {
                                                ClickError::new(format!(
                                                    "`{proof_label}` path {path_index}, tactic {tactic_index}: the typed outcome goal for `{}` is unavailable",
                                                    tactic_name(tactic)
                                                ))
                                            })?,
                                            function,
                                            pre_state,
                                            arguments,
                                            &outcome,
                                            claims,
                                            &rewrite_claim_equalities,
                                            tactic_name(tactic),
                                        )?;
                                        OpenedClaimProof {
                                            claim_index,
                                            surface_goal,
                                            proof,
                                            introduces_scope: false,
                                        }
                                    }
                                };
                                let refreshed = opened
                                    .proof
                                    .refresh_outcome_from(required_outcome(&outcome_proof)?)?;
                                let before = refreshed.checkpoint();
                                let driver = refreshed.driver();
                                let proof = if let ProofTactic::IntroBlock { binder, body } = tactic
                                {
                                    driver.apply_scoped_intro(
                                        binder.as_ref(),
                                        body,
                                        !implicit_solve_disabled(),
                                    )?
                                } else if matches!(
                                    tactic,
                                    ProofTactic::If(_)
                                        | ProofTactic::Cases(_)
                                        | ProofTactic::Match(_)
                                ) {
                                    let mut open = None;
                                    driver
                                        .try_authoritative_linear_script_leaving_open(
                                            std::slice::from_ref(tactic),
                                            &mut open,
                                            false,
                                        )?
                                        .or(open)
                                        .ok_or_else(|| {
                                            refreshed.step_error(
                                                "cannot check this split on the current claim",
                                            )
                                        })?
                                } else {
                                    let step =
                                        SourceContext::PostExecution.leaf_step(tactic).expect(
                                            "a post-execution leaf converts to its checked step",
                                        );
                                    refreshed.driver().apply_step(step)?
                                };
                                let certificate = proof.certificate_since(&before)?;
                                if proof.is_complete()
                                    || matches!(tactic, ProofTactic::IntroBlock { .. })
                                {
                                    let claim_index = opened.claim_index;
                                    record_claim_closure(
                                        &mut outcome_proof,
                                        &mut closures,
                                        claims,
                                        &completed_execution,
                                        path_index,
                                        claim_index,
                                        ClaimClosure::by_continued_proposition(
                                            claims[claim_index].key(),
                                            path_index,
                                            Vec::new(),
                                            proof.completed_proposition()?,
                                        ),
                                    )?;
                                } else {
                                    let introduces_scope = opened.introduces_scope
                                        || matches!(
                                            tactic,
                                            ProofTactic::Intro
                                                | ProofTactic::IntroAs(_)
                                                | ProofTactic::IntroBinder(_)
                                        );
                                    opened_claim = Some(OpenedClaimProof {
                                        introduces_scope,
                                        ..opened.with_proof(proof)
                                    });
                                }
                                for tactic in certificate.to_proof_tactics() {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic,
                                    );
                                }
                            }
                            PostExecutionTactic::Open {
                                resource,
                                body,
                                close,
                            } => {
                                let evolving = required_outcome(&outcome_proof)?;
                                let (opened, scope) =
                                    match evolving.checked_return_open(*source_index) {
                                        Some(scope) => (evolving.clone(), scope),
                                        None => {
                                            let (opened, restoration) =
                                                evolving.open_outcome_resource_scope(resource)?;
                                            (
                                                opened,
                                                ReturnScopeEvidence {
                                                    restoration,
                                                    closed: None,
                                                },
                                            )
                                        }
                                    };
                                let ReturnScopeAction::Enter(frame) = scope_action else {
                                    unreachable!("a checked scope enters its lexical frame")
                                };
                                return_sequence.open(
                                    body.as_ref().map(|items| items.as_slice()),
                                    frame,
                                    close,
                                    Box::new(ReturnRestoration {
                                        scope,
                                        choice: surface_post_choices.len(),
                                    }),
                                );
                                surface_post_choices.push(SurfacePathChoice {
                                    occurrence: *source_index,
                                    selector: SurfacePathSelector::Open(Arc::clone(resource)),
                                    value: true,
                                    tactic_offset: path_surface_post_tactics.len(),
                                    scope_end: None,
                                });
                                has_return_resource_rewrite |=
                                    opened.execution().is_some_and(|execution| {
                                        execution
                                            .core
                                            .has_checked_return_resource_rewrite(path_index)
                                    });
                                outcome = opened.focused_outcome_state()?;
                                outcome_proof = Some(opened);
                            }
                            PostExecutionTactic::CloseOpen {
                                resource,
                                restoration,
                                output,
                            } => {
                                let outcome_scope;
                                let (restoration, scope_choice, checked_tail, completion) =
                                    if let Some(restoration) = restoration {
                                        if let OpenTarget::Composite(ResourceClause::Named {
                                            binding,
                                            ..
                                        }) = resource
                                        {
                                            named_open_templates.remove(&binding.path_key()?);
                                        }
                                        (restoration, None, None, ScopeCompletion::Rejoin)
                                    } else {
                                        let ReturnScopeAction::Exit(exit) = scope_action else {
                                            unreachable!(
                                                "a deferred outcome scope closes after it opens"
                                            )
                                        };
                                        let ReturnRestoration { scope, choice } = *exit.evidence;
                                        outcome_scope = scope.restoration;
                                        (
                                            &outcome_scope,
                                            Some(choice),
                                            scope.closed,
                                            exit.completion,
                                        )
                                    };
                                let finishes = completion == ScopeCompletion::Private;
                                let evolving = outcome_proof.take().ok_or_else(|| ClickError::new(
                                    format!("`{proof_label}` path {path_index}: resource scope has no outcome Proof")
                                ))?;
                                let named =
                                    matches!(restoration, OpenResourceRestoration::Named(_));
                                let already_restored = if checked_tail.is_some() {
                                    true
                                } else if let OpenResourceRestoration::Named(instance) = restoration
                                {
                                    evolving.holds_open_instance(instance)?
                                } else if let OpenResourceRestoration::Iterated(step) = restoration
                                {
                                    // A checked explicit fold of the enclosing instance
                                    // consumes its complete iterated clause. There is
                                    // then no separate slot left to return.
                                    evolving.holds_iterated_scope(step)
                                        || (if let OpenTarget::Iterated(target) = resource
                                            && let ResourceClause::Named { binding, .. } =
                                                &target.resource
                                            && let Some(parent) =
                                                named_open_templates.get(&binding.path_key()?)
                                        {
                                            evolving.holds_open_instance(parent)?
                                        } else {
                                            false
                                        })
                                } else {
                                    false
                                };
                                let (closed, tail) = if already_restored {
                                    (evolving, checked_tail.map(Arc::unwrap_or_clone))
                                } else {
                                    evolving.driver().close_scope_with_body_fact_proof(
                                        resource,
                                        restoration,
                                        finishes,
                                        &|proof| {
                                            proof.close_outcome_resource_scope(
                                                resource,
                                                restoration,
                                                resource_transition_applied,
                                            )
                                        },
                                    )?
                                };
                                has_return_resource_rewrite |=
                                    closed.execution().is_some_and(|execution| {
                                        execution
                                            .core
                                            .has_checked_return_resource_rewrite(path_index)
                                    });
                                outcome = closed.focused_outcome_state()?;
                                outcome_proof = Some(closed);
                                if let Some(choice) = scope_choice {
                                    if let Some(tail) = tail {
                                        path_surface_post_tactics.extend(tail.to_proof_tactics());
                                    } else if finishes
                                        && named
                                        && !already_restored
                                        && let OpenTarget::Composite(resource) = resource
                                    {
                                        // A fold without obligations has no attached proof.
                                        path_surface_post_tactics
                                            .push(ProofTactic::FoldResource(resource.clone()));
                                    }
                                    let scope_end = SurfaceScopeEnd {
                                        step_offset: path_surface_post_tactics.len(),
                                        nested_choices: surface_post_choices.len() - choice - 1,
                                        exit: completion,
                                        keep_scope: false,
                                    };
                                    surface_post_choices[choice].scope_end = Some(scope_end);
                                } else if matches!(output, RestorationOutput::Iteration) {
                                    if let Some(tail) = tail {
                                        path_surface_post_tactics.extend(tail.to_proof_tactics());
                                    }
                                    if !already_restored
                                        && let Some(tactic) = required_outcome(&outcome_proof)?
                                            .iteration_return_fold(resource, restoration)?
                                    {
                                        path_surface_post_tactics.push(tactic);
                                    }
                                } else if tail.is_some()
                                    || named
                                    || matches!(output, RestorationOutput::DeferredBody)
                                {
                                    let deferred = ProofOpen::deferred_block_tail(
                                        resource.clone(),
                                        tail.map_or_else(Vec::new, |proof| {
                                            proof.to_proof_tactics()
                                        }),
                                        if already_restored {
                                            DeferredOpenTail::AlreadyRestored
                                        } else {
                                            DeferredOpenTail::Restore
                                        },
                                    );
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        ProofTactic::Open(deferred),
                                    );
                                }
                            }
                            PostExecutionTactic::Apply(application) => {
                                let certificate = if let Some(evolving) = outcome_proof.take() {
                                    // The migrated smart case: selection reads
                                    // the goal-aware view and the accepted
                                    // application advances this path's
                                    // evolving outcome proof.
                                    let before = evolving.checkpoint();
                                    // The same written `apply` the execution
                                    // frontier runs, with its refusal.
                                    let applied = super::checked_drivers::apply_written_theorem(
                                        &evolving,
                                        application,
                                    )?;
                                    let certificate = applied.certificate_since(&before)?;
                                    outcome_proof = Some(applied);
                                    certificate
                                } else {
                                    // The unconditional substrate makes this unreachable;
                                    // fail loudly rather than silently routing through the
                                    // deleted legacy fixed-state root.
                                    return Err(ClickError::new(format!(
                                        "`{proof_label}` path {path_index}, tactic {tactic_index}: the typed outcome goal for this path is unavailable"
                                    )));
                                };
                                // The retained application is prefixed to every
                                // claim certificate, so independent verification holds the
                                // same checked conclusions when the closer runs.
                                for tactic in certificate.to_proof_tactics() {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic.clone(),
                                    );
                                }
                            }
                            PostExecutionTactic::Have(have) => {
                                if let Some(checked) = outcome_proof
                                    .as_ref()
                                    .and_then(|proof| proof.focused_outcome_data())
                                    .and_then(|data| data.checked_haves.get(&deferred.source_index))
                                {
                                    for tactic in checked.to_proof_tactics() {
                                        record_post_execution_surface_tactic(
                                            &mut path_surface_post_tactics,
                                            &mut path_deferred_capture_tactics,
                                            path_capture,
                                            post_execution_index,
                                            *tactic_index,
                                            tactic,
                                        );
                                    }
                                    continue;
                                }
                                // A throw outcome is proved like a return: its
                                // `exceptional ensures` names the thrown value
                                // `exception`, which smart `close()` already
                                // scopes with the same checked `have`.
                                let (FunctionOutcome::Return { .. }
                                | FunctionOutcome::Throw { .. }) = &outcome
                                else {
                                    return Err(ClickError::new(format!(
                                        "`{proof_label}` path {path_index}, tactic {tactic_index}: `have` requires a return outcome"
                                    )));
                                };
                                // A deferred branch can leave the return-resource
                                // transition until an explicit closer. Prepare it
                                // before publishing an outcome fact so explicit
                                // count arguments read the returned population.
                                // Keep the selected resource's open body until
                                // the enclosing scope restores it.
                                if !return_sequence.has_open_scopes()
                                    && !opened_claim
                                        .as_ref()
                                        .is_some_and(|opened| opened.introduces_scope)
                                    && !resource_transition_applied
                                    && matches!(
                                        outcome,
                                        FunctionOutcome::Return { .. }
                                            | FunctionOutcome::Throw { .. }
                                    )
                                    && claims.iter().enumerate().any(|(index, claim)| {
                                        !closures[index].is_closed()
                                            && matches!(
                                                claim.clause().ensure(),
                                                Ensure::Resource(_)
                                            )
                                    })
                                    && let Ok(transitioned) = required_outcome(&outcome_proof)?
                                        .apply_outcome_contract_resources()
                                {
                                    outcome = transitioned.focused_outcome_state()?;
                                    return_claim_context = None;
                                    resource_transition_applied = true;
                                    outcome_proof = Some(transitioned);
                                }
                                // A `have` after `intro` belongs to the active
                                // claim proof, which owns the introduced binder.
                                // Earlier `have` steps extend the outcome proof.
                                let active_claim = opened_claim.take();
                                let evolving_root = match &active_claim {
                                    Some(active) => active
                                        .proof
                                        .refresh_outcome_from(required_outcome(&outcome_proof)?)?,
                                    None => outcome_proof.take().ok_or_else(|| {
                                        ClickError::new(format!(
                                            "`{proof_label}` path {path_index}, tactic {tactic_index}: the typed outcome goal for this path is unavailable"
                                        ))
                                    })?,
                                };
                                let evolving_have = {
                                    let evolving = evolving_root;
                                    let attempt = (|| -> Result<
                                        Option<(Proof<'_>, Proposition, ProofCertificate)>,
                                        ClickError,
                                    > {
                                        let prepared = if active_claim.is_some() {
                                            evolving.clone()
                                        } else {
                                            evolving.with_outcome_store_consequences()?
                                        };
                                        let before = prepared.checkpoint();
                                        // The same checked `have` the execution
                                        // frontier runs, with its diagnostics.
                                        let nested = prepared.driver().open_source_have(have)?;
                                        let goal = nested.goal().cloned();
                                        let mut failed_check = None;
                                        let closed = super::checked_drivers::solve_nested_have(
                                            nested,
                                            have,
                                            &mut failed_check,
                                        )
                                        .map_err(|error| {
                                            super::checked_drivers::source_have_error(
                                                &prepared,
                                                have,
                                                *tactic_index,
                                                goal.as_ref(),
                                                Some(error),
                                                false,
                                            )
                                        })?
                                        .ok_or_else(|| {
                                            super::checked_drivers::source_have_error(
                                                &prepared,
                                                have,
                                                *tactic_index,
                                                goal.as_ref(),
                                                failed_check.take(),
                                                true,
                                            )
                                        })?;
                                        let joined = closed.join()?;
                                        let [fact] = joined.added_facts() else {
                                            return Ok(None);
                                        };
                                        let fact = fact.clone();
                                        let certificate = joined.certificate_since(&before)?;
                                        Ok(Some((joined, fact, certificate)))
                                    })();
                                    match attempt? {
                                        Some((joined, fact, certificate)) => {
                                            if let Some(active) = &active_claim {
                                                opened_claim = Some(active.with_proof(joined));
                                            } else {
                                                outcome_proof = Some(joined);
                                            }
                                            Some((fact, Some(certificate)))
                                        }
                                        None => {
                                            if let Some(active) = &active_claim {
                                                opened_claim = Some(active.with_proof(evolving));
                                            } else {
                                                outcome_proof = Some(evolving);
                                            }
                                            None
                                        }
                                    }
                                };
                                let Some((fact, Some(certificate))) = evolving_have else {
                                    return Err(ClickError::new(format!(
                                        "`{proof_label}` path {path_index}, tactic {tactic_index}: checked outcome `have` did not retain a complete certificate",
                                    )));
                                };
                                if active_claim.is_none() {
                                    outcome_surface_propositions
                                        .record_lowering(&have.proposition, &fact)?;
                                }
                                // Beginning the source `have` may first prove
                                // its lowering obligations. Keep those checked
                                // prerequisites along with the final `have`.
                                for tactic in certificate.to_proof_tactics() {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic,
                                    );
                                }
                            }
                            PostExecutionTactic::Leaf(
                                ProofTactic::CloseByFact
                                | ProofTactic::Close
                                | ProofTactic::Enumerate
                                | ProofTactic::ArithmeticUsing(_),
                            )
                            | PostExecutionTactic::Both(_) => {
                                // The written closers that apply one step to
                                // the main goal. Only `close()` reads
                                // a resource claim and the outcome's recorded
                                // lowerings.
                                let is_close = matches!(
                                    post_tactic,
                                    PostExecutionTactic::Leaf(ProofTactic::Close)
                                );
                                let is_known = matches!(
                                    post_tactic,
                                    PostExecutionTactic::Leaf(
                                        ProofTactic::CloseByFact | ProofTactic::Close
                                    )
                                );
                                let closer_name = match post_tactic {
                                    PostExecutionTactic::Both(_) => "all",
                                    PostExecutionTactic::Leaf(tactic) => tactic_name(tactic),
                                    _ => unreachable!("matched a closer above"),
                                };
                                // The step this closer applies is the written
                                // tactic's.
                                let closer_step = match post_tactic {
                                    PostExecutionTactic::Leaf(ProofTactic::Close) => {
                                        ProofStep::CloseByFact
                                    }
                                    PostExecutionTactic::Leaf(tactic) => {
                                        SourceContext::PostExecution.leaf_step(tactic).expect(
                                            "a post-execution leaf converts to its checked step",
                                        )
                                    }
                                    // The conjunction path applies its written arms.
                                    PostExecutionTactic::Both(_) => ProofStep::CloseByFact,
                                    _ => unreachable!("matched a closer above"),
                                };
                                if let Some(certificate) = continue_outcome_claim_proof(
                                    &mut opened_claim,
                                    &mut closures,
                                    claims,
                                    &mut outcome_proof,
                                    &completed_execution,
                                    path_index,
                                    |proof| {
                                        if let PostExecutionTactic::Both(both) = post_tactic {
                                            proof.driver().apply_all_source(both, true)
                                        } else if is_close {
                                            proof.driver().apply_close()
                                        } else {
                                            proof.driver().apply_step(closer_step.clone())
                                        }
                                    },
                                )
                                .map_err(|error| {
                                    error.with_context(format!(
                                        "`{proof_label}` path {path_index}, tactic {tactic_index}"
                                    ))
                                })? {
                                    for tactic in certificate.to_proof_tactics() {
                                        record_post_execution_surface_tactic(
                                            &mut path_surface_post_tactics,
                                            &mut path_deferred_capture_tactics,
                                            path_capture,
                                            post_execution_index,
                                            *tactic_index,
                                            tactic,
                                        );
                                    }
                                    continue;
                                }
                                let mut closed_any = false;
                                // A contract resource claim is visible only
                                // through the contract's checked resource
                                // transition, which `close()` applies before
                                // closing claims against the outcome. The
                                // closure `close()` records for such a claim is
                                // spelled `close()`, so the same reading of
                                // the outcome has to be available here: without
                                // it an expanded `close()` cannot reproduce the
                                // claim its own certificate reports closed.
                                if is_known
                                    && !resource_transition_applied
                                    && !known_transition_attempted
                                    && matches!(
                                        outcome,
                                        FunctionOutcome::Return { .. }
                                            | FunctionOutcome::Throw { .. }
                                    )
                                    && claims.iter().enumerate().any(|(index, claim)| {
                                        let clause = claim.clause();
                                        !closures[index].is_closed()
                                            && matches!(clause.ensure(), Ensure::Resource(_))
                                    })
                                {
                                    known_transition_attempted = true;
                                    let established = crate::kernel::program_function_return_resources_definitionally_established(
                                        pre_state,
                                        function,
                                        arguments,
                                        &outcome,
                                        &assumptions_from_propositions(&path_requirements),
                                    );
                                    if established
                                        && let Ok(transitioned) = required_outcome(&outcome_proof)?
                                            .apply_outcome_contract_resources()
                                    {
                                        outcome = transitioned.focused_outcome_state()?;
                                        return_claim_context = None;
                                        resource_transition_applied = true;
                                        outcome_proof = Some(transitioned);
                                    }
                                }

                                // Each claim is focused from the evolving
                                // outcome Proof and retains its completion.
                                let fixed_state_root = outcome_claim_root(
                                    &outcome_proof,
                                    &outcome,
                                    proof_label.printed(),
                                    path_index,
                                )?;
                                let mut retained_certificate = None;
                                // An `close()` that closes no goal keeps
                                // one fresh goal's checked context.
                                let mut failed_known = None;
                                // A `both` that closes no goal and was refused
                                // for exactly one goal reports that refusal,
                                // which names the arm tactic by its source
                                // path. With several candidate goals no one
                                // refusal is the reader's, so the summary
                                // below stands.
                                let mut both_errors = Vec::new();
                                let main_claim = main_goal_claim(&outcome_proof, &closures)?;
                                for claim_index in main_claim.into_iter() {
                                    let claim = &claims[claim_index];
                                    let ensure_clause = claim.clause();
                                    if matches!(outcome, FunctionOutcome::VerificationDiverges) {
                                        if matches!(post_tactic, PostExecutionTactic::Both(_)) {
                                            return Err(ClickError::new(
                                                "`both` requires a return-state conjunction",
                                            ));
                                        }
                                        // Postconditions are conditional on return.
                                        // The checked execution outcome supplies
                                        // vacuity without a return value or state.
                                        // Same rule for the explicit arithmetic
                                        // closer: its premises are cited against
                                        // a return state this path does not have.
                                        if matches!(closer_step, ProofStep::ArithmeticUsing(_)) {
                                            return Err(ClickError::new(
                                                "`deduce` requires a return-state proposition; use `close()` for a divergent path",
                                            ));
                                        }
                                        record_claim_closure(
                                            &mut outcome_proof,
                                            &mut closures,
                                            claims,
                                            &completed_execution,
                                            path_index,
                                            claim_index,
                                            ClaimClosure::vacuous(
                                                &completed_execution,
                                                path_index,
                                                claim.key(),
                                                ClaimCertificate::ExactCheck,
                                            )?,
                                        )?;
                                        closed_any = true;
                                        continue;
                                    }
                                    if let Ensure::Resource(_resource) = ensure_clause.ensure() {
                                        if is_known
                                            && let Ok(checked_resource) =
                                                required_outcome(&outcome_proof)?
                                                    .check_outcome_resource_claim(
                                                        &completed_execution,
                                                        *claim,
                                                    )
                                        {
                                            record_claim_closure(
                                                &mut outcome_proof,
                                                &mut closures,
                                                claims,
                                                &completed_execution,
                                                path_index,
                                                claim_index,
                                                ClaimClosure::resource(
                                                    ClaimCertificate::ExactCheck,
                                                    checked_resource,
                                                ),
                                            )?;
                                            closed_any = true;
                                            break;
                                        }
                                        continue;
                                    }
                                    let Ensure::Proposition(surface_goal) = ensure_clause.ensure()
                                    else {
                                        unreachable!("resource ensures were handled above")
                                    };
                                    let kernel_goals = contract_closing_goal_forms(
                                        function,
                                        proof_context
                                            .constants
                                            .entry_context
                                            .as_ref()
                                            .map(|entry| entry.cases.closing_entry()),
                                        outcome_proof
                                            .as_ref()
                                            .and_then(Proof::claim_goals)
                                            .and_then(|goals| goals.target(&claim.key())),
                                        contract_pre_state,
                                        arguments,
                                        &outcome,
                                        &assumptions_from_propositions(&path_requirements),
                                        &mut return_claim_context,
                                        Some(*claim),
                                    )?;
                                    // Expansion can emit a checked `have` of
                                    // the original claim after rewriting it.
                                    // Independently prove that exact original
                                    // claim on the current root; never treat a
                                    // failed rewritten proof as a success.
                                    if is_known && rewritten_claim_proofs[claim_index].is_some() {
                                        if let Some(root) = &fixed_state_root {
                                            for original in kernel_goals.iter().flatten() {
                                                let candidate = root
                                                    .driver()
                                                    .open_contract_claim_without_lowering_facts(
                                                        original,
                                                        surface_goal,
                                                    )?
                                                    .driver()
                                                    .apply_step(ProofStep::CloseByFact);
                                                if let Ok(proof) = candidate {
                                                    retained_certificate =
                                                        Some(proof.certificate());
                                                    record_claim_closure(
                                                        &mut outcome_proof,
                                                        &mut closures,
                                                        claims,
                                                        &completed_execution,
                                                        path_index,
                                                        claim_index,
                                                        ClaimClosure::by_exact_check_completing(
                                                            claims[claim_index].key(),
                                                            path_index,
                                                            proof.completed_proposition()?,
                                                        ),
                                                    )?;
                                                    closed_any = true;
                                                    break;
                                                }
                                            }
                                        }
                                        if closed_any {
                                            break;
                                        }
                                    }
                                    let applied = apply_claim_step(
                                        rewritten_claim_proofs[claim_index].as_ref(),
                                        fixed_state_root.as_ref(),
                                        &claim.key(),
                                        surface_goal,
                                        || Ok(kernel_goals),
                                        |focused, origin| {
                                            // A rewritten claim proof applies the
                                            // written step as is; a fresh goal plans
                                            // the certificate `arithmetic using` cites.
                                            if let PostExecutionTactic::Both(both) = post_tactic {
                                                return Ok(focused
                                                    .at_source_tactic(*source_index)
                                                    .driver()
                                                    .apply_all_source(both, true));
                                            }
                                            let PostExecutionTactic::Leaf(
                                                ProofTactic::ArithmeticUsing(surface_premises),
                                            ) = post_tactic
                                            else {
                                                return Ok(focused
                                                    .driver()
                                                    .apply_step(closer_step.clone()));
                                            };
                                            if origin == ClaimProofOrigin::Rewritten {
                                                return Ok(focused
                                                    .driver()
                                                    .apply_step(closer_step.clone()));
                                            }
                                            apply_post_execution_arithmetic_using(
                                                focused,
                                                surface_premises,
                                            )
                                        },
                                    )?;
                                    match applied {
                                        Ok(ClaimStepApplied { proof, certificate }) => {
                                            retained_certificate = Some(certificate);
                                            record_claim_closure(
                                                &mut outcome_proof,
                                                &mut closures,
                                                claims,
                                                &completed_execution,
                                                path_index,
                                                claim_index,
                                                ClaimClosure::by_exact_check_completing(
                                                    claims[claim_index].key(),
                                                    path_index,
                                                    proof.completed_proposition()?,
                                                ),
                                            )?;
                                            closed_any = true;
                                            break;
                                        }
                                        // Keep one selected failed goal's checked context.
                                        // A fresh summary alone loses its opt-in trace.
                                        Err(ClaimStepMiss { error, origin }) => {
                                            if is_known {
                                                if origin == ClaimProofOrigin::Fresh
                                                    && error.is_some()
                                                {
                                                    failed_known = error;
                                                }
                                            } else if matches!(
                                                post_tactic,
                                                PostExecutionTactic::Both(_)
                                            ) && let Some(error) = error
                                            {
                                                both_errors.push(error);
                                            }
                                        }
                                    }
                                }
                                if !closed_any {
                                    if is_close
                                        && main_claim.is_some()
                                        && !crate::surface::proof::implicit_solve_scope::checked_only()
                                        && !failed_known.as_ref().is_some_and(ClickError::verification_stopped)
                                    {
                                        let _timing = TacticTiming::followup_search("close");
                                        let _origin = crate::surface::proof_trace::TraceOrigin::enter(Some("close"));
                                        solve_outcome!();
                                        continue;
                                    }
                                    if both_errors.len() == 1
                                        && let Some(error) = both_errors.pop()
                                    {
                                        return Err(error);
                                    }
                                    let reason = match main_claim {
                                        Some(index) => {
                                            let goal =
                                                crate::surface::diagnostics::describe_ensure_clause(
                                                    claims[index].clause(),
                                                );
                                            if is_known {
                                                format!(
                                                    "`close()` found no available fact or held instance for the current goal `{goal}`"
                                                )
                                            } else {
                                                format!(
                                                    "`{closer_name}` did not prove the current goal `{goal}`"
                                                )
                                            }
                                        }
                                        None => no_open_goal(closer_name),
                                    };
                                    let error = ClickError::new(format!(
                                        "`{proof_label}` path {path_index}, tactic {tactic_index}: {reason}"
                                    )).with_proof_refusal(ProofRefusal::Tactic).with_failed_tactic(closer_name);
                                    return Err(
                                        match failed_known
                                            .and_then(|failure| failure.diagnostic().cloned())
                                        {
                                            Some(mut diagnostic) => {
                                                diagnostic.reason = error.raw_summary().to_owned();
                                                error.with_diagnostic_if_missing(diagnostic)
                                            }
                                            None => error,
                                        },
                                    );
                                }
                                let tactics = retained_certificate
                                    .as_ref()
                                    .map(ProofCertificate::to_proof_tactics)
                                    .unwrap_or_else(|| vec![closer_step.to_proof_tactic()]);
                                for tactic in tactics {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic,
                                    );
                                }
                            }
                            PostExecutionTactic::Leaf(
                                tactic @ ProofTactic::Rewrite(surface_equality),
                            ) => {
                                let rewrite_step = SourceContext::PostExecution
                                    .leaf_step(tactic)
                                    .expect("a post-execution leaf converts to its checked step");
                                let root = required_outcome(&outcome_proof)?;
                                let (claim_index, surface_goal) =
                                    focused_proposition_claim(root, claims, "rewrite")?;
                                let claim = &claims[claim_index];
                                let applied = apply_claim_step(
                                    rewritten_claim_proofs[claim_index].as_ref(),
                                    Some(root),
                                    &claim.key(),
                                    surface_goal,
                                    || {
                                        contract_closing_goal_forms(
                                            function,
                                            proof_context
                                                .constants
                                                .entry_context
                                                .as_ref()
                                                .map(|entry| entry.cases.closing_entry()),
                                            root.claim_goals()
                                                .and_then(|goals| goals.target(&claim.key())),
                                            contract_pre_state,
                                            arguments,
                                            &outcome,
                                            &assumptions_from_propositions(&path_requirements),
                                            &mut None,
                                            Some(*claim),
                                        )
                                    },
                                    |proof, _| Ok(proof.driver().apply_step(rewrite_step.clone())),
                                )?;
                                let ClaimStepApplied { proof: chained, certificate } =
                                    applied.map_err(|miss| {
                                        miss.error.unwrap_or_else(|| root.step_error(
                                            "`rewrite` could not focus the current proposition claim",
                                        ))
                                    })?;
                                let checkpoint = chained.checkpoint();
                                rewritten_claim_proofs[claim_index] = Some((chained, checkpoint));
                                rewrite_claim_equalities[claim_index]
                                    .push(surface_equality.clone());
                                for tactic in certificate.to_proof_tactics() {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic,
                                    );
                                }
                            }
                            PostExecutionTactic::If { .. }
                            | PostExecutionTactic::CallOutcomes { .. }
                            | PostExecutionTactic::Match { .. } => unreachable!(
                                "post-execution branch selection must flatten control nodes before checking leaf tactics"
                            ),
                            PostExecutionTactic::Solve
                            | PostExecutionTactic::ImplicitSolve
                            | PostExecutionTactic::Deduce(_) => {
                                solve_outcome!();
                                continue;
                            }
                            // Every other leaf advances the path's outcome
                            // proof; the leaves that refine or close a claim
                            // have their own arms above.
                            PostExecutionTactic::Leaf(tactic) => {
                                if let Some(message) =
                                    super::checked_drivers::post_exit_execution_tactic_error(tactic)
                                {
                                    return Err(required_outcome(&outcome_proof)?
                                        .at_source_tactic(*source_index)
                                        .step_error(message));
                                }

                                // Every outcome here has already reached function.exit.
                                // Leave its goals alone and emit zero steps for this occurrence.
                                if matches!(
                                    tactic,
                                    ProofTactic::ExecuteUntil(ExecutionPoint::FUNCTION_EXIT)
                                ) {
                                    continue;
                                }

                                let step = SourceContext::PostExecution
                                    .leaf_step(tactic)
                                    .expect("a post-execution leaf converts to its checked step");
                                let evolving = outcome_proof.take().ok_or_else(|| ClickError::new(
                                    format!("`{proof_label}` path {path_index}, tactic {tactic_index}: the typed outcome goal for this path is unavailable")
                                ))?;
                                let before = evolving.checkpoint();
                                let applied = if let ProofTactic::FoldResource(
                                    resource @ ResourceClause::Named { binding, .. },
                                ) = tactic
                                    && binding.fold_fields.is_none()
                                    && binding.child_bindings.is_none()
                                    && let Some(instance) =
                                        named_open_templates.get(&binding.path_key()?)
                                {
                                    evolving
                                        .apply_explicit_open_instance_fold(resource, instance)?
                                } else {
                                    evolving.driver().apply_step(step)?
                                };
                                if matches!(
                                    tactic,
                                    ProofTactic::FoldResource(_)
                                        | ProofTactic::CreateResource(_)
                                        | ProofTactic::ReleaseView(_)
                                        | ProofTactic::Iterated(_)
                                        | ProofTactic::UnfoldResource(_)
                                        | ProofTactic::DestroyResource(_)
                                        | ProofTactic::UnfoldWitnesses { .. }
                                        | ProofTactic::ObserveResource(_)
                                        | ProofTactic::ObserveSubject(_)
                                        | ProofTactic::UserTactic(_)
                                ) {
                                    has_return_resource_rewrite |=
                                        applied.execution().is_some_and(|execution| {
                                            execution
                                                .core
                                                .has_checked_return_resource_rewrite(path_index)
                                        });
                                    outcome = applied.focused_outcome_state()?;
                                }

                                let surface_tactics =
                                    applied.certificate_since(&before)?.to_proof_tactics();
                                deferred_locals.record_leaf(
                                    &evolving,
                                    &applied,
                                    tactic,
                                    *source_index,
                                    &binding_ends,
                                    certificate_tactics,
                                );
                                outcome_proof = Some(applied);
                                for tactic in surface_tactics {
                                    record_post_execution_surface_tactic(
                                        &mut path_surface_post_tactics,
                                        &mut path_deferred_capture_tactics,
                                        path_capture,
                                        post_execution_index,
                                        *tactic_index,
                                        tactic,
                                    );
                                }
                            }
                        }
                        if let Err(error) = check_verification_deadline() {
                            let current = outcome_proof.as_ref().unwrap_or(&proof);
                            return Err(current.attach_step_diagnostic(error));
                        }
                    }
                    drop(_post_execution_timing);
                    let _path_closing_timing = crate::instrumentation::OperationTiming::new(
                        function_block.signature().name(),
                        proof_label.as_str(),
                        "path closure and theorem assembly",
                    );

                    if !require_explicit_closers
                        && let Some(opened) = take_opened_claim(&mut opened_claim, &closures)
                    {
                        let claim_index = opened.claim_index;
                        let proof = opened
                            .proof
                            .refresh_outcome_from(required_outcome(&outcome_proof)?)?;
                        match crate::surface::proof::ProofSearch::try_direct_logical_closure(&(proof))? {
                            Some(completed) if completed.is_complete() => {
                                // The source's witness steps are already
                                // retained in the path surface stream. The
                                // ordinary implicit closer contributes no
                                // additional syntax.
                                record_claim_closure(&mut outcome_proof, &mut closures, claims, &completed_execution, path_index, claim_index, ClaimClosure::by_exact_check_completing(claims[claim_index].key(), path_index,
                                    completed.completed_proposition()?,
                                ))?;
                            }
                            _ => closures[claim_index].record_failure(ClickError::new(
                                "the retained claim proof did not close by the implicit exact check",
                            )),
                        }
                    }

                    if !require_explicit_closers {
                        if !resource_transition_applied {
                            prepare_produced_tokens(
                                function,
                                claims,
                                &closures,
                                &mut outcome,
                                &mut outcome_proof,
                                &mut path_surface_post_tactics,
                            )?;
                        }
                        for (claim_index, claim) in claims.iter().enumerate() {
                            if closures[claim_index].is_closed() {
                                continue;
                            }
                            if matches!(outcome, FunctionOutcome::VerificationDiverges) {
                                record_claim_closure(
                                    &mut outcome_proof,
                                    &mut closures,
                                    claims,
                                    &completed_execution,
                                    path_index,
                                    claim_index,
                                    ClaimClosure::vacuous(
                                        &completed_execution,
                                        path_index,
                                        claim.key(),
                                        ClaimCertificate::ExactCheck,
                                    )?,
                                )?;
                                continue;
                            }
                            // The implicit closer is the direct logical closure
                            // of the claim from the outcome Proof: it records
                            // the completion claim certification matches. The
                            // exact surface checker below remains for claims
                            // that closure does not reach.
                            let claim_label = function_claim_label(function_block, claim);
                            if let Some(root) = outcome_proof.as_ref()
                                && let Ensure::Proposition(surface_goal) = claim.clause().ensure()
                            {
                                match close_claim_directly_from_outcome(
                                    root,
                                    function,
                                    claim,
                                    pre_state,
                                    &outcome,
                                    surface_goal,
                                    &rewrite_claim_equalities[claim_index],
                                    claim_label.printed(),
                                    path_index,
                                    &*entry_pure_facts,
                                    execution.paths(),
                                    parameter_binding,
                                    spec_definitions,
                                    ClaimClosureSearch::Solve,
                                    None,
                                )? {
                                    Ok(completed) => {
                                        record_claim_closure(
                                            &mut outcome_proof,
                                            &mut closures,
                                            claims,
                                            &completed_execution,
                                            path_index,
                                            claim_index,
                                            ClaimClosure::by_checked_proposition(
                                                claims[claim_index].key(),
                                                path_index,
                                                &completed.certificate(),
                                                completed.completed_proposition()?,
                                            ),
                                        )?;
                                    }
                                    Err(reason) => closures[claim_index].record_failure(reason),
                                }
                                continue;
                            }
                            // A resource ensure or an effect claim is an exact
                            // check against the path's outcome, not a proof.
                            let ensure_clause = claim.clause();
                            let exact = match ensure_clause.ensure() {
                                Ensure::Resource(_resource) => Some(
                                    required_outcome(&outcome_proof)?
                                        .check_outcome_resource_claim(&completed_execution, *claim),
                                ),
                                Ensure::Proposition(_) => None,
                            };
                            match exact {
                                Some(Ok(checked)) => record_claim_closure(
                                    &mut outcome_proof,
                                    &mut closures,
                                    claims,
                                    &completed_execution,
                                    path_index,
                                    claim_index,
                                    ClaimClosure::resource(ClaimCertificate::ExactCheck, checked),
                                )?,
                                Some(Err(error)) => closures[claim_index].record_failure(error),
                                None if !matches!(outcome, FunctionOutcome::Return { .. }) => {
                                    closures[claim_index].record_failure(ClickError::new(format!(
                                        "`{claim_label}` failed on path {path_index}: {}",
                                        describe_function_outcome(
                                            &outcome,
                                            ParameterBinding::new(
                                                parsed_function.parameters(),
                                                arguments
                                            )
                                        )
                                    )))
                                }
                                None => {
                                    closures[claim_index].record_failure(ClickError::new(format!(
                                        "`{claim_label}` has no outcome Proof to close it from"
                                    )))
                                }
                            }
                        }
                    }

                    if let Some((claim_index, claim)) = main_goal_claim(&outcome_proof, &closures)?
                        .map(|claim_index| (claim_index, &claims[claim_index]))
                    {
                        let claim_label = function_claim_label(function_block, claim);
                        let subject = claim_failure_subject(claim, claim_label.printed());
                        let summary = format!(
                            "`{proof_label}` path {path_index} left {subject} unproved: the implicit closer could not close it at the end of the proof; establish the facts and resources it needs before then (claim index {claim_index})"
                        );
                        if let Some(error) = closures[claim_index].last_error() {
                            return Err(error.clone().with_context(summary));
                        }
                        return Err(ClickError::new(summary)
                            .with_proof_refusal(crate::surface::ProofRefusal::IncompleteProof));
                    }

                    // The checked outcome supplies everything these finalization
                    // operations read. Replay performs them at the same point,
                    // so no surface steps are needed for omitted closing goals.
                    while prove_next_contract_closing_goal(
                        &mut outcome_proof,
                        &mut closing_input,
                        &completed_execution,
                        path_index,
                        has_return_resource_rewrite,
                        &post_return_facts,
                        ClosingProofMode::Implicit,
                    )? {}

                    if let FunctionOutcome::Return { state, .. }
                    | FunctionOutcome::Throw { state, .. } = &outcome
                        && state.has_open_resource_bodies()
                    {
                        return Err(ClickError::new(
                            "an opened resource body must be restored with fold before completing the proof",
                        ).with_proof_refusal(crate::surface::ProofRefusal::IncompleteProof));
                    }
                    // The checked execution producer owns the specification.
                    // Return-resource rewrites advance that same publication;
                    // ordinary claim goals publish through their retained binding.
                    let input = match closing_input {
                        Some(input) => input,
                        None => contract_closing_input(
                            outcome_proof.as_ref(),
                            &completed_execution,
                            path_index,
                            has_return_resource_rewrite,
                            &post_return_facts,
                        )?,
                    };
                    let checked_specification = input.specification;
                    let specification = checked_specification.specification();
                    let theorem = checked_specification.theorem();
                    // Every theorem of this path shares one copy of the loop
                    // clauses and rules its proof reached.
                    let frontier_loop_clauses: std::sync::Arc<[StructuralClause]> = proof_execution
                        .presentation
                        .frontier_loop_clauses
                        .to_vec()
                        .into();
                    let frontier_loop_rules: std::sync::Arc<[VerifiedLoopRule]> =
                        proof_execution.core.frontier_loop_rules.to_vec().into();
                    for claim in claims {
                        // A path with an outcome holds each claim's evidence on its
                        // goal there. A divergent path holds its claims vacuously.
                        let checked_proposition = outcome_proof
                            .as_ref()
                            .and_then(|root| root.published_contract_claim(&claim.key()));
                        verified.push(VerifiedProgramTheorem {
                            source_path: source_path.to_string(),
                            import_identity: None,
                            artifact_identity: None,
                            target: crate::languages::c::target::CTarget::SUPPORTED,
                            selection: None,
                            // Every theorem of this proof shares one copy of
                            // the function block and of the proof text, so
                            // issuing a theorem per path and claim does not
                            // multiply the proof's size by their number.
                            function_block: std::sync::Arc::clone(function_block),
                            claim: claim.verified_claim(),
                            proof_kind: ProofKind::TacticScript,
                            proof_tactics: Some(std::sync::Arc::clone(certificate_tactics)),
                            expanded_proof: retained_certificate.clone(),
                            expansion_blocker: retained_surface.blocker.clone(),
                            specification: specification.clone(),
                            theorem: theorem.clone(),
                            concrete_loop_execution: proof_execution.core.concrete_loop_execution,
                            frontier_loop_clauses: std::sync::Arc::clone(&frontier_loop_clauses),
                            frontier_loop_rules: std::sync::Arc::clone(&frontier_loop_rules),
                            checked_execution: std::sync::Arc::clone(
                                &provisional_checked_execution,
                            ),
                            checked_proposition,
                            entry_context: proof_context.constants.entry_context.clone(),
                            source_layout: TheoremSourceLayout(Some(
                                proof_context.constants.source_layout.clone(),
                            )),
                        });
                    }
                    if let Some(return_proof) = loop_return {
                        let per_claim = closures
                            .iter()
                            .map(|closure| {
                                closure
                                    .closed()
                                    .map(ClosedClaim::claim_tactics)
                                    .unwrap_or_default()
                                    .to_vec()
                            })
                            .collect::<Vec<_>>();
                        loop_return_closures.push((
                            return_proof.clone(),
                            path_surface_post_tactics,
                            path_grouped_surface_closers,
                            per_claim,
                        ));
                    } else if !refuted_path {
                        // The checked refutation already ends this path. Only actual
                        // outcomes can supply a contract suffix for the certificate.
                        // Expansion prints what verification holds: the tactics come out
                        // of the closure that accepted the claim, not from a parallel
                        // record that could disagree with it.
                        let per_claim = closures
                            .iter()
                            .map(|closure| {
                                let mut tactics = closure
                                    .closed()
                                    .map(ClosedClaim::claim_tactics)
                                    .unwrap_or_default()
                                    .to_vec();
                                if !proof_context.constants.grouped_contract {
                                    tactics.extend(path_grouped_surface_closers.iter().cloned());
                                }
                                PostTactics::new(tactics)
                            })
                            .collect();
                        post_paths.push(PostExecutionPath {
                            index: path_index,
                            body: PostTactics::new(path_surface_post_tactics),
                            grouped: PostTactics::new(path_grouped_surface_closers),
                            per_claim,
                            choices: surface_post_choices,
                            outcome: terminal_outcome_choice,
                            terminal: None,
                        });
                    }
                    if let Some(previous) = batch_previous_capture.take() {
                        batch_capture_paths.entry(previous).or_default().push((
                            path_index,
                            std::mem::take(&mut path_deferred_capture_tactics),
                            path_deferred_capture_prefix,
                        ));
                    }
                    let implicitly_closable = path_deferred_capture_tactics.is_empty()
                        || (!require_explicit_closers
                            && claims.iter().enumerate().all(|(claim_index, claim)| {
                                !matches!(claim.clause().ensure(), Ensure::Proposition(_))
                                    || closures[claim_index].is_closed()
                            }));
                    batch_implicit_closure.insert(
                        path_index,
                        !require_explicit_closers
                            && claims.iter().enumerate().all(|(index, claim)| {
                                !matches!(claim.clause().ensure(), Ensure::Proposition(_))
                                    || closures[index].is_closed()
                            }),
                    );
                    if visits_selected_capture {
                        selected_capture = path_capture.cloned();
                        deferred_capture_prefixes_by_path.push(path_deferred_capture_prefix);
                        implicit_closure_by_path.push(implicitly_closable);
                        deferred_capture_tactics_by_path.push(path_deferred_capture_tactics);
                        deferred_capture_branches_by_path.push((
                            deferred_capture_branch_path,
                            checked_boolean_return(path.outcome()),
                        ));
                    }
                    outcome_proof
                        .as_ref()
                        .unwrap_or(&proof)
                        .record_accepted_trace(&proof_label, path_index);
                    if let Some(root) = outcome_proof.take() {
                        // Retire only this checked outcome. Sibling paths are
                        // completed by their own retained proofs.
                        outcome_substrate =
                            root.complete_outcome_in(&outcome_substrate, &mut contract_owner)?;
                    }
                    drop(_path_closing_timing);
                }
                Ok(())
            },
        )?;
        if let Some((site, tactic)) = continuations.unreached() {
            return Err(outcome_substrate
                .clone()
                .at_source_tactic(site)
                .no_split_continuation(tactic));
        }
        if !outcome_substrate.is_complete() {
            return Err(ClickError::new(format!(
                "`{proof_label}` still owns unfinished outcome cases"
            )));
        }
        // This is surface routing, never additional proof authority. If
        // either outcome cannot decide the guard, retain the existing refusal.
        // Distinct owners already select different lexical arms. A generated
        // selector is needed only to distinguish outcomes of the same owner.
        let distinct_terminal_suffixes = !routed_by_arm
            && post_paths.windows(2).any(|pair| {
                proof_execution.departure_id(pair[0].index)
                    == proof_execution.departure_id(pair[1].index)
                    && !pair[0].same_suffix(&pair[1])
            });
        if distinct_terminal_suffixes
            && let [a, b] = post_paths.as_mut_slice()
            && a.choices.is_empty()
            && b.choices.is_empty()
            && let (Some(first), Some(second), Some(condition)) =
                (a.outcome, b.outcome, terminal_outcome_selector)
            && first != second
        {
            // Each generated selector proves the whole remaining contract.
            // There are no written choices whose offsets would need shifting.
            for (path, value) in [(a, first), (b, second)] {
                path.body.written.insert(0, ProofTactic::Finish);
                path.choices.push(SurfacePathChoice {
                    occurrence: usize::MAX,
                    selector: SurfacePathSelector::Proposition(condition.clone()),
                    value,
                    tactic_offset: 0,
                    scope_end: None,
                });
            }
        }
        if distinct_terminal_suffixes {
            for path in &mut post_paths {
                path.terminal = Some(direct_view.terminal_statement_choices(path.index));
            }
        }
        let has_written_choices = post_paths
            .iter()
            .flat_map(|path| &path.choices)
            .any(|choice| !matches!(choice.selector, SurfacePathSelector::Open(..)));
        let has_post_execution_choices = has_written_choices
            || post_paths
                .iter()
                .filter_map(|path| path.terminal.as_ref())
                .any(|choices| !matches!(choices, Ok(choices) if choices.is_empty()));
        let completed_strategy = outcome_substrate.finish_contract_execution(contract_owner)?;
        let completed_execution = std::sync::Arc::clone(completed_strategy.execution());
        for theorem in &mut verified {
            theorem.checked_execution = std::sync::Arc::clone(&completed_execution);
        }
        // A context that recorded a proof-branch choice appends its
        // post-execution tactics as a flat suffix after the choice point,
        // where cross-context synthesis will place the surface `if`.
        // Appending them by execution-branch leaf would graft one case's
        // closers onto execution paths the case excluded.
        let append_post_and_closers = |steps: &mut Vec<ProofStep>,
                                       claim: Option<usize>|
         -> Result<(), String> {
            if scoped_exit {
                let paths = post_paths
                    .iter()
                    .map(|path| path.body.suffix(path.closer(claim)))
                    .collect::<Result<Vec<_>, _>>()?;
                return append_execution_paths(steps, &paths, true);
            }
            if let [path] = post_paths.as_slice()
                && path.body.written.iter().any(|t| {
                    matches!(
                        t,
                        ProofTactic::If(_) | ProofTactic::Cases(_) | ProofTactic::Match(_)
                    )
                })
            {
                append_surface_steps_flat(steps, path.body.suffix(path.closer(claim))?);
                return Ok(());
            }
            // Place all bodies before any closers, preserving error order.
            for tails in [false, true] {
                let mut scripts = post_paths.iter().map(|path| {
                    if tails {
                        path.closer(claim)
                    } else {
                        &path.body
                    }
                });
                if scripts.clone().all(|p| p.written.is_empty()) {
                    continue;
                }
                let invalid = |error| format!("path contained a non-simple tactic: {error}");
                if retained_surface.path_choices.is_empty() {
                    let paths = scripts
                        .map(|p| p.steps().map(<[_]>::to_vec).map_err(invalid))
                        .collect::<Result<Vec<_>, _>>()?;
                    append_surface_steps_by_leaf(steps, &paths, call_edges.map(Vec::as_slice))?;
                } else if let Some(common) = scripts.next() {
                    if !scripts.all(|p| p.written == common.written) {
                        return Err("proof-branch context paths need differing surface tactics after the branch choice".into());
                    }
                    append_surface_steps_flat(steps, common.steps().map_err(invalid)?.to_vec());
                }
            }
            Ok(())
        };
        // A private exit already has a checked source owner. Route it
        // before synthesizing choices so unrelated C leaves never need an
        // invented common condition. Deferred choices within an exit stay
        // local to its own certificate.
        let has_departures = post_paths
            .iter()
            .any(|path| proof_execution.departure_id(path.index).is_some());
        let append_owned_paths = |steps: &mut Vec<ProofStep>, claim| {
            let mut private = BTreeMap::<usize, Vec<_>>::new();
            let mut live = Vec::new();
            for path in &post_paths {
                let mut alternative = path.alternative(claim)?;
                if let Some(id) = proof_execution.departure_id(path.index) {
                    private.entry(id).or_default().push(alternative);
                } else {
                    alternative.boolean_return =
                        checked_boolean_return(execution.paths()[path.index].outcome());
                    alternative.terminal_choices = path.terminal.as_ref();
                    live.push(alternative);
                }
            }
            let render = synthesize_surface_alternatives_with_returns;
            let mut suffixes = private
                .into_iter()
                .map(|(id, paths)| Ok((id, render(paths)?)))
                .collect::<Result<BTreeMap<_, _>, String>>()?;
            append_departures(steps, &mut suffixes, None)?;
            if !suffixes.is_empty() {
                return Err("finished arm lost its certificate".into());
            }
            // A single return step can produce several outcomes, for
            // example through short-circuit evaluation. After routing
            // the private exits, its cases share the same surface leaf.
            if live.len() == 1
                || (!live.is_empty() && matches!(surface_frontier, Some(ProofStep::Step)))
            {
                append_surface_steps_in_order(steps, render(live)?);
            } else if !live.is_empty() {
                let paths = live
                    .into_iter()
                    .map(|path| render(vec![path]))
                    .collect::<Result<Vec<_>, _>>()?;
                append_execution_paths(steps, &paths, true)?;
            }
            Ok(())
        };
        let keep_scopes = post_paths.iter().any(PostExecutionPath::requires_scope);
        let append_paths_by_leaf = |steps: &mut Vec<ProofStep>, claim| {
            append_post_execution_paths_by_surface_leaf(
                steps,
                &post_paths,
                claim,
                |index| direct_view.surface_step_branch_path(index, &retained_surface.steps),
                |index| checked_boolean_return(execution.paths()[index].outcome()),
            )
        };
        let append_paths = |steps: &mut Vec<ProofStep>, claim: Option<usize>| {
            if has_departures {
                return append_owned_paths(steps, claim);
            }
            if !keep_scopes && !has_post_execution_choices {
                return append_post_and_closers(steps, claim);
            }
            match synthesize_post_execution_paths(&post_paths, claim, has_written_choices) {
                Ok(suffix) => {
                    if keep_scopes {
                        append_surface_steps_in_order(steps, suffix);
                    } else {
                        for step in suffix {
                            append_surface_step_to_leaves(steps, step);
                        }
                    }
                    Ok(())
                }
                // A scoped suffix reports the more specific leaf failure.
                // An ordinary split retains the original synthesis diagnostic.
                Err(_) if keep_scopes => append_paths_by_leaf(steps, claim),
                Err(message) => append_paths_by_leaf(steps, claim).map_err(|_| message),
            }
        };
        // Failed routing blocks the entire expansion. Its partial steps are
        // local to this attempt and never become a theorem's certificate.
        let mut expand = |claim| -> Result<_, ClickError> {
            let mut expanded = retained_surface.clone();
            append_loop_return_closers(&mut expanded.steps, &loop_return_closures, claim)?;
            complete_loop_return_expansion(
                expansion_capture.as_deref_mut(),
                &expanded.steps,
                &loop_return_closures,
            )?;
            if let Err(message) = append_paths(&mut expanded.steps, claim) {
                expanded.block(message);
            }
            let certificate = expanded
                .blocker
                .is_none()
                .then(|| ProofCertificate::from_steps(expanded.steps))
                .transpose()?;
            Ok((certificate, expanded.blocker))
        };
        // Admit once per contract or individual claim, then share across
        // all theorems produced for that target.
        if proof_context.constants.grouped_contract {
            let (certificate, blocker) = expand(None)?;
            for theorem in &mut verified {
                theorem.expanded_proof = certificate.clone();
                theorem.expansion_blocker = blocker.clone();
            }
        } else {
            for (index, claim) in claims.iter().enumerate() {
                let (certificate, blocker) = expand(Some(index))?;
                let verified_claim = claim.verified_claim();
                for theorem in &mut verified {
                    if theorem.claim == verified_claim {
                        theorem.expanded_proof = certificate.clone();
                        theorem.expansion_blocker = blocker.clone();
                    }
                }
            }
        }
        // Nothing may follow a split whose arms all left it, so the implicit
        // tail there has no place of its own: its steps go into the arms. The
        // last step of the certificate holds the split with them in place.
        let split_before_tail = (expansion_capture.is_some()
            && proof_execution.presentation.continuation.follows_split())
        .then(|| {
            let written = match certificate_tactics.split_last()? {
                (ProofTactic::ImplicitSolve, written) => written,
                _ => &certificate_tactics[..],
            };
            let (split, before) = written.split_last()?;
            let certificate = verified.first()?.expanded_proof.as_ref()?;
            let first = source_tactic_count(before);
            Some(SplitBeforeTail {
                first,
                tail: first + source_tactic_count(std::slice::from_ref(split)),
                step: certificate.steps().last()?.clone(),
            })
        })
        .flatten();
        if tactic_expansion_capture_is_active(expansion_capture.as_deref())
            && expansion_capture
                .as_ref()
                .is_none_or(|capture| capture.batch.is_none())
            && let Some(deferred) = selected_capture.as_ref()
        {
            finish_deferred_expansion(
                expansion_capture.as_deref_mut(),
                deferred,
                &retained_surface,
                &deferred_capture_tactics_by_path,
                &deferred_capture_branches_by_path,
                &implicit_closure_by_path,
                &deferred_capture_prefixes_by_path,
                &post_paths,
                call_edges,
                split_before_tail.as_ref(),
            );
        }
        if let Some(capture) = expansion_capture.as_deref_mut()
            && capture.batch.is_some()
        {
            for (index, paths) in batch_capture_paths {
                let Some(deferred) = batch_captures.get(&index) else {
                    continue;
                };
                if let Some(batch) = &mut capture.batch {
                    batch.active_source = Some(deferred.source_index);
                }
                let branches = paths
                    .iter()
                    .map(|(path, _, _)| {
                        (
                            direct_view.surface_branch_path(*path, &deferred.branch_skeleton),
                            checked_boolean_return(execution.paths()[*path].outcome()),
                        )
                    })
                    .collect::<Vec<_>>();
                let prefixes = paths
                    .iter()
                    .map(|(_, _, prefix)| *prefix)
                    .collect::<Vec<_>>();
                let implicit = paths
                    .iter()
                    .map(|(path, tactics, _)| {
                        tactics.is_empty()
                            || batch_implicit_closure.get(path).copied().unwrap_or(false)
                    })
                    .collect::<Vec<_>>();
                let deltas = paths
                    .into_iter()
                    .map(|(_, tactics, _)| tactics)
                    .collect::<Vec<_>>();
                finish_deferred_expansion(
                    Some(capture),
                    deferred,
                    &retained_surface,
                    &deltas,
                    &branches,
                    &implicit,
                    &prefixes,
                    &post_paths,
                    call_edges,
                    split_before_tail.as_ref(),
                );
                if let Some(target) = capture.target_mut(deferred.source_index) {
                    target.replaces_from =
                        crate::surface::expansion::take_expansion_replaces_from();
                }
            }
        }
        if !verified.is_empty() {
            let preferred = verified
                .iter()
                .any(|theorem| !theorem.frontier_loop_rules.is_empty());
            completed_strategy
                .with_loop_rules(proof_execution.core.frontier_loop_rules.to_vec().into())
                .publish(preferred);
        }
        Ok(verified)
    })();
    result.map_err(|error| add_proof_branch_path(error, branch_path))
}

/// The written split an implicit tail follows, when no arm reaches the tail.
struct SplitBeforeTail {
    /// The source index of the split, and of the tail after it.
    first: usize,
    tail: usize,
    /// The split with every arm's own closing steps.
    step: ProofStep,
}

#[allow(clippy::too_many_arguments)]
fn finish_deferred_expansion(
    expansion_capture: Option<&mut ExpansionCapture>,
    deferred: &DeferredTacticCapture,
    retained_surface: &ProofCertificateBuilder,
    deferred_capture_tactics_by_path: &[Vec<ProofTactic>],
    deferred_capture_branches_by_path: &[(Option<Vec<bool>>, Option<bool>)],
    implicit_closure_by_path: &[bool],
    deferred_capture_prefixes_by_path: &[(usize, usize)],
    post_paths: &[PostExecutionPath],
    call_edges: Option<&Vec<bool>>,
    split_before_tail: Option<&SplitBeforeTail>,
) {
    // A tactic whose claims all closed by exact checks or grouped
    // transitions contributes no surface tactics of its own (see
    // `ClosedClaim::claim_tactics`): its exact expansion is empty and
    // the tactic is simply removed. Grafting the enclosing branch
    // skeleton around empty leaves would instead re-split every
    // already-merged execution path at path end, losing the
    // execution-path/branch-trace pairing certificate validation keeps —
    // proof-level `if` conditions lower at each path's own outcome, so
    // an alien path meets another path's branch conditions as
    // contradictory facts it cannot use.
    let mut capture = ProofCertificateBuilder::default();
    let path_independent_capture = !deferred_capture_tactics_by_path.is_empty()
        && deferred_capture_tactics_by_path
            .windows(2)
            .all(|pair| pair[0] == pair[1]);
    // Paths that disagree — a certificate found on one, the implicit
    // exact closer on the others — cannot be stitched without the
    // branch skeleton. When every path is closable by that exact
    // closer the tactic contributes nothing on any of them and is
    // removed, exactly as when no path produced a certificate; the
    // certificate one path happened to find is not evidence the
    // others needed one.
    let contributes_no_tactics = deferred_capture_tactics_by_path
        .iter()
        .all(|tactics| tactics.is_empty())
        || (!path_independent_capture
            && deferred_capture_branches_by_path
                .iter()
                .all(|(branch, _)| branch.is_none())
            && implicit_closure_by_path.iter().all(|closable| *closable));
    if let Some(split) = split_before_tail
        && split.tail == deferred.source_index
        && deferred_capture_tactics_by_path
            .iter()
            .any(|tactics| !tactics.is_empty())
    {
        capture.steps = vec![split.step.clone()];
        crate::surface::expansion::note_expansion_replaces_from(split.first);
        finish_tactic_expansion_capture(expansion_capture, &capture, false);
        return;
    }
    if !contributes_no_tactics && path_independent_capture {
        // Every path produced the same checked expansion. It stands
        // at the selected source site, including inside an existing
        // proof branch. Repeating that branch here could evaluate a
        // caller local after return, when it is no longer in scope.
        match ProofCertificate::from_proof_tactics(&deferred_capture_tactics_by_path[0]) {
            Ok(proof) => capture.steps = proof.steps().to_vec(),
            Err(error) => capture.block(format!(
                "deferred expansion produced a non-simple proof: {error}"
            )),
        }
    } else if !contributes_no_tactics
        && deferred.can_expand_execution_prefix
        && surface_has_repeated_branch_conditions(&retained_surface.steps)
        && deferred.post_execution_index != DeferredTacticCapture::NESTED
        && retained_surface.path_choices.is_empty()
        && deferred_capture_tactics_by_path.len() == post_paths.len()
    {
        // Reuse the execution prefix at its original branch points.
        // Repeating only its guards at function exit can reread a
        // mutable local or a loop statement's overwritten state.
        // The selected closer therefore expands the checked prefix
        // too, putting each delta in the leaf where it was checked.
        capture = retained_surface.clone();
        // Retain offsets during checking; copy syntax only now,
        // when it belongs to the requested expansion's output.
        let path_tactics = deferred_capture_prefixes_by_path
            .iter()
            .zip(deferred_capture_tactics_by_path)
            .enumerate()
            .map(|(index, ((post_end, closer_end), delta))| {
                post_paths[index].body.written[..*post_end]
                    .iter()
                    .chain(&post_paths[index].grouped.written[..*closer_end])
                    .chain(delta)
                    .cloned()
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        if let Err(message) = append_surface_tactics_by_leaf(
            &mut capture.steps,
            &path_tactics,
            call_edges.map(Vec::as_slice),
        ) {
            capture.block(message);
        } else {
            crate::surface::expansion::note_expansion_replaces_from(0);
        }
    } else if !contributes_no_tactics {
        let mut capture_tactics = deferred.branch_skeleton.as_ref().clone();
        let mut split_leaves = captured_boolean_return_splits(
            deferred_capture_tactics_by_path,
            deferred_capture_branches_by_path,
        );
        for ((branch_path, _), path_tactics) in deferred_capture_branches_by_path
            .iter()
            .zip(deferred_capture_tactics_by_path)
        {
            let appended = match branch_path {
                Some(branch_path) => {
                    let split;
                    let suffix = if let Some(leaf) = split_leaves.get_mut(branch_path) {
                        split = leaf.take();
                        let Some(tactics) = &split else {
                            continue;
                        };
                        tactics
                    } else {
                        path_tactics
                    };
                    append_surface_tactics_at_branch_path(&mut capture_tactics, branch_path, suffix)
                }
                None => append_surface_tactics_at_every_leaf(&mut capture_tactics, path_tactics),
            };
            if let Err(message) = appended {
                capture.block(message);
                break;
            }
        }
        if capture.blocker.is_none() {
            match ProofCertificate::from_proof_tactics(&capture_tactics) {
                Ok(proof) => capture.steps = proof.steps().to_vec(),
                Err(error) => capture.block(format!(
                    "deferred expansion produced a non-simple proof: {error}"
                )),
            }
        }
    }
    finish_tactic_expansion_capture(expansion_capture, &capture, contributes_no_tactics);
}

fn captured_boolean_return_splits<'a>(
    tactics: &[Vec<ProofTactic>],
    branches: &'a [(Option<Vec<bool>>, Option<bool>)],
) -> BTreeMap<&'a Vec<bool>, Option<Vec<ProofTactic>>> {
    // An unknown route may share any leaf. Keep the ordinary stitch in
    // that case so no outcome is omitted from a generated result split.
    let mut leaves = BTreeMap::<_, Vec<_>>::new();
    for ((branch, boolean_return), tactics) in branches.iter().zip(tactics) {
        let Some(branch) = branch else {
            return BTreeMap::new();
        };
        leaves
            .entry(branch)
            .or_default()
            .push((*boolean_return, tactics));
    }
    leaves
        .into_iter()
        .filter_map(|(branch, paths)| {
            if paths.windows(2).all(|pair| pair[0].1 == pair[1].1) {
                return None;
            }
            let proofs = paths
                .into_iter()
                .map(|(value, tactics)| {
                    Some((value, ProofCertificate::from_proof_tactics(tactics).ok()?))
                })
                .collect::<Option<Vec<_>>>()?;
            let split =
                boolean_return_split(proofs.iter().map(|(value, proof)| (*value, proof.steps())))?
                    .ok()?;
            Some((
                branch,
                Some(ProofCertificate::from_validated_steps(vec![split]).to_proof_tactics()),
            ))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as t;
    use crate::surface::tests::raw_root_comparison;

    fn post_path(body: Vec<ProofTactic>, grouped: Vec<ProofTactic>) -> PostExecutionPath {
        PostExecutionPath {
            index: 0,
            body: PostTactics::new(body),
            grouped: PostTactics::new(grouped),
            per_claim: vec![],
            choices: vec![],
            outcome: None,
            terminal: None,
        }
    }

    #[test]
    fn grouped_and_individual_expansions_use_the_same_body_and_the_selected_closer() {
        let mut path = post_path(vec![ProofTactic::Step], vec![ProofTactic::Enumerate]);
        path.per_claim
            .push(PostTactics::new(vec![ProofTactic::CloseByFact]));
        for (claim, closer) in [
            (None, ProofTactic::Enumerate),
            (Some(0), ProofTactic::CloseByFact),
        ] {
            let suffix =
                synthesize_post_execution_paths(std::slice::from_ref(&path), claim, false).unwrap();
            assert_eq!(
                ProofCertificate::from_steps(suffix)
                    .unwrap()
                    .to_proof_tactics(),
                vec![ProofTactic::Step, closer]
            );
        }
    }

    #[test]
    fn normalized_post_proof_keeps_separate_and_combined_error_offsets() {
        let path = post_path(vec![ProofTactic::Step], vec![ProofTactic::Solve]);
        let (body, tail) = (&path.body, &path.grouped);
        let separate = ProofCertificate::from_proof_tactics(&tail.written).unwrap_err();
        let combined =
            ProofCertificate::from_proof_tactics(&[ProofTactic::Step, ProofTactic::Solve])
                .unwrap_err();
        let first = body.steps().unwrap();
        assert_eq!(
            path.alternative(None).err().unwrap(),
            format!("post-execution closer is not simple: {separate}")
        );
        assert_eq!(
            body.suffix(tail).unwrap_err(),
            format!("path contained a non-simple tactic: {combined}")
        );
        assert!(std::ptr::eq(first, body.steps().unwrap()));
    }

    #[test]
    fn deferred_cases_retain_prefixes_closers_and_duplicate_execution_paths() {
        let condition = SyntaxProposition::PredicateCall {
            name: "P".into(),
            arguments: vec![].into(),
        };
        let mut paths = [true, true, false, false].map(|value| {
            let mut path = post_path(
                vec![
                    ProofTactic::Step,
                    if value {
                        ProofTactic::CloseByFact
                    } else {
                        ProofTactic::Enumerate
                    },
                ],
                vec![ProofTactic::Enumerate],
            );
            path.choices.push(SurfacePathChoice {
                occurrence: 7,
                selector: SurfacePathSelector::Proposition(condition.clone()),
                value,
                tactic_offset: 1,
                scope_end: None,
            });
            path
        });
        let steps = synthesize_post_execution_paths(&paths, None, true).unwrap();
        let [
            ProofStep::Step,
            ProofStep::If {
                condition: actual,
                then_proof,
                else_proof,
                ..
            },
        ] = steps.as_slice()
        else {
            panic!("deferred branch lost its shared prefix");
        };
        assert_eq!(actual, &condition);
        assert_eq!(
            then_proof.steps(),
            &[ProofStep::CloseByFact, ProofStep::Enumerate]
        );
        assert_eq!(
            else_proof.steps(),
            &[ProofStep::Enumerate, ProofStep::Enumerate]
        );
        paths[1].body = PostTactics::new(vec![ProofTactic::Enumerate, ProofTactic::CloseByFact]);
        assert_eq!(
            synthesize_post_execution_paths(&paths, None, true).unwrap_err(),
            "certified paths do not share one branch prefix"
        );
    }

    #[test]
    fn unsupported_shape_diagnostic_blames_no_tactic() {
        let error = checked_driver_refusal("3:5", &["3:5".to_string()], Decline::Shape);

        assert!(error.message().contains("no checked proof driver accepts"));
        assert!(
            error
                .message()
                .contains("none reported a tactic it refused")
        );
        assert_eq!(error.kind(), ClickErrorKind::Internal);
        // A decline records no tactic, so none is blamed and the script is
        // not called valid.
        assert!(!error.message().contains("It reached tactic"));
        assert!(!error.message().contains("proof script is valid"));
    }

    #[test]
    fn unplaced_shape_diagnostic_names_the_tactic_it_reached() {
        let error = checked_driver_refusal(
            "f.ensures_0",
            &["f.ensures_0".to_string()],
            Decline::Unplaced {
                tactic: "if",
                index: 4,
            },
        );

        assert!(
            error
                .message()
                .contains("the structural driver reached the `if` at tactic 4"),
            "{}",
            error.message()
        );
        assert!(!error.message().contains("could not identify why"));
        assert_eq!(error.kind(), ClickErrorKind::Internal);
    }

    #[test]
    fn inconsistent_context_is_not_sibling_path_evidence() {
        let left = t::int32_var(Variable(1));
        let right = t::int32_var(Variable(2));
        let assumptions = PureFactContext::new()
            .assume_proposition(Proposition::condition_is(
                raw_root_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    &left,
                    &right,
                ),
                true,
            ))
            .assume_proposition(Proposition::condition_is(
                raw_root_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::LessThan,
                    &right,
                    &left,
                ),
                true,
            ));
        let right_term = right;
        // A fact whose negation is *exactly* available still registers as a
        // conflict, and the inconsistency guard is what stops that conflict
        // from being read as sibling-path evidence.
        let exactly_refuted = Proposition::condition_is(
            raw_root_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &right_term,
                &left,
            ),
            false,
        );
        assert_eq!(
            proof_case_fact_conflicts(&exactly_refuted, &assumptions),
            Err(())
        );

        // An unrelated fact is not evidence either, but for a narrower
        // reason since the general prover left the kernel: the exact routes
        // report no conflict at all rather than deriving one by explosion.
        let unrelated = Proposition::condition_is(
            raw_root_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &t::int32_var(Variable(2)),
                &t::int32_literal(10),
            ),
            true,
        );
        assert_eq!(
            proof_case_fact_conflicts(&unrelated, &assumptions),
            Ok(false)
        );
    }

    #[test]
    fn consistent_exact_conflict_remains_sibling_path_evidence() {
        let condition = raw_root_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            &t::int32_var(Variable(1)),
            &t::int32_literal(10),
        );
        let assumptions = PureFactContext::new()
            .assume_proposition(Proposition::condition_is(condition.clone(), false));
        let fact = Proposition::condition_is(condition, true);

        assert_eq!(proof_case_fact_conflicts(&fact, &assumptions), Ok(true));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/surface/proof/claim_proofs/tests.rs");
    }
}

#[cfg(test)]
mod evidence_tests {
    use super::*;

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn outcome_resource_evidence_rejects_missing_wrong_claim_and_wrong_path() {
        let source = r#"
            resource marker() { fact 0 == 0; }
            verifying "zero.c";
            int32 zero() { owns marker(); ensures result == 0; }
        "#;
        let verified =
            verify_c_sources(source, &[("zero.c", "int32 zero() { return 0; }")]).unwrap();
        let resource_claim = verified
            .iter()
            .find(|theorem| {
                matches!(&theorem.claim,
            VerifiedClaim::Ensure { clause, .. } if matches!(clause.ensure(), Ensure::Resource(_)))
            })
            .unwrap();
        let VerifiedClaim::Ensure { index, clause } = &resource_claim.claim else {
            unreachable!()
        };
        let Ensure::Resource(resource) = clause.ensure() else {
            unreachable!()
        };
        let execution = &resource_claim.checked_execution;
        let path = &execution.paths()[0];
        let Proposition::ProgramFunctionVerifies {
            state,
            arguments,
            outcome,
            ..
        } = implication_body(path.theorem().proposition())
        else {
            panic!("checked function path")
        };
        let key = FunctionContractClaimKey::Ensure(*index);
        let facts = PureFactStore::from_ordered(&path.assumptions().pure_facts());
        let checked = prove_ensure_resource(
            execution,
            key.clone(),
            "resource evidence",
            0,
            crate::kernel::ExecutionFacts::new,
            &facts,
            resource,
            clause.borrowed(),
            ParameterBinding::new(&[], arguments),
            state,
            state,
            outcome,
            None,
            false,
            None,
        )
        .unwrap();
        let closure = ClaimClosure::resource(ClaimCertificate::GroupedTransition, checked);
        closure.require_evidence(execution, 0, &key).unwrap();
        assert!(closure.require_evidence(execution, 1, &key).is_err());
        assert!(
            closure
                .require_evidence(execution, 0, &FunctionContractClaimKey::Ensure(index + 1))
                .is_err()
        );
        assert!(
            closure
                .require_evidence(&CheckedFunctionExecution::clone(execution), 0, &key)
                .is_err()
        );
        assert!(
            ClaimClosure::default()
                .require_evidence(execution, 0, &key)
                .is_err()
        );
        assert!(
            ClaimClosure::vacuous(execution, 0, key, ClaimCertificate::ExactCheck).is_err(),
            "a returning path cannot supply divergent-claim evidence"
        );
    }

    #[test]
    fn outcome_vacuity_requires_the_checked_divergent_path() {
        let source = r#"
            verifying "spin.c";
            int32 spin() diverges { ensures 0 == 1; } by {
                loop diverges { invariant 0 == 0; initialize by close();
                    maintain by { step(); }
                }
                close();
            }
        "#;
        let verified = verify_c_sources(
            source,
            &[("spin.c", "int32 spin() { while (1) {} return 0; }")],
        )
        .unwrap();
        let execution = &verified[0].checked_execution;
        let key = FunctionContractClaimKey::Ensure(0);
        let closure =
            ClaimClosure::vacuous(execution, 0, key.clone(), ClaimCertificate::ExactCheck).unwrap();
        closure.require_evidence(execution, 0, &key).unwrap();
        assert!(closure.require_evidence(execution, 1, &key).is_err());
        assert!(ClaimClosure::vacuous(execution, 1, key, ClaimCertificate::ExactCheck).is_err());
    }
}

/// The entry facts a proof starts from: the kernel's contract entry, seen
/// the way the contract's source states it.
/// The refusal of a return fold whose proof assumed `fact` without the path
/// justifying it. It names the fact as written and is placed at the
/// post-return tactic that introduced it, the first whose successor holds
/// it, with the path's checked proof state for `--trace-proof`. A fact the
/// path already held when execution returned keeps the final tactic's site.
fn unjustified_return_fact_error(
    proof: &Proof<'_>,
    facts_before_tactic: &[(usize, PureFactStore)],
    fact: &Proposition,
    message: &str,
    path_index: usize,
) -> ClickError {
    let introduced_at = facts_before_tactic
        .iter()
        .enumerate()
        .find(|(index, (_, before))| {
            !before.contains(fact)
                && facts_before_tactic
                    .get(index + 1)
                    .map_or(proof.facts(), |(_, after)| after)
                    .contains(fact)
        })
        .map(|(_, (source_index, _))| *source_index)
        .filter(|source_index| *source_index != usize::MAX);
    let site = introduced_at.map_or_else(
        || proof.clone(),
        |source_index| proof.at_source_tactic(source_index),
    );
    site.return_fold_certification_error(message.to_owned(), Some(fact.clone()), path_index)
}

#[cfg(test)]
mod contract_closing_tests {
    use super::*;

    #[test]
    fn missing_kernel_claim_is_refused_during_contract_closing() {
        let function = crate::kernel::program_function(
            ProgramType::Int32,
            "missing",
            vec![],
            crate::kernel::program_return(crate::kernel::program_expression::int32_literal(0)),
        );
        let outcome = FunctionOutcome::Return {
            value: crate::kernel::int32(0).into(),
            state: Box::new(ExecutionState::new()),
        };
        let error = contract_closing_goal(
            &function,
            None,
            Some(&FunctionContractClaimTarget::EnsureProposition(0)),
            &ExecutionState::new(),
            &[],
            &outcome,
            &PureFactContext::new(),
            &mut None,
            None,
        )
        .unwrap_err();
        assert!(
            error
                .message()
                .contains("no postcondition at contract index 0"),
            "{error}"
        );
    }
}

/// Puts the contract's named resource binders in the proof's scope, so the
/// points the proof records name their instances by the binder the reader
/// wrote. One insert per declared binder.
pub(in crate::surface) fn bind_contract_scope_names(
    recorded_states: &mut RecordedStates,
    function: &FunctionBlock,
) {
    recorded_states.unnamed_entry_resource_calls = function.unnamed_entry_resource_calls.clone();
    let requires = function
        .requires
        .iter()
        .filter_map(|requirement| match requirement {
            Requirement::Resource(ResourceClause::Named { binding, resource }) => {
                Some((binding, resource))
            }
            _ => None,
        });
    let ensures = function
        .ensures
        .iter()
        .filter_map(|ensure| match &ensure.ensure {
            Ensure::Resource(ResourceClause::Named { binding, resource }) => {
                Some((binding, resource))
            }
            _ => None,
        });
    for (binding, resource) in requires.chain(ensures) {
        crate::instrumentation::record_deterministic_work(1);
        if let ResourceClause::Declared { name, .. } = resource.as_ref()
            && let Some(identity) = binding.identity.instance()
            && !binding.unnamed
        {
            recorded_states.bind_scope_name(&binding.name, identity, name);
        }
    }
}
