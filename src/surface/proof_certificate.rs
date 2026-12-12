//! Proof certificates: the checked tactic steps a proof records, their structural paths and errors, and the validation that a certificate's steps and tactics are well formed.

use super::*;

/// A structured proof containing only surface-expressible simple tactics.
///
/// Unlike [`ProofTactic`], this type cannot contain smart tactics or
/// internal-only implementation operations. Smart tactics should ultimately
/// return this type directly; printing it is then a structural conversion
/// back to ordinary `.click` syntax.
///
/// The step list is shared, not copied. A certificate is cloned once per
/// certified path and once per claim on that path, and a structured step owns
/// its child certificates, so a deep copy would make cloning and comparing a
/// finished proof quadratic in the joined path structure. Sharing also gives
/// equality a pointer fast path: the identical certificate every claim of one
/// function carries is recognized in constant time instead of being walked.
#[derive(Clone, Debug, Eq)]
pub struct ProofCertificate {
    pub(super) steps: std::sync::Arc<Vec<ProofStep>>,
    // Presentation only: the checked C split proved this arm unreachable.
    pub(super) pruned_execution_arm: bool,
    // Synthetic entry steps for replay when this arm is written under a proof `if`.
    checked_branch_entry_steps: Option<u8>,
}

impl PartialEq for ProofCertificate {
    fn eq(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.steps, &other.steps) || self.steps == other.steps
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateConjunct {
    proposition: SyntaxProposition,
    proof: ProofCertificate,
}

/// One checked step in a [`ProofCertificate`].
///
/// Unlike [`ProofTactic`], this representation has no smart-tactic variants.
/// Structured steps own recursively explicit child certificates, so a
/// certificate's checkable shape is enforced by the Rust type rather than
/// recovered later from [`ProofTactic::class`]. Compatibility normalization
/// is retained for verification and is refused when exporting a proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofStep {
    Finish,
    Match {
        scrutinee: SyntaxTerm,
        ensuring: Option<Vec<ProofAssertion>>,
        arms: Vec<CertificateInductionArm>,
        /// The checked shared tail of an execution match with finishing arms.
        continuation: Option<Box<ProofCertificate>>,
    },
    CloseInvariantsBy(Box<ProofCertificate>),
    All(Vec<CertificateConjunct>),
    Both {
        conjuncts: [Option<std::sync::Arc<SyntaxProposition>>; 2],
        left_proof: Box<ProofCertificate>,
        right_proof: Box<ProofCertificate>,
    },
    /// `let name = <point>;`; it changes no state.
    PointLet {
        name: String,
        point: crate::surface::ProgramPointRef,
    },
    /// A checked step and the explicit proofs of its open obligations.
    StepProved {
        step: Box<ProofStep>,
        proof: StepProofCertificate,
    },
    Step,
    StepContract(ContractApplication),
    /// Name the scalar value assigned by this checked statement.
    StepBind(String),
    StepCall(CallBinderTransport),
    /// One application of a user-defined tactic's verified contract.
    UserTactic(CallBinderTransport),
    Reveal(SyntaxProposition),
    UnfoldResource(ResourceClause),
    /// `let { witness: name, ... } = unfold(resource)` on a declared
    /// resource: the unfold, with each named `let ... where` witness of the
    /// opened body bound to a proof name.
    UnfoldWitnesses {
        resource: ResourceClause,
        names: Vec<(String, String)>,
    },
    FoldResource(ResourceClause),
    CreateResource(ResourceClause),
    DestroyResource(ResourceClause),
    ReleaseView(ResourceClause),
    Induct {
        parameter: String,
        hypothesis: String,
    },
    ApplyInduction {
        hypothesis: String,
        arguments: Vec<SyntaxTerm>,
    },
    ApplyFact(SyntaxProposition),
    ApplyFactUsing {
        fact: SyntaxProposition,
        premises: Vec<SyntaxProposition>,
    },
    ApplyTheorem(TheoremApplication),
    /// A planner candidate carrying the exact evidence it selected.
    /// Successful checking records a bare application whose premises replay.
    ApplyPlannedTheorem {
        application: TheoremApplication,
        premises: Vec<SyntaxProposition>,
    },
    ObserveResource(ResourceClause),
    ObserveSubject(ResourceSubject),
    /// Checked operation on iterated guarded ownership.
    Iterated(IteratedTactic),
    Witness(ProofWitness),
    LetSatisfy(ProofLetSatisfy),
    Choose(ProofChoice),
    CheckTerminationLocal(String),
    CheckTerminationComponent {
        function: String,
        strict: bool,
    },
    CheckTerminationCallbacks,
    CloseByFact,
    ArithmeticUsing(Vec<SyntaxProposition>),

    Intro,
    IntroAs(String),
    IntroBinder(SurfaceBinder),
    IntroBlock {
        binder: Option<SurfaceBinder>,
        body: Box<ProofCertificate>,
    },
    Enumerate,
    CloseUnreachable,
    Rewrite(SyntaxProposition),
    Preserve(SyntaxProposition),
    /// Substitute consecutive universal binders, preserving the residual body and guards.
    Instantiate {
        quantified: SyntaxProposition,
        arguments: Vec<SyntaxTerm>,
    },
    Have {
        proposition: SyntaxProposition,
        proof: Box<ProofCertificate>,
    },
    Open {
        resource: OpenTarget,
        proof: Box<ProofCertificate>,
        /// The closing fold's proof of its one open body fact.
        deferred_tail: Option<DeferredOpenTail>,
    },
    If {
        condition: SyntaxProposition,
        ensuring: Option<Vec<ProofAssertion>>,
        then_proof: Box<ProofCertificate>,
        else_proof: Box<ProofCertificate>,
    },
    Cases {
        disjunction: SyntaxProposition,
        ensuring: Option<Vec<ProofAssertion>>,
        left_proof: Box<ProofCertificate>,
        right_proof: Box<ProofCertificate>,
    },
    Branch {
        ensuring: Option<Vec<ProofAssertion>>,
        then_proof: Box<ProofCertificate>,
        else_proof: Box<ProofCertificate>,
    },
    Dispatch {
        ensuring: Option<Vec<ProofAssertion>>,
        labels: DispatchLabels,
        arms: Vec<ProofCertificate>,
        finished: Vec<usize>,
        continuation: Option<Box<ProofCertificate>>,
    },
    CallOutcomes {
        ensuring: Option<Vec<ProofAssertion>>,
        payload_bindings: [Option<String>; 2],
        returned_proof: Box<ProofCertificate>,
        threw_proof: Box<ProofCertificate>,
    },
    Loop(CertificateStructuralClause),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DispatchLabels {
    Cases(Vec<SyntaxProposition>),
    Switch(Vec<Option<i64>>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateStructuralClause {
    pub(super) region: CodeRegion,
    pub(super) source_occurrence: Option<usize>,
    pub(super) label: Option<String>,
    pub(super) decreases: Option<TerminationMeasure>,
    pub(super) diverges: bool,
    pub(super) items: Vec<CertificateStructuralItem>,
    pub(super) resources: Vec<ResourceClause>,
    pub(super) initialize_proof: Option<Box<ProofCertificate>>,
    pub(super) preserve_proof: Option<Box<ProofCertificate>>,
    pub(super) otherwise_proof: Option<Box<ProofCertificate>>,
    pub(super) ensuring: Option<Vec<ProofAssertion>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct CertificateStructuralItem {
    pub(super) claim: SyntaxProposition,
    pub(super) name: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CertificatePathSegment {
    MatchArm(usize),
    InvariantBody,
    Conjunct(usize),
    LeftConjunct,
    RightConjunct,
    Tactic(usize),
    HaveBody,
    OpenBody,
    ThenBranch,
    ElseBranch,
    ReturnedBranch,
    ThrewBranch,
    LeftCase,
    RightCase,
    LoopInitialize,
    LoopPreserve,
    LoopOtherwise,
    StepBody,
    IntroBody,
    StepRequirement(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateError {
    pub(super) tactic_class: TacticClass,
    pub(super) path: Vec<CertificatePathSegment>,
}

impl ProofCertificate {
    pub fn from_proof_tactics(tactics: &[ProofTactic]) -> Result<Self, CertificateError> {
        validate_certificate_tactics(tactics, &mut Vec::new())?;
        Ok(Self {
            pruned_execution_arm: false,
            checked_branch_entry_steps: None,
            steps: std::sync::Arc::new(
                tactics
                    .iter()
                    .map(ProofStep::from_validated_tactic)
                    .collect(),
            ),
        })
    }

    /// Only checked, decided execution splits may create this presentation leaf.
    pub(crate) fn pruned_execution_arm() -> Self {
        Self {
            steps: std::sync::Arc::new(Vec::new()),
            pruned_execution_arm: true,
            checked_branch_entry_steps: None,
        }
    }

    pub(crate) fn is_pruned_execution_arm(&self) -> bool {
        self.pruned_execution_arm
    }

    pub fn steps(&self) -> &[ProofStep] {
        &self.steps
    }

    /// The steps by value, reusing the shared allocation when this is the last
    /// handle to it.
    pub(crate) fn into_steps(self) -> Vec<ProofStep> {
        std::sync::Arc::try_unwrap(self.steps).unwrap_or_else(|shared| (*shared).clone())
    }

    /// Copy-on-write access for the surface stitcher, which grows a
    /// certificate's leaves in place while it is still uniquely owned.
    pub(crate) fn steps_mut(&mut self) -> &mut Vec<ProofStep> {
        std::sync::Arc::make_mut(&mut self.steps)
    }

    /// Whether the two certificates are the same retained object rather than
    /// two equal copies of it. Every claim certified on one function proof
    /// carries the same certificate, so this is what keeps comparing and
    /// cloning them independent of the certificate's size.
    #[cfg(test)]
    pub(crate) fn shares_steps_with(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.steps, &other.steps)
    }

    /// Serializes checked proof lineage as a certificate.
    ///
    /// This is the same admission rule [`Self::from_proof_tactics`] applies to
    /// source tactics: a certificate leaf must be surface-expressible and
    /// simple, and a structured step must own complete explicit child proofs.
    /// The two constructors share [`certificate_step_class`] and
    /// [`CertificateError`] so lineage cannot smuggle in a leaf that source
    /// text could not spell.
    pub(crate) fn from_steps(steps: Vec<ProofStep>) -> Result<Self, ClickError> {
        validate_certificate_steps(&steps, &mut Vec::new()).map_err(|error| {
            ClickError::new(format!(
                "proof lineage produced {error} as a certificate step, which no explicit \
                 proof can spell"
            ))
        })?;
        let certificate = Self {
            pruned_execution_arm: false,
            checked_branch_entry_steps: None,
            steps: std::sync::Arc::new(steps),
        };
        if certificate.contains_arithmetic_using() {
            return Err(ClickError::new(
                "generated proof certificate retained source-only `ArithmeticUsing`; expand the smart request before serialization",
            ));
        }
        Ok(certificate)
    }

    /// [`Self::from_steps`] for one level of a tree whose caller checks the
    /// finished tree for `ArithmeticUsing` once: that check walks every nested
    /// certificate, so applying it at each level a synthesis nests would read
    /// each step once per enclosing level.
    pub(crate) fn from_steps_checking_arithmetic_later(
        steps: Vec<ProofStep>,
    ) -> Result<Self, ClickError> {
        validate_certificate_steps(&steps, &mut Vec::new()).map_err(|error| {
            ClickError::new(format!(
                "proof lineage produced {error} as a certificate step, which no explicit \
                 proof can spell"
            ))
        })?;
        Ok(Self::from_validated_steps(steps))
    }

    /// Steps that were already admitted by a certificate constructor. Nested
    /// certificates are validated where they are built, so re-walking them at
    /// every enclosing construction would be quadratic in the certificate.
    pub(super) fn from_validated_steps(steps: Vec<ProofStep>) -> Self {
        Self {
            pruned_execution_arm: false,
            checked_branch_entry_steps: None,
            steps: std::sync::Arc::new(steps),
        }
    }

    pub(super) fn with_checked_branch_entry_steps(mut self, count: u8) -> Self {
        self.checked_branch_entry_steps = Some(count);
        self
    }

    pub fn to_proof_tactics(&self) -> Vec<ProofTactic> {
        Self::steps_to_proof_tactics(self.steps())
    }

    fn steps_to_proof_tactics(steps: &[ProofStep]) -> Vec<ProofTactic> {
        let mut tactics = Vec::with_capacity(steps.len());
        for step in steps {
            // A loop's back edge closes as a function's exit does: a bundle
            // closed member by member, `have m by { ... }` for each and then
            // the bundle from those facts, is written as those `have`s, and
            // the end of the `maintain` script closes each member from them.
            if let ProofStep::CloseInvariantsBy(body) = step
                && let Some(members) = body.invariant_member_tactics()
            {
                tactics.extend(members);
                continue;
            }
            tactics.push(step.to_proof_tactic());
            if let ProofStep::Match {
                continuation: Some(proof),
                ..
            }
            | ProofStep::Dispatch {
                continuation: Some(proof),
                ..
            } = step
            {
                tactics.extend(proof.to_proof_tactics());
            }
        }
        tactics
    }

    /// Export a checked invariant bundle's members in declaration order.
    /// The bundle planner may split conjunctions and introduce the guards
    /// contributed by earlier invariants before reaching each member's `have`.
    /// At the back edge those earlier members are already established, so the
    /// written proof needs their `have`s, not the bundle's `both`/`intro` shell,
    /// nor the `intro` blocks that open a member's own guards. Keep each
    /// member body otherwise opaque: introductions inside it still belong to
    /// that member's proof. Only walk this selected certificate, once.
    fn invariant_member_tactics(&self) -> Option<Vec<ProofTactic>> {
        let mut pending = vec![self.steps()];
        let mut members = Vec::new();
        while let Some(steps) = pending.pop() {
            let steps = &steps[steps
                .iter()
                .take_while(|step| matches!(step, ProofStep::Intro))
                .count()..];
            let haves = steps
                .iter()
                .take_while(|step| matches!(step, ProofStep::Have { .. }))
                .count();
            if haves > 0 {
                // As in a flat bundle, the trailing operations close the
                // bundle from its published members; they are not source
                // operations at an execution frontier.
                for step in &steps[..haves] {
                    let ProofStep::Have { proposition, proof } = step else {
                        unreachable!()
                    };
                    if matches!(proof.steps(), [ProofStep::CloseByFact]) {
                        continue;
                    }
                    // A member the planner guarded by earlier members, `have
                    // g implies m by { intro() { ... } }`, is written as `have
                    // m`: its guards are established here, and later proofs
                    // at the back edge, such as the ranking measure's, cite
                    // the member itself, as the bundle closure publishes it.
                    let (mut proposition, mut proof) = (proposition, &**proof);
                    while let SyntaxProposition::Implies(_, consequent) = proposition
                        && let [ProofStep::IntroBlock { binder: None, body }] = proof.steps()
                    {
                        (proposition, proof) = (consequent, body);
                    }
                    members.push(ProofTactic::Have(ProofHave {
                        proposition: proposition.clone(),
                        proof: proof.to_source_proof(),
                    }));
                }
                continue;
            }
            match steps {
                [ProofStep::CloseByFact] => {}
                [ProofStep::IntroBlock { binder: None, body }] => pending.push(body.steps()),
                [
                    ProofStep::Both {
                        left_proof,
                        right_proof,
                        ..
                    },
                ] => {
                    pending.push(right_proof.steps());
                    pending.push(left_proof.steps());
                }
                _ => return None,
            }
        }
        Some(members)
    }

    /// Returns whether this certificate contains the source-only arithmetic
    /// request.  The walk is iterative because certificates can contain
    /// deeply nested branch, loop, and `have` proofs.
    pub(super) fn contains_arithmetic_using(&self) -> bool {
        self.steps.iter().any(proof_step_contains_arithmetic_using)
    }

    /// Steps already admitted one at a time by the checks [`Self::from_steps`]
    /// applies to the whole list ([`validate_certificate_step`] and
    /// [`proof_step_contains_arithmetic_using`]).
    pub(crate) fn from_admitted_steps(steps: Vec<ProofStep>) -> Self {
        Self::from_validated_steps(steps)
    }
}

/// Whether this step, or any step nested in it, is a source-only
/// `ArithmeticUsing`. A certificate contains one exactly when one of its steps
/// does.
pub(crate) fn proof_step_contains_arithmetic_using(step: &ProofStep) -> bool {
    {
        let mut pending = vec![step];
        while let Some(step) = pending.pop() {
            match step {
                ProofStep::ArithmeticUsing(_) => return true,
                ProofStep::Match {
                    arms, continuation, ..
                } => {
                    for arm in arms {
                        pending.extend(arm.proof.steps.iter());
                    }
                    if let Some(proof) = continuation {
                        pending.extend(proof.steps.iter());
                    }
                }
                ProofStep::CloseInvariantsBy(proof)
                | ProofStep::IntroBlock { body: proof, .. }
                | ProofStep::Have { proof, .. }
                | ProofStep::Open { proof, .. } => pending.extend(proof.steps.iter()),
                ProofStep::StepProved { step, proof } => {
                    pending.push(step);
                    match proof {
                        StepProofCertificate::By(body) => pending.extend(body.steps.iter()),
                        StepProofCertificate::Requires(entries) => {
                            for entry in entries {
                                pending.extend(entry.proof.steps.iter());
                            }
                        }
                    }
                }
                ProofStep::All(arms) => {
                    for arm in arms {
                        pending.extend(arm.proof.steps.iter());
                    }
                }
                ProofStep::Both {
                    left_proof,
                    right_proof,
                    ..
                }
                | ProofStep::Cases {
                    left_proof,
                    right_proof,
                    ..
                }
                | ProofStep::If {
                    then_proof: left_proof,
                    else_proof: right_proof,
                    ..
                }
                | ProofStep::Branch {
                    then_proof: left_proof,
                    else_proof: right_proof,
                    ..
                }
                | ProofStep::CallOutcomes {
                    returned_proof: left_proof,
                    threw_proof: right_proof,
                    ..
                } => {
                    pending.extend(left_proof.steps.iter());
                    pending.extend(right_proof.steps.iter());
                }
                ProofStep::Dispatch {
                    arms, continuation, ..
                } => {
                    for proof in arms {
                        pending.extend(proof.steps.iter());
                    }
                    if let Some(proof) = continuation {
                        pending.extend(proof.steps.iter());
                    }
                }
                ProofStep::Loop(clause) => {
                    if let Some(proof) = clause.initialize_proof.as_deref() {
                        pending.extend(proof.steps.iter());
                    }
                    if let Some(proof) = clause.preserve_proof.as_deref() {
                        pending.extend(proof.steps.iter());
                    }
                    if let Some(proof) = clause.otherwise_proof.as_deref() {
                        pending.extend(proof.steps.iter());
                    }
                }
                _ => {}
            }
        }
        false
    }
}

impl ProofCertificate {
    pub(super) fn from_validated_proof(proof: &SourceProof) -> Self {
        let SourceProof::Script(tactics) = proof else {
            unreachable!("validated simple proof must be an explicit script")
        };
        Self {
            pruned_execution_arm: false,
            checked_branch_entry_steps: None,
            steps: std::sync::Arc::new(
                tactics
                    .iter()
                    .map(ProofStep::from_validated_tactic)
                    .collect(),
            ),
        }
    }

    pub(super) fn to_source_proof(&self) -> SourceProof {
        SourceProof::Script(self.to_proof_tactics())
    }
}

impl ProofStep {
    pub(in crate::surface) fn ends_refuted_path(&self) -> bool {
        match self {
            Self::CloseUnreachable => true,
            Self::Match { arms, .. } => {
                !arms.is_empty()
                    && arms.iter().all(|arm| {
                        arm.proof
                            .steps()
                            .last()
                            .is_some_and(Self::ends_refuted_path)
                    })
            }
            Self::Open {
                proof,
                deferred_tail: None,
                ..
            } => proof.steps().last().is_some_and(Self::ends_refuted_path),
            _ => false,
        }
    }

    pub(super) fn from_validated_tactic(tactic: &ProofTactic) -> Self {
        match tactic {
            ProofTactic::CloseInvariantsBy(body) => {
                Self::CloseInvariantsBy(Box::new(ProofCertificate::from_validated_steps(
                    body.iter().map(Self::from_validated_tactic).collect(),
                )))
            }
            ProofTactic::All(all) => Self::All(
                all.arms
                    .iter()
                    .map(|arm| CertificateConjunct {
                        proposition: arm.proposition.clone(),
                        proof: ProofCertificate::from_validated_steps(
                            arm.tactics
                                .iter()
                                .map(Self::from_validated_tactic)
                                .collect(),
                        ),
                    })
                    .collect(),
            ),
            ProofTactic::Both(both) => Self::Both {
                conjuncts: [None, None],
                left_proof: Box::new(ProofCertificate::from_validated_steps(
                    both.left_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
                right_proof: Box::new(ProofCertificate::from_validated_steps(
                    both.right_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
            },
            ProofTactic::StepProved { step, proof } => Self::StepProved {
                step: Box::new(Self::from_validated_tactic(step)),
                proof: match proof {
                    StepProof::By(body) => {
                        StepProofCertificate::By(Box::new(ProofCertificate::from_validated_steps(
                            body.iter().map(Self::from_validated_tactic).collect(),
                        )))
                    }
                    StepProof::Requires(entries) => StepProofCertificate::Requires(
                        entries
                            .iter()
                            .map(|entry| StepRequirementCertificate {
                                label: entry.label.clone(),
                                proposition: entry.have.proposition.clone(),
                                proof: ProofCertificate::from_validated_proof(
                                    &entry.have.checking_proof(),
                                ),
                            })
                            .collect(),
                    ),
                },
            },
            ProofTactic::Match(proof_match) => Self::Match {
                scrutinee: proof_match.scrutinee.clone(),
                ensuring: proof_match.ensuring.clone(),
                continuation: None,
                arms: proof_match
                    .arms
                    .iter()
                    .map(|arm| CertificateInductionArm {
                        leaves_join: matches!(arm.tactics.first(), Some(ProofTactic::Finish)),
                        type_name: arm.type_name.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        proof: Box::new(ProofCertificate::from_validated_steps(
                            arm.tactics
                                .iter()
                                .map(Self::from_validated_tactic)
                                .collect(),
                        )),
                    })
                    .collect(),
            },
            ProofTactic::CloseInvariants => {
                unreachable!("bare invariant closure is smart")
            }
            ProofTactic::IntroBlock { binder, body } => Self::IntroBlock {
                binder: binder.clone(),
                body: Box::new(ProofCertificate::from_validated_steps(
                    body.iter().map(Self::from_validated_tactic).collect(),
                )),
            },
            ProofTactic::Have(proof_have) => Self::Have {
                proposition: proof_have.proposition.clone(),
                proof: Box::new(ProofCertificate::from_validated_proof(&proof_have.proof)),
            },
            ProofTactic::Open(proof_open) => Self::Open {
                resource: proof_open.resource.clone(),
                proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_open
                        .tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
                deferred_tail: proof_open.deferred_tail,
            },
            ProofTactic::If(proof_if) => Self::If {
                condition: proof_if.condition.clone(),
                ensuring: proof_if.ensuring.clone(),
                then_proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_if
                        .then_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
                else_proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_if
                        .else_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
            },
            ProofTactic::Cases(proof_cases) => {
                let (disjunction, left, right) = proof_cases.binary();
                Self::Cases {
                    disjunction,
                    ensuring: proof_cases.ensuring.clone(),
                    left_proof: Box::new(ProofCertificate::from_validated_steps(
                        left.iter().map(Self::from_validated_tactic).collect(),
                    )),
                    right_proof: Box::new(ProofCertificate::from_validated_steps(
                        right.iter().map(Self::from_validated_tactic).collect(),
                    )),
                }
            }
            ProofTactic::SwitchBranch(branch) => Self::Dispatch {
                ensuring: branch.ensuring.clone(),
                labels: DispatchLabels::Switch(branch.arms.iter().map(|arm| arm.label).collect()),
                arms: branch
                    .arms
                    .iter()
                    .map(|arm| {
                        ProofCertificate::from_validated_steps(
                            arm.tactics
                                .iter()
                                .map(Self::from_validated_tactic)
                                .collect(),
                        )
                    })
                    .collect(),
                finished: Vec::new(),
                continuation: None,
            },
            ProofTactic::Branch(proof_branch) => Self::Branch {
                ensuring: proof_branch.ensuring.clone(),
                then_proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_branch
                        .then_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
                else_proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_branch
                        .else_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
            },
            ProofTactic::CallOutcomes(proof_outcomes) => Self::CallOutcomes {
                ensuring: proof_outcomes.ensuring.clone(),
                payload_bindings: proof_outcomes.payload_bindings.clone(),
                returned_proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_outcomes
                        .returned_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
                threw_proof: Box::new(ProofCertificate::from_validated_steps(
                    proof_outcomes
                        .threw_tactics
                        .iter()
                        .map(Self::from_validated_tactic)
                        .collect(),
                )),
            },
            ProofTactic::Loop(clause) => Self::Loop(CertificateStructuralClause {
                region: clause.region,
                source_occurrence: clause.source_occurrence,
                label: clause.label.clone(),
                decreases: clause.decreases.clone(),
                diverges: clause.diverges,
                ensuring: clause.ensuring.clone(),
                resources: clause.resources.clone(),
                items: clause
                    .items
                    .iter()
                    .map(|item| CertificateStructuralItem {
                        claim: item.claim.clone(),
                        name: item.name.clone(),
                    })
                    .collect(),
                initialize_proof: clause
                    .initialize_proof
                    .as_ref()
                    .map(|proof| Box::new(ProofCertificate::from_validated_proof(proof))),
                preserve_proof: clause
                    .preserve_proof
                    .as_ref()
                    .map(|proof| Box::new(ProofCertificate::from_validated_proof(proof))),
                otherwise_proof: clause
                    .otherwise_proof()
                    .map(|proof| Box::new(ProofCertificate::from_validated_proof(proof))),
            }),
            _ => Self::from_leaf_tactic(tactic)
                .expect("certificate validation admitted a non-surface tactic"),
        }
    }

    /// The certificate step for a written tactic with no child proof and no
    /// search: the leaves every proof context shares. This is the one
    /// `ProofTactic` -> `ProofStep` mapping for leaves; a context chooses
    /// which of them it admits ([`crate::surface::proof::SourceContext`]),
    /// never how one converts. A structured or smart tactic is `None`.
    pub(crate) fn from_leaf_tactic(tactic: &ProofTactic) -> Option<Self> {
        Some(match tactic {
            ProofTactic::Finish => Self::Finish,
            ProofTactic::PointLet { name, point } => Self::PointLet {
                name: name.clone(),
                point: point.clone(),
            },
            ProofTactic::Step => Self::Step,
            ProofTactic::StepBind(name) => Self::StepBind(name.clone()),
            ProofTactic::StepContract(name) => Self::StepContract(name.clone()),
            ProofTactic::StepCall(transport) => Self::StepCall(transport.clone()),
            ProofTactic::UserTactic(application) => Self::UserTactic(application.clone()),
            ProofTactic::Reveal(target) => Self::Reveal(target.clone()),
            ProofTactic::UnfoldResource(resource) => Self::UnfoldResource(resource.clone()),
            ProofTactic::UnfoldWitnesses { resource, names } => Self::UnfoldWitnesses {
                resource: resource.clone(),
                names: names.clone(),
            },
            ProofTactic::FoldResource(resource) => Self::FoldResource(resource.clone()),
            ProofTactic::DestroyResource(resource) => Self::DestroyResource(resource.clone()),
            ProofTactic::CreateResource(resource) => Self::CreateResource(resource.clone()),
            ProofTactic::ReleaseView(resource) => Self::ReleaseView(resource.clone()),
            ProofTactic::Induct {
                parameter,
                hypothesis,
            } => Self::Induct {
                parameter: parameter.clone(),
                hypothesis: hypothesis.clone(),
            },
            ProofTactic::ApplyInduction {
                hypothesis,
                arguments,
            } => Self::ApplyInduction {
                hypothesis: hypothesis.clone(),
                arguments: arguments.clone(),
            },
            ProofTactic::ApplyTheorem(application) => Self::ApplyTheorem(application.clone()),
            ProofTactic::PlannedStep(step) => step.as_ref().clone(),
            ProofTactic::ObserveResource(resource) => Self::ObserveResource(resource.clone()),
            ProofTactic::ObserveSubject(resource) => Self::ObserveSubject(resource.clone()),
            ProofTactic::Iterated(tactic) => Self::Iterated(tactic.clone()),
            ProofTactic::Witness(witness) => Self::Witness(witness.clone()),
            ProofTactic::LetSatisfy(binding) => Self::LetSatisfy(binding.clone()),
            ProofTactic::Choose(choice) => Self::Choose(choice.clone()),
            ProofTactic::CheckTerminationLocal(function) => {
                Self::CheckTerminationLocal(function.clone())
            }
            ProofTactic::CheckTerminationComponent { function, strict } => {
                Self::CheckTerminationComponent {
                    function: function.clone(),
                    strict: *strict,
                }
            }
            ProofTactic::CheckTerminationCallbacks => Self::CheckTerminationCallbacks,
            ProofTactic::ApplyFact(fact) => Self::ApplyFact(fact.clone()),
            ProofTactic::ApplyFactUsing { fact, premises } => Self::ApplyFactUsing {
                fact: fact.clone(),
                premises: premises.clone(),
            },
            ProofTactic::CloseByFact => Self::CloseByFact,
            ProofTactic::CloseUnreachable => Self::CloseUnreachable,
            ProofTactic::ArithmeticUsing(premises) => Self::ArithmeticUsing(premises.clone()),

            ProofTactic::Intro => Self::Intro,
            ProofTactic::IntroAs(name) => Self::IntroAs(name.clone()),
            ProofTactic::IntroBinder(name) => Self::IntroBinder(name.clone()),
            ProofTactic::Enumerate => Self::Enumerate,
            ProofTactic::Preserve(proposition) => Self::Preserve(proposition.clone()),
            ProofTactic::Rewrite(proposition) => Self::Rewrite(proposition.clone()),
            ProofTactic::Instantiate {
                quantified,
                arguments,
            } => Self::Instantiate {
                quantified: quantified.clone(),
                arguments: arguments.clone(),
            },
            _ => return None,
        })
    }

    /// Flatten a consecutive conjunction split using the surface goals
    /// carried by its leaves. Unspelled children can replay internally but
    /// cannot be printed as a source certificate.
    fn named_conjunction_tactic(&self) -> Option<ProofAll> {
        let mut pending = vec![(None, std::slice::from_ref(self))];
        let mut leaves = Vec::new();
        while let Some((label, steps)) = pending.pop() {
            match steps {
                [
                    Self::Both {
                        conjuncts,
                        left_proof,
                        right_proof,
                    },
                ] => {
                    pending.push((conjuncts[1].as_deref(), right_proof.steps()));
                    pending.push((conjuncts[0].as_deref(), left_proof.steps()));
                }
                _ => leaves.push((label?, steps)),
            }
        }
        Some(ProofAll {
            arms: leaves
                .into_iter()
                .map(|(label, steps)| ProofAllArm {
                    proposition: label.clone(),
                    tactics: ProofCertificate::steps_to_proof_tactics(steps),
                })
                .collect(),
        })
    }

    pub(super) fn to_proof_tactic(&self) -> ProofTactic {
        match self {
            Self::CloseInvariantsBy(body) => {
                ProofTactic::CloseInvariantsBy(body.to_proof_tactics())
            }
            Self::All(arms) => ProofTactic::All(ProofAll {
                arms: arms
                    .iter()
                    .map(|arm| ProofAllArm {
                        proposition: arm.proposition.clone(),
                        tactics: arm.proof.to_proof_tactics(),
                    })
                    .collect(),
            }),
            Self::Both {
                left_proof,
                right_proof,
                ..
            } => {
                if let Some(all) = self.named_conjunction_tactic() {
                    ProofTactic::All(all)
                } else {
                    ProofTactic::Both(ProofBoth {
                        left_tactics: left_proof.to_proof_tactics(),
                        right_tactics: right_proof.to_proof_tactics(),
                    })
                }
            }
            Self::Finish => ProofTactic::Finish,
            Self::PointLet { name, point } => ProofTactic::PointLet {
                name: name.clone(),
                point: point.clone(),
            },
            Self::StepProved { step, proof } => ProofTactic::StepProved {
                step: Box::new(step.to_proof_tactic()),
                proof: match proof {
                    StepProofCertificate::By(body) => StepProof::By(body.to_proof_tactics()),
                    StepProofCertificate::Requires(entries) => StepProof::Requires(
                        entries
                            .iter()
                            .map(|entry| StepRequirement {
                                label: entry.label.clone(),
                                have: ProofHave {
                                    proposition: entry.proposition.clone(),
                                    proof: entry.proof.to_source_proof(),
                                },
                            })
                            .collect(),
                    ),
                },
            },
            Self::Step => ProofTactic::Step,
            Self::StepBind(name) => ProofTactic::StepBind(name.clone()),
            Self::StepContract(name) => ProofTactic::StepContract(name.clone()),
            Self::StepCall(transport) => ProofTactic::StepCall(transport.clone()),
            Self::UserTactic(application) => ProofTactic::UserTactic(application.clone()),
            Self::Reveal(target) => ProofTactic::Reveal(target.clone()),
            Self::UnfoldResource(resource) => ProofTactic::UnfoldResource(resource.clone()),
            Self::UnfoldWitnesses { resource, names } => ProofTactic::UnfoldWitnesses {
                resource: resource.clone(),
                names: names.clone(),
            },
            Self::FoldResource(resource) => ProofTactic::FoldResource(resource.clone()),
            Self::DestroyResource(resource) => ProofTactic::DestroyResource(resource.clone()),
            Self::CreateResource(resource) => ProofTactic::CreateResource(resource.clone()),
            Self::ReleaseView(resource) => ProofTactic::ReleaseView(resource.clone()),
            Self::Induct {
                parameter,
                hypothesis,
            } => ProofTactic::Induct {
                parameter: parameter.clone(),
                hypothesis: hypothesis.clone(),
            },
            Self::Match {
                scrutinee,
                ensuring,
                arms,
                ..
            } => ProofTactic::Match(std::sync::Arc::new(ProofMatch {
                scrutinee: scrutinee.clone(),
                ensuring: ensuring.clone(),
                arms: arms
                    .iter()
                    .map(|arm| ProofInductionArm {
                        type_name: arm.type_name.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        tactics: arm.proof.to_proof_tactics(),
                    })
                    .collect(),
            })),
            Self::ApplyInduction {
                hypothesis,
                arguments,
            } => ProofTactic::ApplyInduction {
                hypothesis: hypothesis.clone(),
                arguments: arguments.clone(),
            },
            Self::ApplyTheorem(application) => ProofTactic::ApplyTheorem(application.clone()),
            Self::ApplyPlannedTheorem { .. } => {
                ProofTactic::PlannedStep(std::sync::Arc::new(self.clone()))
            }
            Self::ObserveResource(resource) => ProofTactic::ObserveResource(resource.clone()),
            Self::ObserveSubject(resource) => ProofTactic::ObserveSubject(resource.clone()),
            Self::Iterated(tactic) => ProofTactic::Iterated(tactic.clone()),
            Self::Witness(witness) => ProofTactic::Witness(witness.clone()),
            Self::LetSatisfy(binding) => ProofTactic::LetSatisfy(binding.clone()),
            Self::Choose(choice) => ProofTactic::Choose(choice.clone()),
            Self::CheckTerminationLocal(function) => {
                ProofTactic::CheckTerminationLocal(function.clone())
            }
            Self::CheckTerminationComponent { function, strict } => {
                ProofTactic::CheckTerminationComponent {
                    function: function.clone(),
                    strict: *strict,
                }
            }
            Self::CheckTerminationCallbacks => ProofTactic::CheckTerminationCallbacks,
            Self::ApplyFact(fact) => ProofTactic::ApplyFact(fact.clone()),
            Self::ApplyFactUsing { fact, premises } => ProofTactic::ApplyFactUsing {
                fact: fact.clone(),
                premises: premises.clone(),
            },
            Self::CloseByFact => ProofTactic::CloseByFact,
            Self::CloseUnreachable => ProofTactic::CloseUnreachable,
            Self::ArithmeticUsing(premises) => ProofTactic::ArithmeticUsing(premises.clone()),

            Self::IntroBlock { binder, body } => ProofTactic::IntroBlock {
                binder: binder.clone(),
                body: body.to_proof_tactics(),
            },
            Self::Intro => ProofTactic::Intro,
            Self::IntroAs(name) => ProofTactic::IntroAs(name.clone()),
            Self::IntroBinder(name) => ProofTactic::IntroBinder(name.clone()),
            Self::Enumerate => ProofTactic::Enumerate,
            Self::Preserve(proposition) => ProofTactic::Preserve(proposition.clone()),
            Self::Rewrite(proposition) => ProofTactic::Rewrite(proposition.clone()),
            Self::Instantiate {
                quantified,
                arguments,
            } => ProofTactic::Instantiate {
                quantified: quantified.clone(),
                arguments: arguments.clone(),
            },
            Self::Have { proposition, proof } => ProofTactic::Have(ProofHave {
                proposition: proposition.clone(),
                proof: proof.to_source_proof(),
            }),
            Self::Open {
                resource,
                proof,
                deferred_tail,
            } => ProofTactic::Open(ProofOpen {
                resource: resource.clone(),
                tactics: proof.to_proof_tactics(),
                deferred_tail: *deferred_tail,
            }),
            Self::If {
                ensuring,
                then_proof,
                else_proof,
                ..
            } if let (Some(then_entry), Some(else_entry)) = (
                then_proof.checked_branch_entry_steps,
                else_proof.checked_branch_entry_steps,
            ) =>
            {
                ProofTactic::Branch(ProofBranch {
                    ensuring: ensuring.clone(),
                    then_tactics: ProofCertificate::steps_to_proof_tactics(
                        &then_proof.steps()[usize::from(then_entry)..],
                    ),
                    else_tactics: ProofCertificate::steps_to_proof_tactics(
                        &else_proof.steps()[usize::from(else_entry)..],
                    ),
                })
            }
            Self::If {
                condition,
                ensuring,
                then_proof,
                else_proof,
            } => ProofTactic::If(ProofIf {
                condition: condition.clone(),
                ensuring: ensuring.clone(),
                then_tactics: then_proof.to_proof_tactics(),
                else_tactics: else_proof.to_proof_tactics(),
            }),
            Self::Cases {
                disjunction,
                ensuring,
                left_proof,
                right_proof,
            } => ProofTactic::Cases(ProofCases::from_binary_with_ensuring(
                disjunction,
                ensuring.clone(),
                left_proof.to_proof_tactics(),
                right_proof.to_proof_tactics(),
            )),
            Self::Dispatch {
                ensuring,
                labels,
                arms,
                ..
            } => match labels {
                DispatchLabels::Cases(conditions) => ProofTactic::Cases(
                    ProofCases::new(
                        conditions
                            .iter()
                            .zip(arms)
                            .map(|(condition, proof)| {
                                ProofCaseArm::new(condition.clone(), proof.to_proof_tactics())
                            })
                            .collect(),
                    )
                    .with_ensuring(ensuring.clone()),
                ),
                DispatchLabels::Switch(labels) => {
                    ProofTactic::SwitchBranch(std::sync::Arc::new(ProofSwitchBranch {
                        ensuring: ensuring.clone(),
                        arms: labels
                            .iter()
                            .zip(arms)
                            .map(|(label, proof)| ProofSwitchArm {
                                label: *label,
                                tactics: proof.to_proof_tactics(),
                            })
                            .collect(),
                    }))
                }
            },
            Self::Branch {
                ensuring,
                then_proof,
                else_proof,
            } => ProofTactic::Branch(ProofBranch {
                ensuring: ensuring.clone(),
                then_tactics: then_proof.to_proof_tactics(),
                else_tactics: else_proof.to_proof_tactics(),
            }),
            Self::CallOutcomes {
                ensuring,
                payload_bindings,
                returned_proof,
                threw_proof,
            } => ProofTactic::CallOutcomes(ProofCallOutcomes {
                ensuring: ensuring.clone(),
                payload_bindings: payload_bindings.clone(),
                returned_tactics: returned_proof.to_proof_tactics(),
                threw_tactics: threw_proof.to_proof_tactics(),
            }),
            Self::Loop(clause) => ProofTactic::Loop(StructuralClause::from(StructuralClauseData {
                region: clause.region,
                source_occurrence: clause.source_occurrence,
                label: clause.label.clone(),
                decreases: clause.decreases.clone(),
                diverges: clause.diverges,
                ensuring: clause.ensuring.clone(),
                resources: clause.resources.clone(),
                items: clause
                    .items
                    .iter()
                    .map(|item| StructuralItem {
                        claim: item.claim.clone(),
                        name: item.name.clone(),
                    })
                    .collect(),
                initialize_proof: clause
                    .initialize_proof
                    .as_ref()
                    .map(|proof| proof.to_source_proof()),
                preserve_proof: clause
                    .preserve_proof
                    .as_ref()
                    .map(|proof| proof.to_source_proof()),
                otherwise_proof: clause
                    .otherwise_proof
                    .as_ref()
                    .map(|proof| proof.to_source_proof()),
                scope: BinderMap::new(),
            })),
        }
    }
}

impl std::fmt::Display for CertificateError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.message())
    }
}

impl CertificateError {
    pub fn tactic_class(&self) -> TacticClass {
        self.tactic_class
    }

    pub fn path(&self) -> &[CertificatePathSegment] {
        &self.path
    }

    /// Names the refused tactic and where it sits, in the spelling the author
    /// wrote. A certificate holds simple steps only, so the refusal a user
    /// meets is almost always a smart tactic written where an explicit script
    /// is required; saying which one and where is the whole diagnostic.
    pub fn message(&self) -> String {
        let tactic = match self.tactic_class {
            TacticClass::Smart(SmartSite::Implicit) => "the implicit closer".to_string(),
            TacticClass::Smart(site) => format!("smart tactic `{}`", smart_site_spelling(site)),
            TacticClass::Control(_) => "a control tactic".to_string(),
            TacticClass::Simple(_) => "a step with no certificate form".to_string(),
            TacticClass::Sorry => "a `sorry` admission".to_string(),
        };
        let mut place = String::new();
        for segment in &self.path {
            let segment = match segment {
                CertificatePathSegment::MatchArm(index) => format!("match arm {index}"),
                CertificatePathSegment::InvariantBody => "invariant body".to_string(),
                CertificatePathSegment::Conjunct(index) => format!("conjunct {}", index + 1),
                CertificatePathSegment::LeftConjunct => "left conjunct".to_string(),
                CertificatePathSegment::RightConjunct => "right conjunct".to_string(),
                CertificatePathSegment::Tactic(index) => format!("tactic {index}"),
                CertificatePathSegment::HaveBody => "`have` body".to_string(),
                CertificatePathSegment::OpenBody => "with scope".to_string(),
                CertificatePathSegment::ThenBranch => "then branch".to_string(),
                CertificatePathSegment::ElseBranch => "else branch".to_string(),
                CertificatePathSegment::ReturnedBranch => "returned branch".to_string(),
                CertificatePathSegment::ThrewBranch => "threw branch".to_string(),
                CertificatePathSegment::LeftCase => "left case".to_string(),
                CertificatePathSegment::RightCase => "right case".to_string(),
                CertificatePathSegment::LoopInitialize => "loop `initialize`".to_string(),
                CertificatePathSegment::LoopPreserve => "loop `maintain`".to_string(),
                CertificatePathSegment::LoopOtherwise => "loop `otherwise`".to_string(),
                CertificatePathSegment::IntroBody => "intro body".to_string(),
                CertificatePathSegment::StepBody => "step `by` body".to_string(),
                CertificatePathSegment::StepRequirement(index) => {
                    format!("step `requires` entry {index}")
                }
            };
            if !place.is_empty() {
                place.push_str(" > ");
            }
            place.push_str(&segment);
        }
        if place.is_empty() {
            tactic
        } else {
            format!("{tactic} at {place}")
        }
    }
}

/// The source spelling of a smart site, for diagnostics.
pub(super) fn smart_site_spelling(site: SmartSite) -> &'static str {
    match site {
        SmartSite::Engine(SmartTacticKind::Arithmetic) => "arithmetic",
        SmartSite::Engine(SmartTacticKind::Solve) => "solve",
        SmartSite::Engine(SmartTacticKind::Execute) => "implicit tail",
        SmartSite::CloseInvariants => "close_invariants",
        SmartSite::Implicit => "implicit tail",
    }
}

/// Classifies one certificate step by the tactic it prints as.
///
/// The match is exhaustive on purpose: a new [`ProofStep`] must be classified
/// deliberately, and a step classified `Smart` is refused by
/// [`ProofCertificate::from_steps`] exactly as its spelling is refused by
/// [`ProofCertificate::from_proof_tactics`]. Classification reads no payload,
/// so validating a certificate costs one pass over its own steps.
pub(super) fn certificate_step_class(step: &ProofStep) -> TacticClass {
    match step {
        ProofStep::Finish => TacticClass::Control(ControlTactic::Finish),
        ProofStep::PointLet { .. } => TacticClass::Simple(SimpleTactic::PointLet),
        ProofStep::Step
        | ProofStep::StepBind(_)
        | ProofStep::StepContract(_)
        | ProofStep::StepCall(_) => TacticClass::Simple(SimpleTactic::StatementTransition),
        ProofStep::UserTactic(_) => TacticClass::Simple(SimpleTactic::UserTactic),
        ProofStep::Reveal(_) => TacticClass::Simple(SimpleTactic::Reveal),
        ProofStep::UnfoldResource(_) | ProofStep::UnfoldWitnesses { .. } => {
            TacticClass::Simple(SimpleTactic::UnfoldResource)
        }
        ProofStep::ObserveResource(_) | ProofStep::ObserveSubject(_) => {
            TacticClass::Simple(SimpleTactic::ObserveResource)
        }
        ProofStep::Iterated(_) => TacticClass::Simple(SimpleTactic::IteratedOwnership),
        ProofStep::CreateResource(_) => TacticClass::Simple(SimpleTactic::CreateResource),
        ProofStep::DestroyResource(_) => TacticClass::Simple(SimpleTactic::DestroyResource),
        ProofStep::FoldResource(_) => TacticClass::Simple(SimpleTactic::FoldResource),
        ProofStep::ReleaseView(_) => TacticClass::Simple(SimpleTactic::ReleaseView),
        ProofStep::Induct { .. } => TacticClass::Simple(SimpleTactic::Induct),
        ProofStep::ApplyInduction { .. } => TacticClass::Simple(SimpleTactic::ApplyInduction),
        ProofStep::ApplyFact(_)
        | ProofStep::ApplyFactUsing { .. }
        | ProofStep::ApplyTheorem(_)
        | ProofStep::ApplyPlannedTheorem { .. } => TacticClass::Simple(SimpleTactic::ApplyTheorem),
        ProofStep::Witness(_) => TacticClass::Simple(SimpleTactic::Witness),
        ProofStep::LetSatisfy(_) => TacticClass::Simple(SimpleTactic::LetSatisfy),
        ProofStep::Choose(_) => TacticClass::Simple(SimpleTactic::Choose),
        ProofStep::CheckTerminationLocal(_)
        | ProofStep::CheckTerminationComponent { .. }
        | ProofStep::CheckTerminationCallbacks => TacticClass::Simple(SimpleTactic::Termination),
        ProofStep::CloseByFact | ProofStep::CloseUnreachable => {
            TacticClass::Simple(SimpleTactic::CloseByFact)
        }
        ProofStep::ArithmeticUsing(_) => TacticClass::smart(SmartTacticKind::Arithmetic),

        ProofStep::Preserve(_) => TacticClass::Simple(SimpleTactic::FactTransport),
        ProofStep::Intro | ProofStep::IntroAs(_) | ProofStep::IntroBinder(_) => {
            TacticClass::Simple(SimpleTactic::Intro)
        }
        ProofStep::IntroBlock { .. } => TacticClass::Control(ControlTactic::Intro),
        ProofStep::Enumerate => TacticClass::Simple(SimpleTactic::Enumerate),
        ProofStep::Rewrite(_) => TacticClass::Simple(SimpleTactic::Rewrite),
        ProofStep::Instantiate { .. } => TacticClass::Simple(SimpleTactic::Instantiate),
        ProofStep::CloseInvariantsBy(_) => TacticClass::Control(ControlTactic::CloseInvariants),
        ProofStep::StepProved { .. } => TacticClass::Control(ControlTactic::StepProofs),
        ProofStep::Both { .. } | ProofStep::All(_) => TacticClass::Control(ControlTactic::Both),
        ProofStep::Have { .. } => TacticClass::Control(ControlTactic::Have),
        ProofStep::Open { .. } => TacticClass::Control(ControlTactic::Open),
        ProofStep::If { .. } => TacticClass::Control(ControlTactic::If),
        ProofStep::Cases { .. }
        | ProofStep::Dispatch {
            labels: DispatchLabels::Cases(_),
            ..
        } => TacticClass::Control(ControlTactic::Cases),
        ProofStep::Match { .. } => TacticClass::Control(ControlTactic::Match),
        ProofStep::Branch { .. }
        | ProofStep::Dispatch {
            labels: DispatchLabels::Switch(_),
            ..
        } => TacticClass::Control(ControlTactic::Branch),
        ProofStep::CallOutcomes { .. } => TacticClass::Control(ControlTactic::CallOutcomes),
        ProofStep::Loop(_) => TacticClass::Control(ControlTactic::Loop),
    }
}

/// The step-side twin of [`validate_certificate_tactics`].
///
/// Nested certificates were admitted by their own constructor, so this walks
/// only the steps it was handed: work stays linear in the certificate delta
/// being serialized rather than quadratic in nesting depth. A structural
/// `loop` step is the one shape whose children are not certificates, so its
/// two phase proofs are checked here.
pub(super) fn validate_certificate_steps(
    steps: &[ProofStep],
    path: &mut Vec<CertificatePathSegment>,
) -> Result<(), CertificateError> {
    for (index, step) in steps.iter().enumerate() {
        validate_certificate_step(step, index, path)?;
    }
    Ok(())
}

/// [`validate_certificate_steps`] for the step at `index` of its list: a list
/// is admitted exactly when each of its steps is.
pub(crate) fn validate_certificate_step(
    step: &ProofStep,
    index: usize,
    path: &mut Vec<CertificatePathSegment>,
) -> Result<(), CertificateError> {
    {
        path.push(CertificatePathSegment::Tactic(index));
        // Smart requests can be temporary source-constructor inputs, but
        // retained proofs contain only their ordinary expanded steps.
        let result = match certificate_step_class(step) {
            tactic_class @ (TacticClass::Smart(_) | TacticClass::Sorry) => Err(CertificateError {
                tactic_class,
                path: path.clone(),
            }),
            TacticClass::Control(ControlTactic::Loop) => {
                let ProofStep::Loop(clause) = step else {
                    unreachable!("step class and variant must agree")
                };
                let mut result = Ok(());
                for (segment, phase) in [
                    (
                        CertificatePathSegment::LoopInitialize,
                        &clause.initialize_proof,
                    ),
                    (CertificatePathSegment::LoopPreserve, &clause.preserve_proof),
                ] {
                    if phase.is_none() {
                        path.push(segment);
                        result = Err(CertificateError {
                            tactic_class: TacticClass::Smart(SmartSite::Implicit),
                            path: path.clone(),
                        });
                        path.pop();
                        break;
                    }
                }
                result
            }
            TacticClass::Simple(_) | TacticClass::Control(_) => Ok(()),
        };
        path.pop();
        result?;
    }
    Ok(())
}

pub(super) fn validate_certificate_tactics(
    tactics: &[ProofTactic],
    path: &mut Vec<CertificatePathSegment>,
) -> Result<(), CertificateError> {
    for (index, tactic) in tactics.iter().enumerate() {
        path.push(CertificatePathSegment::Tactic(index));
        // Preserve the parser/source compatibility of arithmetic using in
        // preplanned pure certificates; interactive proof-object execution
        // records the structural checked certificate instead.
        let result = if matches!(tactic, ProofTactic::ArithmeticUsing(_)) {
            Ok(())
        } else {
            match tactic.class() {
                TacticClass::Control(ControlTactic::CloseInvariants) => {
                    let ProofTactic::CloseInvariantsBy(body) = tactic else {
                        unreachable!()
                    };
                    path.push(CertificatePathSegment::InvariantBody);
                    let result = validate_certificate_tactics(body, path);
                    path.pop();
                    result
                }
                TacticClass::Simple(_) => Ok(()),
                TacticClass::Control(ControlTactic::Intro) => {
                    let ProofTactic::IntroBlock { body, .. } = tactic else {
                        unreachable!()
                    };
                    path.push(CertificatePathSegment::IntroBody);
                    let result = validate_certificate_tactics(body, path);
                    path.pop();
                    result
                }
                TacticClass::Control(ControlTactic::StepProofs) => {
                    let ProofTactic::StepProved { proof, .. } = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    match proof {
                        StepProof::By(body) => {
                            path.push(CertificatePathSegment::StepBody);
                            let result = validate_certificate_tactics(body, path);
                            path.pop();
                            result
                        }
                        StepProof::Requires(entries) => {
                            let mut result = Ok(());
                            for (index, entry) in entries.iter().enumerate() {
                                path.push(CertificatePathSegment::StepRequirement(index));
                                result = validate_certificate_proof(&entry.have.proof, path);
                                path.pop();
                                if result.is_err() {
                                    break;
                                }
                            }
                            result
                        }
                    }
                }
                TacticClass::Control(ControlTactic::Both) => match tactic {
                    ProofTactic::All(all) => {
                        for (index, arm) in all.arms.iter().enumerate() {
                            path.push(CertificatePathSegment::Conjunct(index));
                            validate_certificate_tactics(&arm.tactics, path)?;
                            path.pop();
                        }
                        Ok(())
                    }
                    ProofTactic::Both(both) => {
                        path.push(CertificatePathSegment::LeftConjunct);
                        validate_certificate_tactics(&both.left_tactics, path)?;
                        path.pop();
                        path.push(CertificatePathSegment::RightConjunct);
                        let result = validate_certificate_tactics(&both.right_tactics, path);
                        path.pop();
                        result
                    }
                    _ => unreachable!("tactic class and variant must agree"),
                },
                TacticClass::Control(ControlTactic::Finish) => Ok(()),
                tactic_class @ (TacticClass::Smart(_) | TacticClass::Sorry) => {
                    Err(CertificateError {
                        tactic_class,
                        path: path.clone(),
                    })
                }
                TacticClass::Control(ControlTactic::Have) => {
                    let ProofTactic::Have(proof_have) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    path.push(CertificatePathSegment::HaveBody);
                    let result = validate_certificate_proof(&proof_have.proof, path);
                    path.pop();
                    result
                }
                TacticClass::Control(ControlTactic::Open) => {
                    let ProofTactic::Open(proof_open) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    path.push(CertificatePathSegment::OpenBody);
                    let result = validate_certificate_tactics(&proof_open.tactics, path);
                    path.pop();
                    result
                }
                TacticClass::Control(ControlTactic::If) => {
                    let ProofTactic::If(proof_if) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    path.push(CertificatePathSegment::ThenBranch);
                    let then_result = validate_certificate_tactics(&proof_if.then_tactics, path);
                    path.pop();
                    if then_result.is_err() {
                        then_result
                    } else {
                        path.push(CertificatePathSegment::ElseBranch);
                        let else_result =
                            validate_certificate_tactics(&proof_if.else_tactics, path);
                        path.pop();
                        else_result
                    }
                }
                TacticClass::Control(ControlTactic::Cases) => {
                    let ProofTactic::Cases(proof_cases) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    let (_, left, right) = proof_cases.binary();
                    path.push(CertificatePathSegment::LeftCase);
                    let left_result = validate_certificate_tactics(&left, path);
                    path.pop();
                    if left_result.is_err() {
                        left_result
                    } else {
                        path.push(CertificatePathSegment::RightCase);
                        let right_result = validate_certificate_tactics(&right, path);
                        path.pop();
                        right_result
                    }
                }
                TacticClass::Control(ControlTactic::Match) => {
                    let ProofTactic::Match(proof_match) = tactic else {
                        unreachable!()
                    };
                    let mut result = Ok(());
                    for (index, arm) in proof_match.arms.iter().enumerate() {
                        path.push(CertificatePathSegment::MatchArm(index));
                        result = validate_certificate_tactics(&arm.tactics, path);
                        path.pop();
                        if result.is_err() {
                            break;
                        }
                    }
                    result
                }
                TacticClass::Control(ControlTactic::Branch) => {
                    if let ProofTactic::SwitchBranch(branch) = tactic {
                        for (index, arm) in branch.arms.iter().enumerate() {
                            path.push(CertificatePathSegment::MatchArm(index));
                            let result = validate_certificate_tactics(&arm.tactics, path);
                            path.pop();
                            result?;
                        }
                        path.pop();
                        continue;
                    }
                    let ProofTactic::Branch(proof_branch) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    path.push(CertificatePathSegment::ThenBranch);
                    let then_result =
                        validate_certificate_tactics(&proof_branch.then_tactics, path);
                    path.pop();
                    if then_result.is_err() {
                        then_result
                    } else {
                        path.push(CertificatePathSegment::ElseBranch);
                        let else_result =
                            validate_certificate_tactics(&proof_branch.else_tactics, path);
                        path.pop();
                        else_result
                    }
                }
                TacticClass::Control(ControlTactic::CallOutcomes) => {
                    let ProofTactic::CallOutcomes(outcomes) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    path.push(CertificatePathSegment::ReturnedBranch);
                    let returned = validate_certificate_tactics(&outcomes.returned_tactics, path);
                    path.pop();
                    if returned.is_err() {
                        returned
                    } else {
                        path.push(CertificatePathSegment::ThrewBranch);
                        let threw = validate_certificate_tactics(&outcomes.threw_tactics, path);
                        path.pop();
                        threw
                    }
                }
                TacticClass::Control(ControlTactic::Loop) => {
                    let ProofTactic::Loop(loop_clause) = tactic else {
                        unreachable!("tactic class and variant must agree")
                    };
                    let mut result;
                    path.push(CertificatePathSegment::LoopInitialize);
                    result = match loop_clause.initialize_proof() {
                        Some(proof) => validate_certificate_proof(proof, path),
                        None => Err(CertificateError {
                            tactic_class: TacticClass::Smart(SmartSite::Implicit),
                            path: path.clone(),
                        }),
                    };
                    path.pop();
                    if result.is_ok() {
                        path.push(CertificatePathSegment::LoopPreserve);
                        result = match loop_clause.preserve_proof() {
                            Some(proof) => validate_certificate_proof(proof, path),
                            None => Err(CertificateError {
                                tactic_class: TacticClass::Smart(SmartSite::Implicit),
                                path: path.clone(),
                            }),
                        };
                        path.pop();
                    }
                    if result.is_ok()
                        && let Some(proof) = loop_clause.otherwise_proof()
                    {
                        path.push(CertificatePathSegment::LoopOtherwise);
                        result = validate_certificate_proof(proof, path);
                        path.pop();
                    }
                    result
                }
            }
        };
        path.pop();
        result?;
    }
    Ok(())
}

pub(super) fn validate_certificate_proof(
    proof: &SourceProof,
    path: &mut Vec<CertificatePathSegment>,
) -> Result<(), CertificateError> {
    match proof {
        SourceProof::Default => Err(CertificateError {
            tactic_class: TacticClass::Smart(SmartSite::Implicit),
            path: path.clone(),
        }),
        SourceProof::Tactic(smart_tactic) => Err(CertificateError {
            tactic_class: TacticClass::Smart(smart_tactic.site()),
            path: path.clone(),
        }),
        SourceProof::Script(tactics) => validate_certificate_tactics(tactics, path),
    }
}
