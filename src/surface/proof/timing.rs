use super::*;

pub(super) struct TacticTiming {
    pub(super) claim_label: String,
    pub(super) tactic_index: usize,
    pub(super) source_index: usize,
    pub(super) source_tactic_path: Option<Vec<usize>>,
    pub(super) tactic_name: String,
    pub(super) tactic_class: &'static str,
    pub(super) statement_index: usize,
    pub(super) start: std::time::Instant,
    pub(super) context: TimingTacticContext,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::surface) enum SourceSiteKind {
    SimpleOperation,
    ExpandableAutomation,
    ControlContainer,
}

impl SourceSiteKind {
    fn profiling_label(self) -> &'static str {
        match self {
            Self::SimpleOperation => "simple",
            Self::ExpandableAutomation => "smart",
            Self::ControlContainer => "control",
        }
    }
}

/// Classifies a selectable source location for profiling and expansion.
///
/// This differs from [`ProofTactic::class`]: a control container can own the
/// source location for nested or omitted automation without changing its
/// intrinsic tactic class.
pub(in crate::surface) fn source_site_kind(tactic: &ProofTactic) -> SourceSiteKind {
    if let ProofTactic::Both(_)
    | ProofTactic::All(_)
    | ProofTactic::IntroBlock { .. }
    | ProofTactic::CloseInvariantsBy(_)
    | ProofTactic::StepProved { .. } = tactic
    {
        // Like `have`, the selectable container owns its nested proof work.
        return if ProofCertificate::from_proof_tactics(std::slice::from_ref(tactic)).is_ok() {
            SourceSiteKind::ControlContainer
        } else {
            SourceSiteKind::ExpandableAutomation
        };
    }
    if let ProofTactic::Have(have) = tactic {
        if super::surface_construction::have_proof_is_smart_solve(&have.proof) {
            return SourceSiteKind::ExpandableAutomation;
        }
        if let SourceProof::Script(tactics) = &have.proof
            && !tactics.is_empty()
            && tactics
                .iter()
                .all(|tactic| matches!(tactic.class(), TacticClass::Simple(_)))
        {
            return SourceSiteKind::SimpleOperation;
        }
    }
    if let ProofTactic::Loop(loop_clause) = tactic
        && (loop_clause.initialize_proof().is_none() || loop_clause.preserve_proof().is_none())
    {
        // The loop keyword is the shared source anchor for every omitted
        // phase proof in this block. Expanding it materializes all of those
        // defaults together.
        return SourceSiteKind::ExpandableAutomation;
    }
    match tactic.class() {
        TacticClass::Simple(_) => SourceSiteKind::SimpleOperation,
        TacticClass::Smart(_) => SourceSiteKind::ExpandableAutomation,
        TacticClass::Control(_) => SourceSiteKind::ControlContainer,
        // `sorry` parses only under `--allow-sorry`, which audit/expand never
        // set; map it structurally so timing attribution cannot mistake it
        // for expandable automation.
        TacticClass::Sorry => SourceSiteKind::ControlContainer,
    }
}

/// A bare `close()` checks the available facts before spending search
/// budget. A `have` with only that closer gets the same fast path.
fn budget_class(tactic: &ProofTactic) -> &'static str {
    if matches!(tactic, ProofTactic::Close)
        || matches!(
            tactic,
            ProofTactic::Have(have)
                if matches!(&have.proof, SourceProof::Script(tactics) if matches!(tactics.as_slice(), [ProofTactic::Close]))
        )
    {
        return SourceSiteKind::SimpleOperation.profiling_label();
    }
    if let ProofTactic::Have(_) = tactic
        && source_site_kind(tactic) == SourceSiteKind::ControlContainer
        && ProofCertificate::from_proof_tactics(std::slice::from_ref(tactic)).is_err()
    {
        return SourceSiteKind::ExpandableAutomation.profiling_label();
    }
    source_site_kind(tactic).profiling_label()
}

/// Attributes the steps `tactic` checks to it in a proof trace: by name
/// when it is a smart tactic or an elided form, whose search chose them.
pub(super) fn trace_origin(tactic: &ProofTactic) -> crate::surface::proof_trace::TraceOrigin {
    use crate::surface::proof_trace::TraceOrigin;
    match tactic {
        ProofTactic::Close => TraceOrigin::enter(None),
        ProofTactic::SmartExecute | ProofTactic::ImplicitSolve => {
            TraceOrigin::enter_implicit("implicit tail")
        }
        _ => TraceOrigin::enter(
            matches!(tactic.class(), TacticClass::Smart(_)).then(|| tactic_name(tactic)),
        ),
    }
}

pub(super) fn has_independent_source_timing(tactic: &ProofTactic) -> bool {
    let _ = tactic;
    true
}

impl TacticTiming {
    pub(super) fn new(
        claim_label: &str,
        tactic_index: usize,
        source_index: usize,
        tactic: &ProofTactic,
        statement_index: usize,
    ) -> Option<Self> {
        if !has_independent_source_timing(tactic) {
            return None;
        }
        Self::named_for_tactic(
            claim_label,
            tactic_name(tactic),
            tactic,
            tactic_index,
            source_index,
            statement_index,
        )
    }

    /// Times work that is not itself a surface tactic check — a planner
    /// searching for a certificate, or a kernel re-derivation that a checked
    /// tactic defers to its caller — under an explicit `name`, taking the
    /// class from the tactic the work belongs to rather than inventing one.
    pub(super) fn named_for_tactic(
        claim_label: &str,
        name: &str,
        tactic: &ProofTactic,
        tactic_index: usize,
        source_index: usize,
        statement_index: usize,
    ) -> Option<Self> {
        Self::named_at_path(
            claim_label,
            name,
            tactic,
            tactic_index,
            source_index,
            statement_index,
            None,
        )
    }

    /// Times the implicit closer proving a simple tactic's open requirement
    /// as a smart tactic of its own at that tactic's site, so its search is
    /// charged to a smart budget and profiled as `implicit solve`, not as the
    /// simple tactic's certificate check.
    pub(super) fn implicit_solve() -> Option<Self> {
        Self::followup_search(crate::instrumentation::IMPLICIT_SOLVE_TACTIC)
    }

    pub(super) fn followup_search(name: &'static str) -> Option<Self> {
        let enclosing = current_timing_tactic()?;
        crate::instrumentation::enabled().then(|| {
            let tactic_name = name.to_string();
            let tactic_class = SourceSiteKind::ExpandableAutomation.profiling_label();
            if crate::instrumentation::starts_enabled() {
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticStarted(
                        crate::instrumentation::TacticEvent {
                            source_tactic_path: enclosing.source_tactic_path.clone(),
                            claim: enclosing.claim_label.clone(),
                            tactic_index: enclosing.tactic_index,
                            tactic_name: tactic_name.clone(),
                            class: tactic_class.to_string(),
                            statement_index: enclosing.statement_index,
                            source_index: enclosing.source_index,
                        },
                    ),
                );
            }
            let context = TimingTacticContext {
                tactic_name: tactic_name.clone(),
                tactic_class: tactic_class.to_string(),
                ..enclosing
            };
            push_timing_tactic(context.clone());
            Self {
                claim_label: context.claim_label.clone(),
                tactic_index: context.tactic_index,
                source_index: context.source_index,
                source_tactic_path: context.source_tactic_path.clone(),
                tactic_name,
                tactic_class,
                statement_index: context.statement_index,
                start: std::time::Instant::now(),
                context,
            }
        })
    }

    pub(super) fn pure_source(
        claim_label: &str,
        path: Vec<usize>,
        tactic: &ProofTactic,
    ) -> Option<Self> {
        let source_index = *path.first()?;
        Self::named_at_path(
            claim_label,
            tactic_name(tactic),
            tactic,
            source_index,
            source_index,
            0,
            Some(path),
        )
    }

    /// Times a written `match`, `if`, `cases`, or `branch` in a function
    /// proof as the control tactic it is, so its own planning, case
    /// partition, and arm joins charge its budget and are attributed to its
    /// line rather than to an enclosing `loop` or to no tactic. Its arms'
    /// tactics still charge their own budgets.
    pub(super) fn structural_node(
        claim_label: &str,
        node: &InternalProofNode,
        statement_index: usize,
    ) -> Option<Self> {
        let (name, index, source_index) = match node {
            InternalProofNode::Match {
                index,
                source_index,
                ..
            } => ("match", *index, *source_index),
            InternalProofNode::If {
                index,
                source_index,
                ..
            } => ("if", *index, *source_index),
            InternalProofNode::Cases {
                index,
                source_index,
                ..
            } => ("cases", *index, *source_index),
            InternalProofNode::Branch {
                index,
                source_index,
                ..
            } => ("branch", *index, *source_index),
            InternalProofNode::Done
            | InternalProofNode::Linear { .. }
            | InternalProofNode::Open { .. }
            | InternalProofNode::CallOutcomes { .. } => return None,
        };
        Self::scoped(
            claim_label,
            name,
            SourceSiteKind::ControlContainer.profiling_label(),
            index,
            source_index,
            statement_index,
            None,
        )
    }

    fn named_at_path(
        claim_label: &str,
        name: &str,
        tactic: &ProofTactic,
        tactic_index: usize,
        source_index: usize,
        statement_index: usize,
        source_tactic_path: Option<Vec<usize>>,
    ) -> Option<Self> {
        Self::scoped(
            claim_label,
            name,
            budget_class(tactic),
            tactic_index,
            source_index,
            statement_index,
            source_tactic_path,
        )
    }

    fn scoped(
        claim_label: &str,
        name: &str,
        tactic_class: &'static str,
        tactic_index: usize,
        source_index: usize,
        statement_index: usize,
        source_tactic_path: Option<Vec<usize>>,
    ) -> Option<Self> {
        if source_index == usize::MAX {
            return None;
        }
        crate::instrumentation::enabled().then(|| {
            if crate::instrumentation::starts_enabled() {
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticStarted(
                        crate::instrumentation::TacticEvent {
                            source_tactic_path: source_tactic_path.clone(),
                            claim: claim_label.to_string(),
                            tactic_index,
                            tactic_name: name.to_string(),
                            class: tactic_class.to_string(),
                            statement_index,
                            source_index,
                        },
                    ),
                );
            }
            let context = TimingTacticContext {
                source_tactic_path: source_tactic_path.clone(),
                claim_label: claim_label.to_string(),
                tactic_index,
                tactic_name: name.to_string(),
                tactic_class: tactic_class.to_string(),
                statement_index,
                source_index,
            };
            push_timing_tactic(context.clone());
            Self {
                claim_label: claim_label.to_string(),
                tactic_index,
                source_index,
                source_tactic_path,
                tactic_name: name.to_string(),
                tactic_class,
                statement_index,
                start: std::time::Instant::now(),
                context,
            }
        })
    }
}

impl Drop for TacticTiming {
    fn drop(&mut self) {
        crate::instrumentation::emit(crate::instrumentation::VerificationEvent::TacticFinished {
            tactic: crate::instrumentation::TacticEvent {
                source_tactic_path: self.source_tactic_path.clone(),
                claim: self.claim_label.clone(),
                tactic_index: self.tactic_index,
                tactic_name: self.tactic_name.clone(),
                class: self.tactic_class.to_string(),
                statement_index: self.statement_index,
                source_index: self.source_index,
            },
            elapsed: self.start.elapsed(),
            work: 0,
        });
        pop_timing_tactic(&self.context);
    }
}
