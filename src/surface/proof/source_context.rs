//! Which written tactics each proof context admits, declared in one place.
//!
//! A written tactic converts to a checked step through one mapping,
//! `ProofStep::from_leaf_tactic`. A context differs only in which tactics it
//! admits; this table says which, so a context never carries its own copy of
//! the conversion.

use super::*;

/// A proof context that interprets written tactics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::surface::proof) enum SourceContext {
    /// A proposition goal: a `have` body, a theorem or claim proof, or an
    /// explicit script inside smart search.
    PureGoal,
    /// An execution frontier that has not reached the function exit: the
    /// linear continuation, a focused execution arm, a loop's `maintain`
    /// body and a linear `with` scope.
    ExecutionFrontier,
    /// A path that has reached the function exit, where a tactic runs once
    /// per concrete outcome.
    PostExecution,
}

impl SourceContext {
    /// Whether this context runs `tactic` as one checked leaf step.
    fn admits_leaf(self, tactic: &ProofTactic) -> bool {
        // Point aliases resolve in the parser. The checked step only
        // retains the declaration in the written proof.
        if matches!(tactic, ProofTactic::PointLet { .. }) {
            return true;
        }
        // Observations select permissions in the proof's concrete state.
        if matches!(
            tactic,
            ProofTactic::ObserveResource(_) | ProofTactic::ObserveSubject(_)
        ) {
            return true;
        }
        match self {
            Self::PureGoal => matches!(
                tactic,
                ProofTactic::ApplyFactUsing { .. }
                    | ProofTactic::PlannedStep(_)
                    | ProofTactic::ApplyInduction { .. }
                    | ProofTactic::Induct { .. }
                    | ProofTactic::Reveal(_)
                    | ProofTactic::Witness(_)
                    | ProofTactic::LetSatisfy(_)
                    | ProofTactic::Choose(_)
                    | ProofTactic::CheckTerminationLocal(_)
                    | ProofTactic::CheckTerminationComponent { .. }
                    | ProofTactic::CheckTerminationCallbacks
                    | ProofTactic::CloseByFact
                    | ProofTactic::ArithmeticUsing(_)
                    | ProofTactic::Preserve(_)
                    | ProofTactic::Intro
                    | ProofTactic::IntroAs(_)
                    | ProofTactic::IntroBinder(_)
                    | ProofTactic::Enumerate
                    | ProofTactic::Rewrite(_)
                    | ProofTactic::Instantiate { .. }
            ),
            Self::ExecutionFrontier => matches!(
                tactic,
                ProofTactic::Step
                    | ProofTactic::StepContract(_)
                    | ProofTactic::StepBind(_)
                    | ProofTactic::StepCall(_)
                    | ProofTactic::UserTactic(_)
                    | ProofTactic::Reveal(_)
                    | ProofTactic::UnfoldResource(_)
                    | ProofTactic::DestroyResource(_)
                    | ProofTactic::UnfoldWitnesses { .. }
                    | ProofTactic::FoldResource(_)
                    | ProofTactic::CreateResource(_)
                    | ProofTactic::ReleaseView(_)
                    | ProofTactic::Iterated(_)
                    | ProofTactic::Instantiate { .. }
                    | ProofTactic::ApplyFactUsing { .. }
                    | ProofTactic::PlannedStep(_)
            ),
            Self::PostExecution => matches!(
                tactic,
                ProofTactic::UserTactic(_)
                    | ProofTactic::ReleaseView(_)
                    | ProofTactic::Iterated(_)
                    | ProofTactic::FoldResource(_)
                    | ProofTactic::CreateResource(_)
                    | ProofTactic::UnfoldResource(_)
                    | ProofTactic::DestroyResource(_)
                    | ProofTactic::UnfoldWitnesses { .. }
                    | ProofTactic::Reveal(_)
                    | ProofTactic::ApplyFactUsing { .. }
                    | ProofTactic::PlannedStep(_)
                    | ProofTactic::Choose(_)
                    | ProofTactic::LetSatisfy(_)
                    | ProofTactic::Instantiate { .. }
                    | ProofTactic::Witness(_)
                    | ProofTactic::Intro
                    | ProofTactic::IntroAs(_)
                    | ProofTactic::IntroBinder(_)
                    | ProofTactic::CloseByFact
                    | ProofTactic::Enumerate
                    | ProofTactic::ArithmeticUsing(_)
                    | ProofTactic::Preserve(_)
                    | ProofTactic::Rewrite(_)
            ),
        }
    }

    /// The checked step for `tactic` when this context admits it as a leaf.
    pub(in crate::surface::proof) fn leaf_step(self, tactic: &ProofTactic) -> Option<ProofStep> {
        if self.admits_leaf(tactic) {
            ProofStep::from_leaf_tactic(tactic)
        } else {
            None
        }
    }

    /// Whether the fixed-state proposition driver can check an outcome arm
    /// step. An arm with an interface has its own proposition goal. A bare
    /// arm can add facts and bindings before rejoining the outcome's goals.
    pub(in crate::surface::proof) fn admits_return_arm_step(
        tactic: &ProofTactic,
        has_interface: bool,
    ) -> bool {
        match tactic {
            ProofTactic::Have(_) | ProofTactic::ApplyFact(_) | ProofTactic::ApplyTheorem(_) => true,
            ProofTactic::Close
            | ProofTactic::Solve
            | ProofTactic::Deduce(_)
            | ProofTactic::Both(_)
            | ProofTactic::All(_)
            | ProofTactic::IntroBlock { .. } => has_interface,
            // The fixed-state runner and the outcome cursor must agree on
            // the leaf operation. An opaque plan has no source operation
            // whose scope we can establish here.
            ProofTactic::PlannedStep(_) => false,
            _ if !Self::PostExecution.admits_leaf(tactic)
                || !Self::PureGoal.admits_leaf(tactic) =>
            {
                false
            }
            // Only a range observation is a checked fact about existing
            // views. Observing a composite projects views.
            ProofTactic::ObserveResource(resource) => matches!(
                resource,
                ResourceClause::OwnMemory(_) | ResourceClause::ViewMemory(_)
            ),
            ProofTactic::ObserveSubject(subject) => {
                let mut subject = subject;
                while let ResourceSubject::At { resource, .. } = subject {
                    subject = resource;
                }
                matches!(
                    subject,
                    ResourceSubject::Memory(_) | ResourceSubject::SavedMemory { .. }
                )
            }
            ProofTactic::CloseByFact
            | ProofTactic::ArithmeticUsing(_)
            | ProofTactic::Rewrite(_)
            | ProofTactic::Preserve(_)
            | ProofTactic::Witness(_)
            | ProofTactic::Intro
            | ProofTactic::IntroAs(_)
            | ProofTactic::IntroBinder(_)
            | ProofTactic::Enumerate => has_interface,
            _ => true,
        }
    }

    /// Whether this context runs `tactic` at all, as a leaf or through its
    /// own checked transition. At an execution frontier the linear
    /// continuation hands the first tactic outside this set, with its
    /// suffix, to the outcome driver; an arm refuses it. A pure goal's
    /// structured tactics are interpreted by the script that owns the goal,
    /// so only its leaves are listed here. After execution, the structured
    /// and smart tactics not yet listed here are still converted by
    /// `flat_post_execution_tactic`.
    pub(in crate::surface::proof) fn admits(self, tactic: &ProofTactic) -> bool {
        self.admits_leaf(tactic)
            || match self {
                Self::PureGoal | Self::PostExecution => false,
                Self::ExecutionFrontier => matches!(
                    tactic,
                    ProofTactic::CloseInvariants
                        | ProofTactic::CloseInvariantsBy(_)
                        | ProofTactic::Choose(_)
                        | ProofTactic::LetSatisfy(_)
                        | ProofTactic::StepProved { .. }
                        | ProofTactic::ApplyFact(_)
                        | ProofTactic::ApplyTheorem(_)
                        | ProofTactic::Have(_)
                        | ProofTactic::ExecuteUntil(_)
                        | ProofTactic::SmartExecute
                        | ProofTactic::Loop(_)
                ),
            }
    }
}
