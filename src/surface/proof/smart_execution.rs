//! Smart execution search, fact transport, and theorem selection.

use super::proof_object::StepUntilTarget;
use super::*;

impl<'a> Proof<'a> {
    /// The guarantees of a theorem application as the caller would write
    /// them: each `ensures` of the applied theorem with the application's
    /// arguments substituted for its parameters, in declaration order.
    ///
    /// This spells conclusions; it establishes nothing. The caller retains
    /// one only after matching it against a fact the checked application
    /// added, so an application this cannot spell yields no conclusions
    /// rather than an error. Pure generic applications retain the exact
    /// instantiated statement from checking. The spelling uses the written
    /// arguments because a resolved match binding can lack a source name.
    pub(in crate::surface::proof) fn theorem_application_surface_conclusions(
        &self,
        application: &TheoremApplication,
        generic_instance: Option<&TheoremDefinition>,
    ) -> Vec<SyntaxProposition> {
        let theorem = if let Some(instance) = generic_instance {
            instance
        } else {
            let environment = match self.context.as_ref() {
                ProofContext::Pure(context) => context.theorem_environment,
                ProofContext::FixedState(context) => context.theorem_environment,
                ProofContext::Execution(context) => context.theorem_environment,
            };
            let Some(theorem) = environment.get(&application.name) else {
                return Vec::new();
            };
            if !theorem.type_parameters().is_empty() {
                return Vec::new();
            }
            theorem
        };
        if theorem.parameters().len() != application.arguments.len() {
            return Vec::new();
        }
        let substitutions = theorem
            .parameters()
            .iter()
            .map(|parameter| parameter.name().to_owned())
            .zip(application.arguments.iter().cloned())
            .collect::<BTreeMap<_, _>>();
        theorem
            .ensures()
            .iter()
            .filter_map(|ensure| match ensure.ensure() {
                Ensure::Proposition(conclusion) => substitute_click_proposition(
                    &crate::surface::proof::theorem_application::observe_machine_parameters(
                        conclusion,
                        theorem.parameters(),
                        &substitutions,
                    ),
                    &substitutions,
                )
                .ok(),
                _ => None,
            })
            .collect()
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/proof/smart_execution.rs");
}

// Discovery methods are deliberately not methods of Proof.

// Source spelling adapters for the kernel ProofSearch interface.
mod history_equalities;
mod search;
pub(super) use search::execute_until;

#[path = "driver/theorems.rs"]
mod driver;
