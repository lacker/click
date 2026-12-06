//! Explicit theorem execution uses the ordinary grouped C proof and its
//! checked execution artifacts. Only the final contract implication is new.
use super::*;
use crate::surface::verification::{
    substitute_contract_segment, substitute_resource_clause_for_summary_in,
};

fn substitute_requirement(
    r: &Requirement,
    substitutions: &ContractSubstitutions<'_>,
) -> Result<Requirement, String> {
    Ok(match r {
        Requirement::Proposition(p) => {
            Requirement::Proposition(substitute_click_proposition_in(p, substitutions)?)
        }
        Requirement::Resource(r) => {
            Requirement::Resource(substitute_resource_clause_for_summary_in(r, substitutions)?)
        }
        Requirement::LoadableSegment { segment } => Requirement::LoadableSegment {
            segment: substitute_contract_segment(segment, substitutions)?,
        },
    })
}

/// Where the one-call wrapper's claims are written: the wrapper proves the
/// theorem's conclusion, so each target-contract clause it owes, and the
/// wrapper's grouped proof, is named as that conclusion's claim
/// ([`TheoremDefinition::ensure_claim_label`]). The cloned target block
/// would name them at the contract's own clauses and closing brace, which no
/// claim of the theorem contains: `click expand --claim` could not select a
/// printed name, and expansion could not find the proof a trace recorded
/// under it. Only the names change: the target's requirement and proof-span
/// positions are kept.
fn conclusion_positions(
    theorem: &TheoremDefinition,
    target: &crate::surface::parser::DeclarationBody,
) -> crate::surface::parser::DeclarationBody {
    let written = theorem.parsed_body();
    let conclusion = written.clauses.first().cloned().flatten();
    crate::surface::parser::DeclarationBody {
        name: written.name.clone(),
        grouped_proof: conclusion.clone(),
        open: written.open.clone(),
        close: written.close.clone(),
        clauses: vec![conclusion.clone(); target.clauses.len().max(1)],
        requirement_clauses: target.requirement_clauses.clone(),
        exceptional_clauses: vec![conclusion; target.exceptional_clauses.len()],
        implicit_proofs: target.implicit_proofs.clone(),
        proof_clauses: target.proof_clauses.clone(),
    }
}

pub(super) fn verify_execution_theorem(
    theorem: &TheoremDefinition,
    spec_definitions: SpecDefinitions<'_>,
    theorems: &TheoremEnvironment,
    environment: Option<&ExecutionEnvironment>,
    resources: &ResourceEnvironment,
    function_source_registry: std::sync::Arc<FunctionSourceRegistry>,
) -> Result<VerifiedPureTheorem, ClickError> {
    let _automation_scope =
        super::super::implicit_solve_scope::ClaimScope::enter(&theorem.ensure_claim_label(0));
    let execution = theorem.executes.as_ref().expect("execution declaration");
    let error = |message: &str| {
        ClickError::new(format!("theorem `{}` executes: {message}", theorem.name()))
            .at_declaration(theorem.name())
            .with_proof_refusal(ProofRefusal::Contract)
    };
    let environment = environment.ok_or_else(|| error("requires a C contract environment"))?;
    let [ensure] = theorem.ensures() else {
        return Err(error("requires exactly one target-contract conclusion"));
    };
    let Ensure::Proposition(
        goal @ SyntaxProposition::PredicateCall {
            name: target_name,
            arguments,
        },
    ) = ensure.ensure()
    else {
        return Err(error(
            "the conclusion must be a contract for the executed callback",
        ));
    };
    // The conclusion chooses the form. A function address executes that named
    // project function and has no source premises; a plain binding executes
    // the theorem's arbitrary callback parameter under its source contracts.
    // The function value leads; the values of the contract's value
    // parameters follow it.
    let concrete_callee = arguments
        .first()
        .and_then(contract_expression_function_address);
    if !theorem.type_parameters().is_empty() {
        return Err(error("an execution theorem takes no type parameters"));
    }
    let callback = match concrete_callee {
        Some(callee) => {
            if callee != execution.callback {
                return Err(error("the conclusion must describe the executed function"));
            }
            if !theorem.parameters().is_empty() {
                return Err(error(
                    "a concrete execution theorem takes no theorem parameters",
                ));
            }
            if !theorem.requires().is_empty() {
                return Err(error(
                    "a concrete execution theorem has no source-contract premises; its source is the executed function's own contract",
                ));
            }
            None
        }
        None => {
            let [callback] = theorem.parameters() else {
                return Err(error("requires exactly one callback theorem parameter"));
            };
            if callback.name() != execution.callback {
                return Err(error(
                    "the executed callback must be the theorem's function-pointer parameter",
                ));
            }
            Some(callback)
        }
    };
    let concrete_callee =
        concrete_callee.map(|name| spec_definitions.predicates.function_execution_name(name));
    let call_name = concrete_callee.unwrap_or(&execution.callback);
    let mut names = BTreeSet::from([execution.callback.clone()]);
    for parameter in &execution.parameters {
        if !names.insert(parameter.name().to_string()) || parameter.name() == "result" {
            return Err(error(
                "call argument names must be distinct from each other, the callback, and result",
            ));
        }
    }
    let is_callback = |arguments: &[SyntaxTerm]| {
        matches!(arguments.first(), Some(SyntaxTerm::Binding(name)) if name == &execution.callback)
            || matches!(arguments.first(), Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name))) if name.is_named(&execution.callback))
    };
    if concrete_callee.is_none() && !is_callback(arguments) {
        return Err(error("the conclusion must describe the executed callback"));
    }
    let target = spec_definitions
        .predicates
        .contract_definition(target_name)
        .ok_or_else(|| error("the conclusion must name a function contract"))?;
    // A contract fact's values, lowered as the theorem's conclusion is.
    let context = pure_theorem_context(theorem, spec_definitions)?;
    let lower = |proposition: &SyntaxProposition| {
        lower_pure_theorem_proposition(
            theorem.name(),
            proposition,
            ContractEnvironment::new(&context.values, &context.array_refs),
            &context.point,
            spec_definitions,
        )
        .map_err(ClickError::new)
    };
    let conclusion = lower(goal)?;
    let target_values = super::contract_fact_values(&conclusion).ok_or_else(|| {
        error("the conclusion's values must be C values, one per target value parameter")
    })?;
    if target_values.len() != target.value_parameters().len() {
        return Err(error(
            "the conclusion must give one value per target value parameter",
        ));
    }
    let mut sources = Vec::new();
    if let Some(callback) = callback {
        if callback.name() == "result"
            && target.function_block().signature().return_type() != InterfaceType::Void
        {
            return Err(error(
                "a return-valued callback parameter must not be named result",
            ));
        }
        if theorem.requires().is_empty() {
            return Err(error("requires at least one source-contract assumption"));
        }
        for requirement in theorem.requires() {
            let Some(SyntaxProposition::PredicateCall { name, arguments }) =
                requirement.proposition()
            else {
                return Err(error(
                    "requires a source-contract assumption for the executed callback",
                ));
            };
            let source = spec_definitions
                .predicates
                .contract_definition(name)
                .ok_or_else(|| error("the source assumption must name a function contract"))?;
            if !is_callback(arguments) {
                return Err(error(
                    "the source assumption must describe the executed callback",
                ));
            }
            if callback.interface_type() != source.function_pointer_type() {
                return Err(error(
                    "executes signature does not match the source contract",
                ));
            }
            let source_values = requirement
                .proposition()
                .map(&lower)
                .transpose()?
                .as_ref()
                .and_then(super::contract_fact_values)
                .filter(|values| values.len() == source.value_parameters().len())
                .ok_or_else(|| {
                    error("a source assumption must give one C value per value parameter")
                })?;
            sources.push((name.as_str(), source_values));
        }
    }
    // A concrete callee is called as ordinary C, so the written parameter list
    // is checked against the signature the call rule will use as well as
    // against the target contract's interface.
    if let Some(callee) = concrete_callee {
        let (parameter_types, return_type) =
            crate::kernel::program_project_function_signature(environment, callee).ok_or_else(
                || {
                    error(&format!(
                        "`{callee}` is not a verified or external function in this project"
                    ))
                },
            )?;
        if parameter_types.len() != execution.parameters.len()
            || execution
                .parameters
                .iter()
                .zip(&parameter_types)
                .any(|(written, declared)| &written.interface_type().to_kernel_type() != declared)
            || target
                .function_block()
                .signature()
                .return_type()
                .to_kernel_type()
                != return_type
        {
            return Err(error(&format!(
                "the executes parameter list does not match the C signature of `{callee}`"
            )));
        }
    }
    // The target's value parameters trail its call parameters.
    let target_parameters = target.function_block().signature().parameters();
    let (call_parameters, value_parameters) =
        target_parameters.split_at(target_parameters.len() - target_values.len());
    if callback.is_some_and(|callback| callback.interface_type() != target.function_pointer_type())
        || execution.parameters.len() != call_parameters.len()
        || execution
            .parameters
            .iter()
            .zip(call_parameters)
            .any(|(written, declared)| {
                written.interface_type() != declared.interface_type()
                    || written.struct_name() != declared.struct_name()
                    || written.pointee_is_constant() != declared.pointee_is_constant()
                    || written.is_reference() != declared.is_reference()
            })
    {
        return Err(error(
            "executes signature does not match the callback and target contract",
        ));
    }
    let SourceProof::Script(tactics) = ensure.proof() else {
        return Err(error("requires an explicit execution proof block"));
    };
    let values = target
        .function_block()
        .signature()
        .parameters()
        .iter()
        .zip(&execution.parameters)
        .map(|(declared, written)| {
            (
                declared.name().to_string(),
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    (written.name().to_string()).into(),
                )),
            )
        })
        .collect::<BTreeMap<_, _>>();
    // The conclusion's `as` map is the only way a target proof parameter is
    // named inside the block, so the target's clauses are rewritten to those
    // names before anything reads them. Goals, ambient facts, diagnostics, and
    // expanded proofs then agree with what the proof script may write.
    let mut instance_renames = BTreeMap::new();
    let declared_parameters = target.proof_parameters().unwrap_or_default();
    if declared_parameters.len() != execution.target_instances().len() {
        return Err(error(
            "the conclusion must introduce one name per target proof parameter",
        ));
    }
    for (declared, (parameter, introduced)) in
        declared_parameters.iter().zip(execution.target_instances())
    {
        let ResourceClause::Named { binding, resource } = declared else {
            return Err(error("a target proof parameter must be a named instance"));
        };
        let ResourceClause::Declared { .. } = resource.as_ref() else {
            return Err(error(
                "a target proof parameter must name a declared resource",
            ));
        };
        if &binding.name != parameter {
            return Err(error(
                "the conclusion's instance map does not match the target proof parameters",
            ));
        }
        instance_renames.insert(
            parameter.clone(),
            InstanceRename {
                name: introduced.clone(),
                identity: binding.instance()?.into(),
                target_identity: None,
            },
        );
    }
    let substitutions = ContractSubstitutions::with_instance_renames(&values, &instance_renames);
    let mut block = target.function_block().clone();
    block.one_call_proof = true;
    block.signature.name = theorem.name().to_string();
    // The wrapper keeps the target's value parameters, each pinned below to
    // the conclusion's value, so its interface is the target's own.
    block.signature.parameters = execution.parameters.clone();
    block
        .signature
        .parameters
        .extend(value_parameters.iter().cloned());
    if let Some(callback) = callback {
        block.signature.parameters.push(callback.clone());
    }
    block.requires = block
        .requires
        .iter()
        .map(|r| substitute_requirement(r, &substitutions))
        .collect::<Result<_, _>>()
        .map_err(ClickError::new)?;
    block.requires.extend(theorem.requires().iter().cloned());
    block.requires.extend(
        value_parameters
            .iter()
            .zip(&target_values)
            .map(|(parameter, value)| {
                Requirement::Proposition(SyntaxProposition::Comparison {
                    left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        (parameter.name().to_string()).into(),
                    )),
                    operator: ComparisonOperator::Equal,
                    right: SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone())),
                })
            }),
    );
    for clause in &mut block.ensures {
        clause.ensure = match &clause.ensure {
            Ensure::Proposition(p) => Ensure::Proposition(
                substitute_click_proposition_in(p, &substitutions).map_err(ClickError::new)?,
            ),
            Ensure::Resource(r) => Ensure::Resource(
                substitute_resource_clause_for_summary_in(r, &substitutions)
                    .map_err(ClickError::new)?,
            ),
        };
    }
    block.grouped_proof = Some(std::sync::Arc::new(ensure.proof().clone()));
    block.body = conclusion_positions(theorem, &block.body);
    let arguments = execution
        .parameters
        .iter()
        .map(|parameter| syntax::CExpression::Variable(parameter.binding_name()))
        .collect();
    let body = if block.signature().return_type() == InterfaceType::Void {
        syntax::CStatement::Call {
            function_name: call_name.to_string(),
            arguments,
            site: crate::languages::c::syntax::CSite::NONE,
            callee: None,
        }
    } else {
        syntax::CStatement::Seq(
            Box::new(syntax::CStatement::CallResult {
                aggregate_layout: None,
                call: 0,
                function_name: call_name.to_string(),
                arguments,
                result_type: None,
                result_aggregate_layout: None,
                result_pointee_constant: false,
                callee: None,
                site: crate::languages::c::syntax::CSite::NONE,
            }),
            Box::new(syntax::CStatement::Return(
                syntax::CExpression::StepResult {
                    step: 0,
                    origin: crate::kernel::StepOrigin::Call(call_name.to_string()),
                    interface_type: Some(block.signature().return_type()),
                    pointee_constant: false,
                    struct_name: None,
                },
                crate::languages::c::syntax::CSite::NONE,
            )),
        )
    };
    // A concrete callee's static storage is installed at the synthetic
    // function's entry, as an imported caller's is.
    let parsed = crate::surface::verification::external_c_function(&block)
        .with_parameter_pointee_layouts(resources.struct_layouts())
        .with_proof_body(body)
        .with_callee_static_storage(
            concrete_callee
                .and_then(|callee| environment.direct_callee_static_storage(callee))
                .into_iter()
                .collect(),
        );
    // The wrapper's binders are named by the conclusion's `as` map; their
    // entry model fields read as `old(k.revision)` like a verified
    // function's own binders.
    crate::surface::lowering::register_entry_model_fields(&block);
    let claims = function_claims(&block);
    let verified = prove_claims_by_grouped_script(
        None,
        "",
        &block,
        &parsed,
        &claims,
        environment,
        spec_definitions,
        resources,
        theorems,
        Arc::new(function_source_registry.for_contract_proof()),
        tactics,
    )?;
    let completed = finish_contract_body_root(&block, &verified)?;
    let rule = completed
        .to_reusable_rule()
        .expect("a synthetic one-call function is never a program entry");
    let authority = match concrete_callee {
        Some(callee) => crate::kernel::prove_executed_concrete_contract_refinement(
            environment,
            callee,
            target_name,
            conclusion.clone(),
            &rule,
        ),
        None => crate::kernel::prove_executed_contract_refinement(
            environment,
            &sources,
            target_name,
            conclusion.clone(),
            &rule,
        ),
    }
    .map_err(|refusal| {
        error(&format!(
            "the checked call does not establish the declared contract implication: {}",
            executed_refinement_detail(refusal, target_name, target.function_block())
        ))
    })?;
    let certificate = verified
        .first()
        .ok_or_else(|| error("missing execution proof"))?
        .expanded_proof_certificate()?;
    Ok(VerifiedPureTheorem {
        theorem_definition: theorem.clone(),
        ensure_index: 0,
        ensure_clause: ensure.clone(),
        proof_kind: ProofKind::TacticScript,
        proof: Some(certificate),
        contract_value_parameters: spec_definitions
            .predicates
            .contract_value_parameters
            .clone(),
        requires: context.requires,
        conclusion,
        kernel_authority: Some(authority),
        checked_completion: None,
    })
}

/// What an execution theorem's refinement refusal says: which check failed,
/// and for an interface difference, which part and clause of the target
/// contract the checked wrapper's interface differs in, with the written
/// clause and where it was written when the kernel retained its source.
fn executed_refinement_detail(
    refusal: crate::kernel::ExecutedRefinementRefusal,
    target_name: &str,
    target: &crate::surface::FunctionBlock,
) -> String {
    use crate::kernel::ExecutedRefinementRefusal::*;
    match refusal {
        MissingTarget => format!("contract `{target_name}` is not declared"),
        MissingSource => "a source contract is not declared".to_string(),
        MissingCallee => "the called function has no verified or external contract".to_string(),
        ConclusionShape => format!(
            "the conclusion is not contract `{target_name}` applied to the called function and \
             one value per value parameter"
        ),
        ValuePins => {
            "the wrapper's value parameters are not pinned to the conclusion's values".to_string()
        }
        CallShape => "the wrapper's body is not exactly one call passing every parameter in order"
            .to_string(),
        SourceRequirement => {
            "the wrapper's requirements are not the source contracts, in order".to_string()
        }
        Interface {
            difference,
            source_requirement,
        } => {
            let written = source_requirement.and_then(|index| {
                let proposition = target.requires().get(index)?.proposition()?;
                Some((
                    crate::surface::diagnostics::describe_click_proposition(proposition),
                    target.requirement_position(index),
                ))
            });
            match written {
                Some((text, Some(position))) => format!(
                    "the checked call's interface differs from contract `{target_name}` at its \
                     requirement `{text}` ({position})"
                ),
                Some((text, None)) => format!(
                    "the checked call's interface differs from contract `{target_name}` at its \
                     requirement `{text}`"
                ),
                None => format!(
                    "the checked call's interface differs from contract `{target_name}` at its {}",
                    interface_part_label(difference)
                ),
            }
        }
    }
}

/// A contract interface part, numbered from 1 among the clauses of that part
/// as the kernel lowered them.
fn interface_part_label(difference: crate::kernel::InterfaceDifference) -> String {
    use crate::kernel::InterfacePart::*;
    let (part, numbered) = match difference.part {
        Return => ("return type", false),
        Exceptions => ("exception signature", false),
        Parameters => ("parameter", true),
        ProofParameters => ("proof parameter", true),
        ValueParameters => ("value parameter", true),
        ResourceRequires => ("resource requirement", true),
        ResourceEnsures => ("resource ensures clause", true),
        ResourceConstructors => ("`constructs` clause", true),
        Requires => ("`requires` clause", true),
        Ensures => ("`ensures` clause", true),
        ExceptionalEnsures => ("`exceptional ensures` clause", true),
        MutableFrame => ("write frame", false),
        ResourceDefinitions => ("resource definitions", false),
        Recursion => ("`decreases` measure", false),
    };
    match difference.clause {
        Some(clause) if numbered => format!("{part} {}", clause + 1),
        _ => part.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::executed_refinement_detail;
    use crate::kernel::{ExecutedRefinementRefusal, InterfaceDifference, InterfacePart};

    fn interface(
        part: InterfacePart,
        clause: usize,
        source_requirement: Option<usize>,
    ) -> ExecutedRefinementRefusal {
        ExecutedRefinementRefusal::Interface {
            difference: InterfaceDifference {
                part,
                clause: Some(clause),
            },
            source_requirement,
        }
    }

    #[test]
    fn refinement_refusal_names_the_written_clause_and_where_it_is() {
        let file = crate::surface::parser::parse(
            r#"
resource marker(p: int32*) { field revision: int32; }
contract int32 Read(int32* p) {
    owns cell: marker(p);
    requires p != 0;
    requires cell.revision < 7;
    ensures result == 0;
    ensures cell.revision == old(cell.revision);
}
"#,
        )
        .unwrap();
        let target = file.contract_definitions()[0].function_block();
        let detail = |refusal| executed_refinement_detail(refusal, "Read", target);
        // The kernel's source map indexes the written requirements, the
        // `owns` clause among them.
        assert_eq!(
            detail(interface(InterfacePart::Requires, 1, Some(2))),
            "the checked call's interface differs from contract `Read` at its requirement \
             `cell.revision < 7` (line 6, column 5)"
        );
        // Without a source, the clause is numbered among the lowered clauses
        // of its part.
        assert_eq!(
            detail(interface(InterfacePart::Ensures, 1, None)),
            "the checked call's interface differs from contract `Read` at its `ensures` clause 2"
        );
        assert_eq!(
            detail(ExecutedRefinementRefusal::CallShape),
            "the wrapper's body is not exactly one call passing every parameter in order"
        );
    }
}

#[cfg(test)]
mod claim_name_tests {
    use super::*;

    const CLICK: &str = "contract const int *Exact(const int *p) {
    views p[0..1];
    ensures result == p;
}
contract const int *Readable(const int *p) {
    views p[0..1];
    ensures result == p;
    ensures result != 0;
}
theorem lift(callback: const int* (*)(const int*)) executes callback(const int* p) {
    requires Exact(callback);
    ensures Readable(callback) by { step(Exact); close(); }
}
verifying \"main.c\";
int read_view(const int *(*f)(const int *), const int *p) {
    requires Exact(f);
    views p[0..1];
    ensures result == p[0];
} by { apply(lift(f)); step(Readable); step_until(function.exit); close(); }
";
    const C: &str = "int read_view(const int *(*f)(const int *), const int *p) { return f(p)[0]; }";

    /// Every claim and proof name the one-call wrapper prints is the
    /// theorem conclusion it proves, and selects that conclusion by the
    /// lookup `click expand --claim` uses, for each clause of a target with
    /// several.
    #[test]
    fn wrapper_claim_names_select_the_theorem_conclusion() {
        let file = crate::surface::parse(CLICK).unwrap();
        let theorem = file
            .theorem_definitions()
            .iter()
            .find(|theorem| theorem.name() == "lift")
            .unwrap();
        let target = file
            .contract_definitions()
            .iter()
            .find(|contract| contract.name() == "Readable")
            .unwrap();
        let mut block = target.function_block().clone();
        block.signature.name = theorem.name().to_string();
        block.body = conclusion_positions(theorem, &block.body);
        let inputs = crate::surface::ProgramInputs::Bundle(vec![("main.c", C)]);
        let select = |claim: &crate::surface::ClaimId| {
            let (line, column) = claim.as_str().split_once(':').unwrap();
            crate::surface::expansion::claim_at(
                None,
                CLICK,
                &inputs,
                line.parse().unwrap(),
                Some(column.parse().unwrap()),
                crate::surface::expansion::ClaimLocationScope::Innermost,
            )
            .unwrap_or_else(|error| panic!("`{}`: {}", claim.printed(), error.reason))
            .label
            .printed()
            .to_string()
        };
        let conclusion = theorem.ensure_claim_label(0).printed().to_string();
        assert_eq!(block.ensures().len(), 2);
        for index in 0..block.ensures().len() {
            let claim = block.ensure_claim_label(index);
            assert_eq!(claim.printed(), conclusion);
            assert_eq!(select(&claim), conclusion);
        }
        // The wrapper's proof is the conclusion's: expansion finds a trace's
        // proof by this exact name.
        let proof = block.contract_claim_label();
        assert_eq!(proof.printed(), conclusion);
        assert_eq!(select(&proof), conclusion);
    }
}
