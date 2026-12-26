//! Surface Click specification syntax, checking, and proof orchestration.
//!
//! Surface Click is the shared specification language for C, C++, and Rust.
//! Target-language frontends belong under `crate::languages`; proof checking
//! uses the shared kernel.

use std::collections::{BTreeMap, BTreeSet};
mod program_values;
use crate::kernel::InstanceId;
#[cfg(test)]
use crate::kernel::StoredConditionTerm;
use crate::kernel::{RetainedProgramValue, ScalarStorageKey, StoredProgramValue};
use program_values::ProgramValueBindings;
use std::fmt;

use crate::instrumentation::{self, TacticEvent, VerificationEvent};
use crate::kernel::proof::PropositionSource;
use crate::kernel::{
    Address, AddressBase, AddressOffset, AlgebraicValue, BitvectorEqualityDerivationStep,
    CheckedFunctionExecution, CheckedFunctionProposition,
    ComparisonOperator as KernelComparisonOperator, CompositeResourceDefinition, ConditionOutcome,
    ExecutionBudget, ExecutionEnvironment, ExecutionPureFact, ExecutionSemantics, ExecutionState,
    ExpressionOutcome, FunctionContract, FunctionContractClaim, FunctionContractClaimKey,
    FunctionContractClaimTarget, FunctionContractExecutionMode, FunctionExecutionCandidates,
    FunctionOutcome, FunctionSpecification, LoopEarlyExit, LoopEffect, LoopEffectCheck,
    LoopEffectSpan, LoopFinalExitCandidate, LoopInvariantCheck, LoopReturnExit, MemoryRange,
    MemorySegment, ProgramExpression, ProgramFunction, ProgramStatement, ProgramType, ProgramValue,
    ProofObligation, Proposition, PropositionDerivation, PureFactContext, Resource,
    ResourceAccessMode as KernelResourceAccessMode, ResourceContext, ResourceContextValidityError,
    ResourceFact, ResourceFamily, ResourceSpec, ResourceStateSource, ResourceTransferRole, Sort,
    SpecAlgebraicExpression, SpecExpression, SpecPoint, SpecPredicateArgument, SpecProposition,
    SpecResource, StatementOutcome, SymbolicExecution, SymbolicMemory, Term, TerminationRefusal,
    Theorem, UnsuitableCallback, Variable, VerifiedLoopRule,
    VerifiedPureTheorem as KernelVerifiedPureTheorem, int32, loop_invariants_hold_at_entry,
    program_assign, program_declare, program_do_while_with_invariant_and_effect_checks,
    program_function, program_function_contract_refinement_arguments, program_function_entry_state,
    program_function_termination_plan, program_if, program_pointer_offsets_proven_equal_for_effect,
    program_seq, program_while_with_invariant_and_effect_checks, prove_int32_le_antisymmetric,
    prove_owned_resource_quantity_nonnegative, prove_program_function_contract_refinement,
    prove_symbolic_execution_statement_verification_paths_with_environment_and_loop_rule_using_budget,
    prove_symbolic_loop_exit_with_proven_phases_using_budget,
    prove_symbolic_program_condition_evaluation, prove_universally_quantified_pure_implication,
    prove_universally_quantified_pure_implication_by_int32_rewrites,
    substitute_int32_variable_in_proposition,
};
use crate::languages::c::syntax::{self, CExpression, LongRank};
use crate::languages::interface::InterfaceType;
use crate::persistent::PersistentMap;

fn contract_expression_function_address(expression: &SyntaxTerm) -> Option<&str> {
    match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::FunctionAddress(name))
        | SyntaxTerm::CUnary {
            op: CUnaryOp::FunctionAddress { key: name, .. },
            ..
        } => Some(name),
        SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(expression)) => {
            match expression.as_ref() {
                ProgramExpression::Variable(name) => name.named(),
                _ => None,
            }
        }
        _ => None,
    }
}

mod c_unary;
pub use c_unary::{CUnaryOp, CastShape, MemberSelection, TypedLoadShape};
mod checking;
pub(crate) mod claim_labels;
pub use claim_labels::{ClaimId, strip_printed_owner};
#[cfg(test)]
pub(crate) use claim_labels::{claim_in_project, claim_prepared, claim_with_inputs};
mod call_arguments;
mod datatype_declarations;
mod diagnostics;
mod expansion;
pub use call_arguments::CallArguments;
mod bounds;
mod generics;
mod integer_conversions;
mod integer_inference;
mod integer_truncation;
mod lambdas;
pub(crate) mod lowering;
mod machine_context;
mod modules;
mod names;
mod parser;
mod pointer_result_types;
pub use crate::languages::{display_source_names, source_display_name};
pub(crate) mod planning;
pub(crate) mod proof_diagnostics;
mod source_registry;
mod struct_values;
mod structural_clauses;
pub(crate) mod tuples;
pub use structural_clauses::StructuralClauses;
mod surface_propositions;
mod typed_surface;
use integer_conversions::*;
use integer_truncation::*;
pub use surface_propositions::SurfacePropositionMap;
pub(crate) use typed_surface::{
    ArithmeticKind, ArithmeticOperator, ComparisonKind, FieldConversion, LeafType, SurfaceArgument,
    SurfaceArray, SurfaceArrayRef, SurfaceArrayRefForm, SurfaceContractFunction, SurfaceField,
    SurfaceLetValue, SurfaceMatchArm, SurfaceProgramField, SurfaceProposition, SurfaceResource,
    SurfaceTerm, elaborate_connectives, print_comparison,
};
mod printing;
mod proof;
pub(crate) mod pure_fact_list;
mod scoped_names;
mod validation;
mod verification;

pub use crate::source::SourceContainer;
use checking::*;
pub use expansion::click_import_sites_in_container;
pub use expansion::{
    ClaimExpansion, ClaimLocationError, ClaimLocationScope, ClickImportSite, ContractProofClaim,
    ProofSourceIndex, SelectedTacticExpansion, SmartTacticCandidate, SmartTacticSelectionError,
    SmartTacticSourceSite, SourceClaim, SourcePosition, c_select_smart_tactic,
    c_smart_tactic_source_sites, c_tactic_source_position, claim_at, claim_ids,
    claim_in_rewritten_source, claim_owners, click_declaration_source_position, click_import_sites,
    expand_c_claim_source, expand_c_claim_source_by_label, expand_c_prepared_claim_source_by_label,
    expand_c_prepared_tactic_source_at, expand_c_tactic_source_at, expand_c_tactics_source_at,
    expand_claim_by_label, expand_program_prepared_claim_source_by_label,
    expand_program_prepared_tactic_source_at, expand_project_claim_source_by_label,
    expand_project_tactic_source_at, expand_project_tactics_source_at, expand_tactics_source_at,
    expand_verified_function_claim_source_by_label, project_select_smart_tactic,
    project_smart_tactic_source_sites, project_tactic_source_position,
    project_tactic_source_positions, select_smart_tactic, selected_c_target,
    selected_project_c_target, selected_project_thread_runtime, selected_thread_runtime,
    smart_tactic_source_sites, tactic_source_position, verifying_source_paths,
};
use expansion::{
    ExpansionCapture, NestedTacticCapture, ProofSite, VerificationTarget, verification_target_at,
    verification_target_at_context,
};
use lowering::*;
pub(crate) use modules::project_relative_source;
pub use modules::resolve_click_project;

/// Whether a `.click` source is a declaration module: it declares only
/// imports, specification types, predicates, pure functions, and resources,
/// so it owns no claim and is verified only through the sidecars that import
/// it. Directory targets do not select such a file as an entry.
pub fn click_source_is_declaration_module(source: &str) -> bool {
    parser::declares_only_definitions(source, false)
}

/// Interface function heads are declarations even when written in a
/// language whose syntax requires the importing sidecar's compiler inputs.
pub fn interface_is_declaration_module(source: &str) -> bool {
    parser::declares_only_definitions(source, true)
}
use parser::ContractLetBinding;
pub use printing::{format_proof_certificate, format_proof_tactics};
use proof::*;
pub(crate) use pure_fact_list::PureFactList;
use source_registry::*;
#[cfg(test)]
#[cfg(test)]
use validation::proof_theorem_definitions;
use validation::{
    combined_click_function_definitions, combined_external_function_blocks,
    combined_predicate_definitions, combined_resource_definitions, contains_at_expression,
    contains_old_expression, describe_interface_type, describe_resource_clause,
    proposition_contains_liveness_claim, proposition_contains_old_expression,
    proposition_contains_resource_count, standard_library_theorem_definitions,
    standard_library_theorem_index,
};
pub(in crate::surface) use verification::ProgramSourceContext;
pub(in crate::surface) use verification::*;
pub use verification::{
    IncrementalSelection, ModelAssumption, ModelFamily, ProgramInputs, ProjectVerificationSummary,
    ProjectVerifier, ProofArtifactIdentity, SorryAdmission, SummarizedVerification,
    c_external_dependencies, c_incremental_selection, c_prepared_external_dependencies,
    c_project_function_names, c_source_function_names, parse, project_selected_proof_names,
    project_summary, take_sorry_admissions, verify_c_prepared_project, verify_c_prepared_sources,
    verify_c_prepared_sources_functions, verify_c_project, verify_c_sources, verify_c_sources_at,
    verify_c_sources_functions, verify_click_theorems, verify_program_prepared_project,
    verify_project_at, verify_project_functions, verify_project_theorem,
    verify_project_with_summary, verify_sources_at, verify_standard_library, with_allow_sorry,
};
mod proof_trace;
pub use proof::{
    check_audit_claim, without_implicit_solve, without_implicit_solve_for_claim,
    without_proof_search, without_proof_search_for_claim,
};
pub use proof_trace::with_proof_trace;

/// Render one accepted checked path while `with_proof_trace` is active.
/// The selected tactic, when supplied, must occur on that path.
pub fn accepted_proof_trace(
    tactic_location: &dyn Fn(&str, &[usize]) -> Option<(String, crate::source::SourcePosition)>,
    branch_arm: &dyn Fn(&str, &[usize], &crate::source::SourcePosition) -> Option<usize>,
    have_body_contains: &dyn Fn(&str, &[usize], &crate::source::SourcePosition) -> bool,
    target: Option<&crate::source::SourcePosition>,
) -> Option<String> {
    let _typed = proof_diagnostics::render::TypedNotationScope::enter();
    let mut labels = proof_diagnostics::render::MemoryStateLabels::ambient();
    proof_trace::render_accepted(
        &mut labels,
        tactic_location,
        branch_arm,
        have_body_contains,
        target,
    )
    .map(|mut trace| {
        proof_trace::append_legend(&mut trace, &mut labels);
        trace
            .lines()
            .map(|line| line.strip_prefix("  ").unwrap_or(line))
            .collect::<Vec<_>>()
            .join("\n")
    })
}

/// Maximum UTF-8 bytes in an ordinary verifier error message. Set
/// `CLICK_FULL_DIAGNOSTICS=1` when an engine investigation needs unbounded
/// internal state.
pub const DEFAULT_DIAGNOSTIC_BYTE_LIMIT: usize = 16 * 1024;
pub const FULL_DIAGNOSTICS_ENV: &str = "CLICK_FULL_DIAGNOSTICS";

/// Apply the ordinary diagnostic byte limit after all context is assembled.
/// Explicit proof traces must be appended separately, after this boundary.
pub fn bound_diagnostic_message(message: String) -> String {
    diagnostics::bound_error_message(message)
}

/// User-visible word spellings recognized by Surface Click, including
/// contextual syntax words and compatibility-only spellings. Documentation
/// coverage compares this registry bidirectionally with its public inventory.
pub const SURFACE_CLICK_WORDS: &[&str] = &[
    "abstract",
    "address",
    "aligned",
    "all",
    "and",
    "any",
    "apply",
    "arithmetic",
    "as",
    "assumption",
    "at",
    "auto",
    "back_edge",
    "both",
    "bound",
    "branch",
    "outcomes",
    "by",
    "byte_offset",
    "with_address",
    "call",
    "cases",
    "close",
    "deduce",
    "close_invariants",
    "constructs",
    "create",
    "destroy",
    "consumes",
    "contains",
    "contract",
    "count",
    "decreases",
    "defined",
    "diverges",
    "else",
    "ensures",
    "ensuring",
    "executes",
    "entry",
    "enum",
    "enumerate",
    "exact",
    "execute",
    "execute_until",
    "exists",
    "exit",
    "extends",
    "fact",
    "false",
    "field",
    "finish",
    "fold",
    "forall",
    "fn",
    "function",
    "have",
    "if",
    "import",
    "implies",
    "program",
    "in",
    "induct",
    "initialize",
    "instance",
    "instantiate",
    "int32",
    "intro",
    "invariant",
    "known",
    "law",
    "let",
    "load",
    "loop",
    "maintain",
    "match",
    "memory",
    "mode",
    "moves_in",
    "moves_out",
    "normalize",
    "not",
    "object",
    "observe",
    "obtain",
    "of",
    "old",
    "with",
    "or",
    "owns",
    "pack",
    "Packable",
    "predicate",
    "prop",
    "produces",
    "projects",
    "read",
    "read_event",
    "requires",
    "resource",
    "region",
    "rewrite",
    "same_allocation",
    "little_endian",
    "separate",
    "shadowed",
    "float32_from_bits",
    "float64_from_bits",
    "sizeof",
    "solve",
    "sorry",
    "spec",
    "statement",
    "step",
    "step_until",
    "struct",
    "tactic",
    "tag",
    "target",
    "theorem",
    "then",
    "type",
    "type_of",
    "uint8",
    "intn",
    "uintn",
    "unfold",
    "unpack",
    "uninitialized",
    "using",
    "verifying",
    "viewable",
    "views",
    "void",
    "where",
    "witness",
    "write",
    "true",
    "termination",
    "termination_local",
    "termination_strict",
    "termination_body",
    "termination_returns",
    "termination_divergence",
    "termination_callbacks",
    "strict",
    "normal",
    "check_termination_local",
    "check_termination_component",
    "check_termination_callbacks",
    "check_uintn",
];

/// Stable identifiers for the documented Surface Click declaration,
/// contract, proposition, expression, and operator families. Individual word
/// forms are tracked separately in [`SURFACE_CLICK_WORDS`].
pub const SURFACE_CLICK_FORMS: &[&str] = &[
    "algebraic-constructor",
    "algebraic-declaration",
    "bound-declaration",
    "bound-instance",
    "bound-operation",
    "bound-law",
    "all",
    "and",
    "any",
    "at",
    "at-expression",
    "exact-expression",
    "shadowed-expression",
    "region-allocation",
    "region-footprint",
    "region-parameter",
    "string-literal-reference",
    "read-event-result",
    "auto",
    "bool",
    "by",
    "c-fragment",
    "contains-proposition",
    "contract",
    "decreases",
    "defined",
    "diverges",
    "effect",
    "ensures",
    "exists",
    "fold",
    "forall",
    "function",
    "if-expression",
    "import",
    "iterated-ownership",
    "implies",
    "lambda",
    "lambda-application",
    "proposition-value",
    "let-where",
    "match-expression",
    "not",
    "old",
    "operator-bit-and",
    "operator-bit-not",
    "operator-bit-or",
    "operator-bit-xor",
    "operator-divide",
    "operator-eq",
    "operator-field",
    "operator-ge",
    "operator-gt",
    "operator-index",
    "operator-in",
    "operator-le",
    "operator-lt",
    "operator-minus",
    "operator-multiply",
    "operator-ne",
    "operator-plus",
    "operator-range",
    "operator-remainder",
    "operator-shift-left",
    "operator-shift-right",
    "or",
    "predicate",
    "predicate-call",
    "read",
    "requires",
    "resource",
    "resource-clause",
    "resource-witness",
    "same-object",
    "separate",
    "tactic",
    "target",
    "theorem",
    "type-value",
    "type-query",
    "package",
    "typed-match",
    "verifying",
    "viewable",
    "write",
    "termination",
    "termination-goals",
];

/// The `click::` path of a Click library module identity:
/// `library/c/string.interface.click` is `click::c::string`.
fn library_module_path(identity: &str) -> String {
    let relative = identity
        .strip_prefix("library/")
        .and_then(|path| {
            path.strip_suffix(".interface.click")
                .or_else(|| path.strip_suffix(".click"))
        })
        .unwrap_or(identity);
    format!("click::{}", relative.replace('/', "::"))
}

/// The primitive types the Click library declares with `type`, like
/// `uint32` is to the kernel: each has no definition, only the library's
/// bodyless functions over it and the axioms relating them. Only a library
/// module declares one, and only one listed here.
pub(crate) const LIBRARY_PRIMITIVE_TYPES: &[&str] = &["Vec", "type", "any", "Representation"];

/// The name a loop's invariants and proof read its pass count by: the number
/// of passes the loop has completed.
pub(crate) const LOOP_ITERATIONS_NAME: &str = "iterations";

/// The spelling of a loop's pass count past the loop: `loop(i).iterations`.
pub(crate) fn loop_iterations_spelling(index: usize) -> String {
    format!("loop({index}).{LOOP_ITERATIONS_NAME}")
}

/// The Rust accessors a proof reads a loop's iterator through, as written
/// after `iter.`: a call such as `len()` or a public field such as `start`.
pub(crate) const RUST_ITERATOR_ACCESSORS: [&str; 16] = [
    "len()",
    "count",
    "as_slice()",
    "as_slice().as_ptr()",
    "start",
    "end",
    "start()",
    "end()",
    "is_empty()",
    "v",
    "v.len()",
    "v.as_ptr()",
    "rem",
    "rem.len()",
    "rem.as_ptr()",
    "chunk_size",
];

/// The accessors of an iterator of `kind`, which are Rust's own:
/// `ExactSizeIterator::len`, `slice::Iter::as_slice`, a `Range`'s `start`
/// and `end` fields, a `RangeInclusive`'s `start()`, `end()`, and `is_empty()`, and a
/// `ChunksExact`'s fields `v`, `rem` and `chunk_size`.
pub(crate) fn rust_iterator_accessors(
    kind: crate::languages::interface::RustIteratorKind,
) -> &'static [&'static str] {
    match kind {
        crate::languages::interface::RustIteratorKind::Slice => {
            &["len()", "as_slice()", "as_slice().as_ptr()"]
        }
        crate::languages::interface::RustIteratorKind::Enumerate => {
            &["len()", "as_slice()", "as_slice().as_ptr()", "count"]
        }
        crate::languages::interface::RustIteratorKind::Range => &["start", "end", "len()"],
        crate::languages::interface::RustIteratorKind::RangeInclusive => {
            &["start()", "end()", "is_empty()"]
        }
        // A crate's own iterator is a struct the program holds: a proof
        // reads its fields through the local, `iter.n`.
        crate::languages::interface::RustIteratorKind::User => &[],
        crate::languages::interface::RustIteratorKind::Chunks => &[
            "v",
            "v.len()",
            "v.as_ptr()",
            "rem",
            "rem.len()",
            "rem.as_ptr()",
            "chunk_size",
            "len()",
        ],
    }
}

/// `iter.<accessor>` of `iterator`, read from the state the importer keeps
/// for it. `iter.as_slice()` is a slice, as a slice parameter is.
pub(crate) fn rust_iterator_method(
    iterator: &crate::languages::interface::RustLoopIterator,
    accessor: &str,
) -> Result<SyntaxTerm, String> {
    use crate::languages::interface::RustIteratorKind as K;
    let expression = match (iterator.kind, accessor) {
        // A slice iterator is the slice it still covers, one wide value
        // (`design/rust-slice-values.md`, step 4b): `iter.as_slice()` is
        // that slice, `iter.as_slice().as_ptr()` its data pointer and
        // `iter.len()` its length. An enumeration also counts what it has
        // yielded.
        (K::Slice | K::Enumerate, "len()" | "as_slice()" | "as_slice().as_ptr()") => {
            let fields = iterator
                .slice_fields
                .as_ref()
                .ok_or("missing slice iterator fields")?;
            let slice = ProgramExpression::Variable(fields.slice.clone());
            match accessor {
                "len()" => ProgramExpression::SliceLength(Box::new(slice)),
                "as_slice()" => slice,
                _ => ProgramExpression::SliceData(Box::new(slice)),
            }
        }
        (K::Enumerate, "count") => ProgramExpression::Variable(
            iterator
                .count_binding
                .clone()
                .ok_or("missing count binding for enumerated iterator")?,
        ),
        (K::Range, "start" | "end" | "len()")
        | (K::RangeInclusive, "start()" | "end()" | "is_empty()") => {
            let [start, end] = iterator
                .range_bounds
                .clone()
                .ok_or("missing range bounds")?
                .map(ProgramExpression::Variable);
            match accessor {
                "start" | "start()" => start,
                "end" | "end()" => end,
                "len()" => ProgramExpression::Subtract(Box::new(end), Box::new(start)),
                _ => {
                    return proposition_bool_value(SyntaxProposition::Comparison {
                        left: SyntaxTerm::ProgramExpression(start),
                        operator: ComparisonOperator::GreaterThan,
                        right: SyntaxTerm::ProgramExpression(end),
                    });
                }
            }
        }
        // A slice field is one wide value, as a slice parameter is
        // (`design/rust-slice-values.md`, step 4c): `iter.v` is the slice,
        // `iter.v.as_ptr()` its data pointer and `iter.v.len()` its length.
        (
            K::Chunks,
            "v" | "v.len()" | "v.as_ptr()" | "rem" | "rem.len()" | "rem.as_ptr()" | "chunk_size"
            | "len()",
        ) => {
            let fields = iterator
                .chunk_fields
                .as_ref()
                .ok_or("missing chunk iterator fields")?;
            let (field, component) = accessor.split_once('.').unwrap_or((accessor, ""));
            let slice = match field {
                "v" | "len()" => &fields.remaining,
                "rem" => &fields.remainder,
                _ => &fields.size,
            };
            let slice = ProgramExpression::Variable(slice.clone());
            match (accessor, component) {
                ("len()", _) => ProgramExpression::Divide(
                    Box::new(ProgramExpression::SliceLength(Box::new(slice))),
                    Box::new(ProgramExpression::Variable(fields.size.clone())),
                ),
                (_, "len()") => ProgramExpression::SliceLength(Box::new(slice)),
                (_, "as_ptr()") => ProgramExpression::SliceData(Box::new(slice)),
                _ => slice,
            }
        }
        _ => {
            return Err(format!(
                "`iter.{accessor}` is not an accessor of this loop's {} iterator{}",
                match iterator.kind {
                    K::Slice => "slice",
                    K::Enumerate => "enumerated",
                    K::Range => "range",
                    K::RangeInclusive => "inclusive range",
                    K::User => "crate",
                    K::Chunks => "`chunks_exact`",
                },
                match rust_iterator_accessors(iterator.kind) {
                    [] => " (it has none yet)".to_string(),
                    accessors => format!(
                        "; it has {}",
                        accessors
                            .iter()
                            .map(|accessor| format!("`iter.{accessor}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                }
            ));
        }
    };
    Ok(SyntaxTerm::ProgramExpression(expression))
}

/// The Rust spelling of the importer's iterator state variable `name` in a
/// function whose loops advance `iterators`: `loop(i).iter.len()` for loop
/// `i`'s remaining length, `loop(i).iter.as_slice()` for its slice, and
/// bare `iter.len()` for the iterator of `current`, the loop whose phases
/// are being checked.
pub(crate) fn rust_iterator_spelling(
    iterators: &[Option<crate::languages::interface::RustLoopIterator>],
    current: Option<usize>,
    name: &crate::kernel::BindingName,
) -> Option<String> {
    let variable = SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone()));
    let accessor_of = |iterator: &crate::languages::interface::RustLoopIterator| {
        rust_iterator_accessors(iterator.kind)
            .iter()
            .find(|accessor| {
                rust_iterator_method(iterator, accessor).ok().as_ref() == Some(&variable)
            })
    };
    if let Some(index) = current
        && let Some(Some(iterator)) = iterators.get(index)
        && let Some(accessor) = accessor_of(iterator)
    {
        return Some(format!("iter.{accessor}"));
    }
    iterators.iter().enumerate().find_map(|(index, iterator)| {
        let accessor = accessor_of(iterator.as_ref()?)?;
        Some(format!("loop({index}).iter.{accessor}"))
    })
}

/// The proof names a loop's iterator gives inside loop `loop_index` of the
/// Rust function `signature`: `iter.len()` and `iter.as_slice()`, when that
/// loop advances one.
pub(crate) fn loop_iterator_bindings(
    signature: &FunctionSignature,
    loop_index: usize,
) -> Vec<(String, SyntaxTerm)> {
    let Some(iterator) = signature
        .rust_loop_iterators()
        .get(loop_index)
        .cloned()
        .flatten()
    else {
        return Vec::new();
    };
    rust_iterator_accessors(iterator.kind)
        .iter()
        .filter_map(|accessor| {
            Some((
                format!("iter.{accessor}"),
                rust_iterator_method(&iterator, accessor).ok()?,
            ))
        })
        .collect()
}

/// Whether a bare `name` is a Click value, `result` or a loop's
/// `iterations`, so a program binding of that name is written `program::name`.
pub(crate) fn is_click_value_name(name: impl Into<crate::kernel::BindingName>) -> bool {
    let name = name.into();
    let Some(name) = name.named() else {
        return false;
    };
    name == "result" || name == LOOP_ITERATIONS_NAME
}

/// Whether `name` is a loop's pass count as the parser spells it.
pub(crate) fn is_loop_iterations_spelling(name: &str) -> bool {
    loop_iterations_digits(name).is_some()
}

fn loop_iterations_digits(name: &str) -> Option<&str> {
    name.strip_prefix("loop(")?
        .strip_suffix(").iterations")
        .filter(|index| !index.is_empty() && index.bytes().all(|byte| byte.is_ascii_digit()))
}

/// All Click library modules as `(identity, source)` pairs in declaration
/// order. Each module is parsed with the declarations of the modules before
/// it. `IMPLICIT_LIBRARY_MODULES` lists the subset every sidecar sees.
const CLICK_LIBRARY_MODULES: &[(&str, &str)] = &[
    (
        "library/separation.click",
        include_str!("../library/separation.click"),
    ),
    (
        "library/primitives.click",
        include_str!("../library/primitives.click"),
    ),
    ("library/nat.click", include_str!("../library/nat.click")),
    ("library/list.click", include_str!("../library/list.click")),
    (
        "library/option.click",
        include_str!("../library/option.click"),
    ),
    (
        "library/result.click",
        include_str!("../library/result.click"),
    ),
    (
        "library/int_range.click",
        include_str!("../library/int_range.click"),
    ),
    (
        "library/permutation.click",
        include_str!("../library/permutation.click"),
    ),
    (
        "library/integer.click",
        include_str!("../library/integer.click"),
    ),
    (
        "library/bytes.click",
        include_str!("../library/bytes.click"),
    ),
    (
        "library/range.click",
        include_str!("../library/range.click"),
    ),
    ("library/utf8.click", include_str!("../library/utf8.click")),
    ("library/fold.click", include_str!("../library/fold.click")),
    (
        "library/float_order.click",
        include_str!("../library/float_order.click"),
    ),
    (
        "library/c/string.interface.click",
        include_str!("../library/c/string.interface.click"),
    ),
    (
        "library/c/errno.interface.click",
        include_str!("../library/c/errno.interface.click"),
    ),
    (
        "library/c/assert.interface.click",
        include_str!("../library/c/assert.interface.click"),
    ),
    (
        "library/c/math.interface.click",
        include_str!("../library/c/math.interface.click"),
    ),
    (
        "library/c/stdarg.click",
        include_str!("../library/c/stdarg.click"),
    ),
    (
        "library/c/stdio.click",
        include_str!("../library/c/stdio.click"),
    ),
    (
        "library/cpp/vector_state.click",
        include_str!("../library/cpp/vector_state.click"),
    ),
    (
        "library/rust/i8.click",
        include_str!("../library/rust/i8.click"),
    ),
    (
        "library/rust/i16.click",
        include_str!("../library/rust/i16.click"),
    ),
    (
        "library/rust/i32.click",
        include_str!("../library/rust/i32.click"),
    ),
    (
        "library/rust/i64.click",
        include_str!("../library/rust/i64.click"),
    ),
    (
        "library/rust/isize.click",
        include_str!("../library/rust/isize.click"),
    ),
    (
        "library/rust/u8.click",
        include_str!("../library/rust/u8.click"),
    ),
    (
        "library/rust/u16.click",
        include_str!("../library/rust/u16.click"),
    ),
    (
        "library/rust/u32.click",
        include_str!("../library/rust/u32.click"),
    ),
    (
        "library/rust/u64.click",
        include_str!("../library/rust/u64.click"),
    ),
    (
        "library/rust/usize.click",
        include_str!("../library/rust/usize.click"),
    ),
    (
        "library/rust/option.click",
        include_str!("../library/rust/option.click"),
    ),
    (
        "library/rust/result.click",
        include_str!("../library/rust/result.click"),
    ),
    (
        "library/rust/vec.click",
        include_str!("../library/rust/vec.click"),
    ),
    (
        "library/rust/slice.click",
        include_str!("../library/rust/slice.click"),
    ),
    (
        "library/rust/str.click",
        include_str!("../library/rust/str.click"),
    ),
];

/// Emits one non-overlapping verifier phase on every exit path, including an
/// early `?`; see [`instrumentation::VerificationPhase`].
type VerificationTimingPhase = instrumentation::VerificationPhase;

fn check_verification_deadline() -> Result<(), ClickError> {
    charge_verification_work(1)
}

fn charge_verification_work(units: usize) -> Result<(), ClickError> {
    if instrumentation::deadline_exceeded_with_work(units) {
        Err(ClickError::new(format!(
            "verification budget exhausted inside {}",
            instrumentation::deadline_context()
        )))
    } else {
        Ok(())
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct ReferenceBindingContracts {
    conversions: std::sync::Arc<BTreeSet<crate::kernel::CppObjectConversion>>,
    rust_conversions: std::sync::Arc<BTreeSet<crate::kernel::RustObjectConversion>>,
    written: BTreeMap<crate::kernel::ReferenceBindingContract, FunctionBlock>,
}

/// The resolved implementation whose model translates an inherited interface.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct OverrideImplementation(String);

impl std::borrow::Borrow<str> for OverrideImplementation {
    fn borrow(&self) -> &str {
        &self.0
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClickFile {
    /// Physical struct strides retained for generic theorem instantiation.
    record_sizes: std::sync::Arc<BTreeMap<ProgramType, u32>>,
    /// Unique source spelling to C execution identity, shared by specification lowering.
    program_function_names: std::sync::Arc<BTreeMap<String, String>>,
    imports: Vec<ImportDeclaration>,
    /// Click library modules this file imports with `import click::...;`, as
    /// their `library/` identities, once each in source order.
    library_imports: Vec<String>,
    verifying_sources: Vec<String>,
    /// Imported function contracts the entry sidecar asks to prove.
    verify_interfaces: BTreeSet<String>,
    c_library_values: BTreeMap<String, CLibraryValue>,
    /// The C implementation target this file selects with a `target`
    /// directive. `None` selects the default target.
    c_target: Option<crate::languages::c::target::CTarget>,
    /// Explicit trusted thread-runtime profile. Absent means ordinary C
    /// verification grants no create/join semantics.
    thread_runtime: crate::languages::c::thread_runtime::CThreadRuntime,
    bounds: std::sync::Arc<bounds::Catalog>,
    algebraic_type_definitions: Vec<AlgebraicTypeDefinition>,
    predicate_definitions: Vec<PredicateDefinition>,
    click_function_definitions: Vec<ClickFunctionDefinition>,
    resource_definitions: Vec<ResourceDefinition>,
    theorem_definitions: Vec<TheoremDefinition>,
    contract_definitions: Vec<ContractDefinition>,
    function_blocks: Vec<FunctionBlock>,
    cpp_virtual_interfaces: BTreeMap<String, FunctionBlock>,
    override_contracts: BTreeMap<OverrideImplementation, ContractDefinition>,
    binding_contracts: ReferenceBindingContracts,
    termination_proof: Option<Vec<ProofTactic>>,
    termination_span: Option<(crate::source::SourcePosition, crate::source::SourcePosition)>,
    /// User-defined tactics: contracts over the proof state, each proved once
    /// and then applied as one simple step.
    tactic_definitions: Vec<TacticDefinition>,
    /// Canonical project-relative owner of every declaration in this resolved
    /// file. Surface names are intentionally unqualified in the first module
    /// delivery; the owner keeps the internal identity qualified without
    /// changing the language spelling.
    declaration_owners: BTreeMap<DeclarationIdentity, String>,
    /// The module whose proofs this resolved file selects. Imported modules
    /// contribute declarations, never executable proof targets.
    entry_module: Option<String>,
    /// The imported sidecars that verify sources.
    imported_sidecars: Vec<std::sync::Arc<modules::ContractOrigin>>,
    /// Where the parser read the entry module's declarations and proofs, so
    /// a tool addresses the source through what the parser read.
    source_spans: std::sync::Arc<parser::SourceSpans>,
    /// The declarations whose address this file or a module it imports writes,
    /// however it spells it. A proof can instantiate a pointer there.
    addressed_names: BTreeSet<crate::kernel::BindingName>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CLibraryValue {
    interface_type: InterfaceType,
    pointee_constant: bool,
    linked_value: Option<ProgramValue>,
}

impl CLibraryValue {
    fn matches_global(&self, global: &crate::languages::c::syntax::CGlobal) -> bool {
        global.interface_type() == self.interface_type
            && global.pointee_is_constant() == self.pointee_constant
            && global.is_constant()
            && !global.is_volatile()
            && !global.pointee_is_volatile()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImportDeclaration {
    path: String,
    position: crate::source::SourcePosition,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum DeclarationIdentity {
    AlgebraicType(String),
    Predicate(String),
    Function(String),
    Resource(String),
    Theorem(String),
    Contract(String),
    ProgramFunction(String),
    CLibraryValue(String),
    Tactic(String),
}

impl std::fmt::Display for DeclarationIdentity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (kind, name) = match self {
            Self::AlgebraicType(name) => ("type", name),
            Self::Predicate(name) => ("predicate", name),
            Self::Function(name) => ("function", name),
            Self::Resource(name) => ("resource", name),
            Self::Theorem(name) => ("theorem", name),
            Self::Contract(name) => ("contract", name),
            Self::ProgramFunction(name) => ("C function", name),
            Self::CLibraryValue(name) => ("C library value", name),
            Self::Tactic(name) => ("tactic", name),
        };
        write!(f, "{kind} `{name}`")
    }
}

/// What a module's text selects before any C source is read.
#[derive(Debug)]
struct ModuleDirectives {
    c_target: Option<crate::languages::c::target::CTarget>,
    verifying: Vec<String>,
}

/// One canonical source file in a resolved local specification graph.
#[derive(Clone, Debug)]
pub struct ClickModuleSource {
    identity: String,
    source: String,
    imports: Vec<String>,
    /// Lines of the module's file that precede `source`: zero for a sidecar,
    /// and the lines before the ```click block body for an mdtest.
    /// Diagnostics add it so they name the line a person edits.
    line_offset: usize,
    /// Read from `source` on first use, once for every clone.
    directives: std::sync::Arc<std::sync::OnceLock<ModuleDirectives>>,
}

impl PartialEq for ClickModuleSource {
    fn eq(&self, other: &Self) -> bool {
        let Self {
            identity,
            source,
            imports,
            line_offset,
            // Determined by `source`.
            directives: _,
        } = self;
        (identity, source, imports, line_offset)
            == (
                &other.identity,
                &other.source,
                &other.imports,
                &other.line_offset,
            )
    }
}

impl Eq for ClickModuleSource {}

impl ClickModuleSource {
    pub fn new(
        identity: impl Into<String>,
        source: impl Into<String>,
        imports: impl IntoIterator<Item = String>,
    ) -> Self {
        Self {
            identity: identity.into(),
            source: source.into(),
            imports: imports.into_iter().collect(),
            line_offset: 0,
            directives: Default::default(),
        }
    }

    fn directives(&self) -> Result<&ModuleDirectives, ClickError> {
        if let Some(directives) = self.directives.get() {
            return Ok(directives);
        }
        let directives = expansion::module_directives(&self.source)?;
        Ok(self.directives.get_or_init(|| directives))
    }

    /// The C target the module's own text selects.
    pub fn declared_c_target(
        &self,
    ) -> Result<Option<crate::languages::c::target::CTarget>, ClickError> {
        Ok(self.directives()?.c_target)
    }

    /// The paths of the module's `verifying` clauses, as it writes them.
    pub fn verifying_source_paths(&self) -> Result<&[String], ClickError> {
        Ok(&self.directives()?.verifying)
    }

    pub fn identity(&self) -> &str {
        &self.identity
    }

    pub fn line_offset(&self) -> usize {
        self.line_offset
    }

    pub fn source(&self) -> &str {
        &self.source
    }

    pub fn imports(&self) -> &[String] {
        &self.imports
    }
}

/// Immutable, canonical specification inputs for one entry module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClickProject {
    entry: String,
    modules: Vec<ClickModuleSource>,
    c_profile: Option<CProjectProfile>,
    /// C bundle sources extracted from a larger file, by bundle path, so
    /// their diagnostics name that file and line. Empty for C files on disk.
    c_source_containers: BTreeMap<String, crate::source::SourceContainer>,
    /// The C sources the imported modules verify, with their local headers,
    /// by project-relative path.
    imported_c_sources: std::sync::Arc<BTreeMap<String, String>>,
    /// The project file whose units compile a module's sources, by module.
    /// Two project files can compile one source to different programs.
    unit_projects: std::sync::Arc<BTreeMap<String, String>>,
    /// The captures of the sources each imported module verifies in units.
    imported_captures: modules::ImportedCaptures,
}

/// One project-wide C implementation selection. Files loaded without a
/// project config retain the historical sidecar directives and defaults.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CProjectProfile {
    pub target: Option<crate::languages::c::target::CTarget>,
    pub runtime: Option<crate::languages::c::thread_runtime::CThreadRuntime>,
}

impl ClickProject {
    pub fn new(
        entry: impl Into<String>,
        modules: impl IntoIterator<Item = ClickModuleSource>,
    ) -> Self {
        Self {
            entry: entry.into(),
            modules: modules.into_iter().collect(),
            c_profile: None,
            c_source_containers: BTreeMap::new(),
            imported_c_sources: Default::default(),
            unit_projects: Default::default(),
            imported_captures: Default::default(),
        }
    }

    /// Supplies the C sources the imported modules verify. An imported
    /// contract applies to a definition in another file only if these show
    /// that it is the definition the contract was proved for.
    pub fn with_imported_c_sources(
        mut self,
        sources: impl IntoIterator<Item = (String, String)>,
    ) -> Self {
        self.imported_c_sources = std::sync::Arc::new(sources.into_iter().collect());
        self
    }

    /// Supplies the project file whose units compile each module's sources.
    pub(crate) fn with_unit_projects(mut self, projects: BTreeMap<String, String>) -> Self {
        self.unit_projects = std::sync::Arc::new(projects);
        self
    }

    /// Supplies the captures of the sources each imported module verifies in
    /// project units, or why they cannot be read.
    pub fn with_imported_captures(
        mut self,
        captures: impl IntoIterator<Item = (String, Result<crate::project::UnitSelection, String>)>,
    ) -> Self {
        self.imported_captures = modules::ImportedCaptures::new(captures);
        self
    }

    /// Records that the C bundle source `path` is a block of a larger file,
    /// such as a ```c fence of an mdtest. Locations in that source are then
    /// reported as lines of the container. This changes diagnostics only.
    pub fn with_c_source_container(
        mut self,
        path: impl Into<String>,
        container: crate::source::SourceContainer,
    ) -> Self {
        self.c_source_containers.insert(path.into(), container);
        self
    }

    pub fn c_source_containers(&self) -> &BTreeMap<String, crate::source::SourceContainer> {
        &self.c_source_containers
    }

    pub fn with_c_profile(mut self, profile: CProjectProfile) -> Self {
        self.c_profile = Some(profile);
        self
    }

    pub fn c_profile(&self) -> Option<&CProjectProfile> {
        self.c_profile.as_ref()
    }

    pub fn entry(&self) -> &str {
        &self.entry
    }

    pub fn modules(&self) -> &[ClickModuleSource] {
        &self.modules
    }

    pub fn entry_source(&self) -> Option<&str> {
        self.modules
            .iter()
            .find(|module| module.identity == self.entry)
            .map(|module| module.source.as_str())
    }

    /// Places the entry module after `line_offset` lines of its file, as the
    /// ```click block of an mdtest. This changes diagnostics only.
    pub fn with_entry_line_offset(mut self, line_offset: usize) -> Self {
        if let Some(entry) = self
            .modules
            .iter_mut()
            .find(|module| module.identity == self.entry)
        {
            entry.line_offset = line_offset;
        }
        self
    }

    /// Returns the same loaded graph with only the entry module text replaced.
    /// Rewrite tools use this to re-check an expansion against unchanged imports.
    pub fn with_entry_source(&self, source: impl Into<String>) -> Self {
        let source = source.into();
        let mut rewritten = self.clone();
        if let Some(entry) = rewritten
            .modules
            .iter_mut()
            .find(|module| module.identity == rewritten.entry)
        {
            entry.source = source;
            entry.directives = Default::default();
        }
        rewritten
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AlgebraicTypeDefinition {
    name: String,
    type_parameters: Vec<String>,
    variants: Vec<AlgebraicVariantDefinition>,
    /// A Click library primitive type, `type Vec<T>;`: no constructors, no
    /// `match` and no induction. The kernel reads each instance as a distinct
    /// rigid type, so nothing follows from its having no written variants.
    primitive: bool,
    /// For a C or Rust struct's value type, its field names, for printing a
    /// value back (`struct_values`).
    struct_value: Option<struct_values::StructValue>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AlgebraicVariantDefinition {
    name: String,
    fields: Vec<AlgebraicFieldType>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AlgebraicFieldType {
    Parameter(String),
    Integer,
    /// A C value type, including a declarator over a type parameter.
    /// `object_class` is the class of the object a pointer field designates
    /// (`design/effective-types.md`), from the declared pointee exactly as a
    /// pointer parameter's declaration gives it. A symbolic value of the
    /// field carries it, so a pointer read from a model keeps its
    /// strict-aliasing and loop object-class checks.
    C {
        interface_type: InterfaceType,
        object_class: Option<crate::kernel::effective_type::CAccessClass>,
    },
    Algebraic {
        name: String,
        arguments: Vec<AlgebraicFieldType>,
    },
}

impl AlgebraicFieldType {
    /// How this field's type reads in a diagnostic about a match-arm binding.
    pub fn describe(&self) -> String {
        match self {
            Self::Parameter(name) => name.clone(),
            Self::Integer => "Integer".to_string(),
            Self::C { interface_type, .. } => describe_interface_type(*interface_type),
            Self::Algebraic { name, .. } => name.clone(),
        }
    }
}

/// A value type in the Click specification language. C types are one family
/// of Click types; specification-only algebraic datatypes are another.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum ClickType {
    /// A specification-only resource descriptor; it carries no ownership.
    Resource,
    /// A declaration-scoped type parameter. Generic logical declarations are
    /// instantiated to concrete types at applications, or rigid arbitrary
    /// types when checking theorem declarations, before crossing into Kernel Click.
    Parameter(String),
    Program(InterfaceType),
    /// An exact, specification-only signed integer with no C representation.
    Integer,
    /// A specification proposition, distinct from a C Bool value.
    Proposition,
    Algebraic(AlgebraicTypeApplication),
    /// A pure specification function; never a C function pointer.
    Function {
        parameters: Vec<ClickType>,
        result: Box<ClickType>,
    },
}

impl ClickType {
    fn type_value() -> Self {
        Self::Algebraic(AlgebraicTypeApplication::concrete("type"))
    }

    pub fn interface_type(&self) -> Option<InterfaceType> {
        match self {
            Self::Resource => None,
            Self::Parameter(_) => None,
            Self::Program(interface_type) => Some(*interface_type),
            Self::Integer | Self::Proposition => None,
            Self::Algebraic(_) | Self::Function { .. } => None,
        }
    }
}

/// Whether a C value of type `name` is a spec value: a Rust enum's, or a
/// library primitive type's, a Rust `Vec<u32>`, rather than an abstract
/// type parameter's.
pub(in crate::surface) fn holds_spec_value(name: crate::kernel::TypeParameterName) -> bool {
    name.is_enum() || name.primitive_instance().is_some()
}

/// A program `T` has a rigid algebraic sort. Its occurrences in a program
/// constructor such as `Some(x)` still have the program value representation,
/// both under a quantifier and after a proof opens it.
fn program_parameter_variable(
    algebraic_type: crate::kernel::AlgebraicType,
    variable: crate::kernel::Variable,
) -> ProgramValue {
    ProgramValue::Parameter(Box::new(crate::kernel::AlgebraicTerm {
        algebraic_type,
        node: crate::kernel::AlgebraicTermNode::Variable(variable),
    }))
}

impl AlgebraicTypeApplication {
    pub(crate) fn concrete(name: impl Into<String>) -> Self {
        Self {
            rigid: false,
            name: name.into(),
            arguments: Vec::new(),
        }
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn arguments(&self) -> &[ClickType] {
        &self.arguments
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct AlgebraicTypeApplication {
    /// Internal rigid type parameter, never a datatype with zero constructors.
    rigid: bool,
    name: String,
    arguments: Vec<ClickType>,
}

impl AlgebraicTypeApplication {
    /// The `spec enum` a C value of `interface_type` holds, when it holds a Rust
    /// enum's: an enum parameter or result is that enum's value.
    pub(in crate::surface) fn of_enum_interface_type(
        interface_type: InterfaceType,
    ) -> Option<Self> {
        // A Rust `Vec<u32>` is the library's primitive `Vec<uint32>`.
        if let Some(ClickType::Algebraic(application)) =
            generics::primitive_instance_value_type(&ClickType::Program(interface_type))
        {
            return Some(application);
        }
        match interface_type {
            InterfaceType::Parameter(enum_type) if enum_type.is_enum() => Some(Self {
                rigid: false,
                name: enum_type.name().to_string(),
                arguments: enum_type
                    .algebraic_type()
                    .arguments()
                    .iter()
                    .map(generics::click_type_from_algebraic_value_type)
                    .collect(),
            }),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct AlgebraicMatchArm {
    type_name: String,
    variant: String,
    bindings: Vec<SurfaceBinder>,
    body: SyntaxTerm,
}

/// Each binder has one slot per distinct requirement, including its
/// declared parents. Evidence never participates in type identity.
type TypeBound = BTreeSet<String>;

type TypeBounds = BTreeMap<String, TypeBound>;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PredicateDefinition {
    name: String,
    type_bounds: TypeBounds,
    type_parameters: Vec<String>,
    parameters: Vec<FunctionParameter>,
    body: SyntaxProposition,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClickFunctionDefinition {
    name: String,
    type_bounds: TypeBounds,
    type_parameters: Vec<String>,
    parameters: Vec<FunctionParameter>,
    return_type: ClickType,
    /// The class of the object a returned pointer designates, from the
    /// declared return type as a C function's declaration gives it
    /// (`design/effective-types.md`).
    return_object_class: Option<crate::kernel::effective_type::CAccessClass>,
    decreases: Option<SyntaxTerm>,
    /// `None` for a library primitive operation, `function len<T>(v:
    /// Vec<T>) -> uint64;`: an uninterpreted function, known only through
    /// the library's axioms. Only library modules declare one.
    body: Option<SyntaxTerm>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceDefinition {
    name: String,
    parameters: Vec<FunctionParameter>,
    /// Named resource references; declaration alone does not grant ownership.
    resource_parameters: Vec<ResourceClause>,
    composite_body: Option<CompositeResourceBody>,
    field_schema: Option<crate::kernel::ResourceFieldSchema>,
    /// Declared `authorized resource`: the family takes part in population
    /// accounting, so `authority(...)` and `count(...)` may name it.
    authorized: bool,
    /// An `abstract resource` that declares fields: its instances carry
    /// fields, but it has no body, so no proof folds, unfolds, or observes
    /// one. Only a trusted contract produces or consumes an instance.
    sealed: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompositeResourceBody {
    children: Vec<ResourceChildBody>,
    fields: Vec<ResourceFieldDefinition>,
    matched: Option<ResourceMatchBody>,
    condition: Option<SyntaxProposition>,
    contains: Vec<ResourceClause>,
    facts: Vec<SyntaxProposition>,
    /// Existential witnesses (`let next: struct node* where P;`). The
    /// `where` proposition is also one of `facts`; the witness name is in
    /// scope for every later clause of the body.
    witnesses: Vec<ResourceWitness>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceChildBody {
    name: String,
    /// The child's own declared resource. It is the parent's definition for a
    /// directly recursive child and another declared resource otherwise; its
    /// parameters and fields are what the child's arguments and field
    /// equations are checked against.
    resource: String,
    identity: crate::kernel::InstanceId,
    arguments: Vec<SyntaxTerm>,
    field_bindings: Vec<crate::kernel::ResourceChildField>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceMatchBody {
    field: String,
    arms: Vec<ResourceMatchArm>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceMatchArm {
    type_name: String,
    variant: String,
    bindings: Vec<String>,
    body: CompositeResourceBody,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceFieldDefinition {
    name: String,
    click_type: ClickType,
}

impl ResourceFieldDefinition {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn click_type(&self) -> &ClickType {
        &self.click_type
    }
}

/// A pointer the body of a composite resource asserts to exist.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceWitness {
    name: String,
    interface_type: InterfaceType,
}

impl ResourceWitness {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn interface_type(&self) -> InterfaceType {
        self.interface_type
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TheoremKind {
    Proved,
    /// A conditional schema. Every concrete instance must supply a proof.
    BoundLaw,
    /// A built-in axiom about the library's primitive operations.
    Axiom,
    /// A claim published by a library for its callers to assume.
    InterfaceExport,
}

#[derive(Debug, Eq, PartialEq)]
pub struct TheoremDefinition {
    kind: TheoremKind,
    /// `T*` supplies a declared element type, not original-object provenance.
    generic_pointer_parameters: BTreeSet<String>,
    /// Where the parser read this theorem's clauses.
    body: parser::DeclarationBody,
    name: String,
    type_bounds: TypeBounds,
    type_parameters: Vec<String>,
    parameters: Vec<FunctionParameter>,
    executes: Option<TheoremExecution>,
    requires: Vec<Requirement>,
    ensures: Vec<EnsureClause>,
    /// For each entry of `ensures`, the written clause it came from. Empty
    /// when the theorem was built without a source.
    ensure_source_clauses: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoremExecution {
    callback: String,
    parameters: Vec<FunctionParameter>,
    /// The conclusion's `as { parameter: name }` map, in the target contract's
    /// declaration order: one introduced instance name per target proof
    /// parameter. The target's own parameter spelling never enters the proof
    /// block, so this is the only way an instance is named there.
    target_instances: Vec<(String, String)>,
}

/// A named behavioral interface for a function pointer. The embedded block
/// deliberately reuses ordinary C-function contract syntax; unlike a
/// `FunctionBlock`, it is not attached to a C definition and carries no proof.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractDefinition {
    proof_parameters: Option<Vec<ResourceClause>>,
    /// Value parameters, `let amount: int32;`, in declaration order. They are
    /// the last parameters of the block's signature and are not part of the
    /// function type the contract applies to.
    value_parameters: Vec<String>,
    function_block: FunctionBlock,
}

/// A user-defined tactic: a contract over the proof state, with no C body.
///
/// Its clauses are a function contract's (`consumes`, `produces`, `owns`,
/// `views`, `requires`, `ensures`, `decreases`), and its `by` block proves
/// them once at a fixed execution point. An application is one simple step
/// that consumes and produces resource instances and adds the `ensures`
/// facts, leaving memory and C state unchanged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TacticDefinition {
    function_block: FunctionBlock,
}

impl TacticDefinition {
    pub(in crate::surface) fn new(function_block: FunctionBlock) -> Self {
        Self { function_block }
    }

    pub fn name(&self) -> &str {
        self.function_block.signature().name()
    }

    /// The tactic's contract and proof, in the shape of a function block
    /// whose signature returns `void`.
    pub fn function_block(&self) -> &FunctionBlock {
        &self.function_block
    }

    pub(in crate::surface) fn function_block_mut(&mut self) -> &mut FunctionBlock {
        &mut self.function_block
    }
}

/// `step(Contract)`, or `step(Contract, { handle: instance, ... })` for a
/// contract whose body declares resource handles. Entries keep the order
/// written; the checker matches them to the contract's handles by name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractApplication {
    name: String,
    arguments: Vec<ContractResourceArgument>,
}

/// One `handle: instance` entry of a named-contract application.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractResourceArgument {
    /// The contract's handle name, written on the left of the entry.
    handle: String,
    /// The caller's instance name.
    name: String,
    resource_name: String,
    identity: InstanceId,
}

/// One entry of a call step's binder map: a binder the callee declared, and
/// the caller instance it is bound to. The `produces` form reuses the same
/// shape, with `instance` the name introduced by `let`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallBinderBinding {
    /// The callee's binder name, written on the left of the map entry.
    binder: String,
    /// The binder number the callee's own contract gave that binder.
    binder_identity: crate::kernel::ResourceBinder,
    /// The caller's resource name.
    instance: String,
    /// The binder number of the caller's resource; the callee's clause for
    /// `binder` says whether it names an instance or a mutex authority.
    identity: crate::kernel::ResourceBinder,
    /// The resource a produced instance is, from the callee's contract;
    /// `None` for an instance the caller supplies.
    family: Option<String>,
}

impl CallBinderBinding {
    pub fn binder(&self) -> &str {
        &self.binder
    }

    pub fn instance(&self) -> &str {
        &self.instance
    }

    pub(crate) fn binder_identity(&self) -> crate::kernel::ResourceBinder {
        self.binder_identity
    }

    pub(crate) fn identity(&self) -> crate::kernel::ResourceBinder {
        self.identity
    }

    pub(crate) fn resolve_identity(
        &self,
        state: &ExecutionState,
    ) -> Option<crate::kernel::ResourceBinder> {
        let Some((_, path)) = self.instance.split_once('.') else {
            return Some(self.identity);
        };
        let path = path.split('.').map(str::to_owned).collect::<Vec<_>>();
        state
            .resource_instance_at_path(self.identity.instance()?, &path)
            .map(|instance| crate::kernel::ResourceBinder::Instance(instance.identity()))
    }

    pub(crate) fn family(&self) -> Option<&str> {
        self.family.as_deref()
    }
}

/// One checked C call with every interface instance binder bound explicitly.
/// `step(callee, { ... })` names an ordinary callee, whose arguments are the
/// frontier call's; `step(Contract, { ... })` selects a named interface for
/// the current call. A user tactic application, `name(args, { ... })`,
/// shares the shape with its written arguments. Produced
/// instances and the C value are named explicitly by
/// `let { result: value, binder: resource, ... } = step(...)`.
/// The pattern only selects names for outputs of the checked transition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallBinderTransport {
    callee: String,
    /// The source spelling of a qualified callee, for diagnostics and replay.
    source_callee: Option<String>,
    /// The written source region when the proof steps a reference binding.
    source_binding: Option<CodeRegionRef>,
    /// Select this named interface at the current C call; arguments come from C.
    named_contract: bool,
    /// `step(callee, { ... })`: the step names its C function, and the call's
    /// arguments are the call at the frontier, which must call `callee`.
    frontier: bool,
    arguments: Vec<SyntaxTerm>,
    binders: Vec<CallBinderBinding>,
    produced: Vec<CallBinderBinding>,
    /// Runtime binders that name a resource type, with the type written.
    type_arguments: Vec<(String, Variable, ResourceClause)>,
    /// The values the call map gives the callee's `let` value parameters,
    /// `{ n: k }`, each with the parameter it names.
    value_arguments: Vec<(String, SyntaxTerm)>,
    result: Option<String>,
}

impl CallBinderTransport {
    pub fn callee(&self) -> &str {
        &self.callee
    }

    pub fn is_named_contract(&self) -> bool {
        self.named_contract
    }

    /// Whether the step takes its call's arguments from the frontier call,
    /// `step(callee, { ... })`.
    pub fn is_frontier(&self) -> bool {
        self.frontier
    }

    pub fn type_arguments(&self) -> &[(String, Variable, ResourceClause)] {
        &self.type_arguments
    }

    /// The transport with each written resource type replaced by `map`'s
    /// result, as declaration expansion resolves resource clauses.
    pub(crate) fn try_map_type_arguments(
        mut self,
        mut map: impl FnMut(ResourceClause) -> Result<ResourceClause, ClickError>,
    ) -> Result<Self, ClickError> {
        self.type_arguments = self
            .type_arguments
            .into_iter()
            .map(|(name, identity, resource)| Ok((name, identity, map(resource)?)))
            .collect::<Result<_, ClickError>>()?;
        Ok(self)
    }

    pub fn value_arguments(&self) -> &[(String, SyntaxTerm)] {
        &self.value_arguments
    }

    /// `binder: instance` and `binder: Type(args)` entries in written order
    /// of kind: instances first, then resource types.
    fn map_entries(&self) -> Vec<String> {
        self.binders
            .iter()
            .map(|binding| format!("{}: {}", binding.binder, binding.instance))
            .chain(self.type_arguments.iter().map(|(name, _, resource)| {
                format!("{name}: {}", printing::format_resource_call(resource))
            }))
            .chain(self.value_arguments.iter().map(|(name, value)| {
                format!(
                    "{name}: {}",
                    diagnostics::describe_contract_expression(value)
                )
            }))
            .collect()
    }

    pub fn arguments(&self) -> &[SyntaxTerm] {
        &self.arguments
    }

    pub fn binders(&self) -> &[CallBinderBinding] {
        &self.binders
    }

    pub fn produced(&self) -> &[CallBinderBinding] {
        &self.produced
    }

    /// The proof-local name this step gives the call's C value, independently
    /// of its produced resource instances.
    pub fn result(&self) -> Option<&str> {
        self.result.as_deref()
    }
}

impl CallBinderTransport {
    /// The transport spelled as a tactic application: `name(args)`, then the
    /// binder map when there is one, after a `let` output pattern when the
    /// tactic produces instances.
    pub fn tactic_spelling(&self) -> String {
        let mut spelling = String::new();
        if !self.produced.is_empty() {
            spelling.push_str("let { ");
            for (index, produced) in self.produced.iter().enumerate() {
                if index != 0 {
                    spelling.push_str(", ");
                }
                spelling.push_str(&format!("{}: {}", produced.binder, produced.instance));
            }
            spelling.push_str(" } = ");
        }
        spelling.push_str(&self.callee);
        spelling.push('(');
        for (index, argument) in self.arguments.iter().enumerate() {
            if index != 0 {
                spelling.push_str(", ");
            }
            spelling.push_str(&diagnostics::describe_contract_expression(argument));
        }
        let entries = self.map_entries();
        if !entries.is_empty() {
            if !self.arguments.is_empty() {
                spelling.push_str(", ");
            }
            spelling.push_str(&format!("{{ {} }}", entries.join(", ")));
        }
        spelling.push(')');
        spelling
    }
}

impl std::fmt::Display for CallBinderTransport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if !self.produced.is_empty() || self.result.is_some() {
            write!(f, "let {{ ")?;
            if let Some(result) = &self.result {
                write!(f, "result: {result}")?;
            }
            for (index, produced) in self.produced.iter().enumerate() {
                if index != 0 || self.result.is_some() {
                    write!(f, ", ")?;
                }
                write!(f, "{}: {}", produced.binder, produced.instance)?;
            }
            write!(f, " }} = ")?;
        }
        if self.named_contract || self.frontier {
            let target = self
                .source_binding
                .as_ref()
                .map(diagnostics::describe_code_region_ref);
            let callee = target
                .as_deref()
                .or(self.source_callee.as_deref())
                .unwrap_or(&self.callee);
            let entries = self.map_entries();
            return if entries.is_empty() {
                write!(f, "step({})", callee)
            } else {
                write!(f, "step({}, {{ {} }})", callee, entries.join(", "))
            };
        }
        write!(f, "step({}(", self.callee)?;
        for (index, argument) in self.arguments.iter().enumerate() {
            if index != 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", diagnostics::describe_contract_expression(argument))?;
        }
        write!(f, ")")?;
        // An application with written arguments retains its legacy form.
        let entries = self.map_entries();
        if entries.is_empty() {
            write!(f, ", {{}}")?;
        } else {
            write!(f, ", {{ {} }}", entries.join(", "))?;
        }
        write!(f, ")")
    }
}

impl From<String> for ContractApplication {
    fn from(name: String) -> Self {
        Self {
            name,
            arguments: Vec::new(),
        }
    }
}

impl From<&str> for ContractApplication {
    fn from(name: &str) -> Self {
        name.to_string().into()
    }
}

impl std::fmt::Display for ContractApplication {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.name)?;
        if !self.arguments.is_empty() {
            write!(f, ", {{ ")?;
            for (index, argument) in self.arguments.iter().enumerate() {
                if index != 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{}: {}", argument.handle, argument.name)?;
            }
            write!(f, " }}")?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ClickFunctionType {
    value_parameter: bool,
    type_bounds: TypeBounds,
    type_parameters: Vec<String>,
    parameters: Vec<ClickFunctionParameterType>,
    return_type: ClickType,
}

/// Type-checking a call only needs the type at each parameter position.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ClickFunctionParameterType {
    click_type: ClickType,
}

impl ClickFunctionParameterType {
    fn click_type(&self) -> &ClickType {
        &self.click_type
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionBlock {
    /// Input-dependent resource types that remain abstract at declaration.
    dependent_transfers: Vec<crate::kernel::DependentTransfer>,
    /// Where the parser read this block's clauses.
    body: parser::DeclarationBody,
    /// C objects visible in this declaration, supplied by the source frontend.
    program_object_names: std::sync::Arc<BTreeSet<String>>,
    /// The block-scope locals among those objects, which exist only while
    /// the body runs.
    local_object_names: std::sync::Arc<BTreeSet<String>>,
    signature: FunctionSignature,
    external: bool,
    /// Internal source grouping for an `executes` theorem's call and return.
    /// The kernel still checks the complete ordinary statement sequence.
    one_call_proof: bool,
    /// This block is a user-defined tactic's contract, certified as a
    /// procedure whose body runs no code. Its write frame is empty: the
    /// procedure writes nothing, so an application leaves memory unchanged.
    tactic_procedure: bool,
    requires: Vec<Requirement>,
    /// Unambiguous written calls naming unnamed inputs at function entry.
    unnamed_entry_resource_calls:
        Option<std::sync::Arc<BTreeMap<crate::kernel::InstanceId, String>>>,
    /// For each entry of `requires`, the 0-based index of the clause the
    /// author wrote it in. An aggregate clause (an embedded struct field)
    /// is flattened into one requirement per segment while parsing; this is
    /// what lets a diagnostic number clauses the way the source does.
    /// Empty when the block was built without a source (tests), in which
    /// case each requirement counts as its own clause.
    requirement_source_clauses: Vec<usize>,
    /// Source clauses that transfer a resource intact. Indices precede
    /// expansion, as for the diagnostic positions.
    moves_in: BTreeSet<usize>,
    moves_out: BTreeMap<usize, crate::kernel::IntactTransfer>,
    /// Bounded read-only families, instantiated when the contract is called.
    iterated_views: Vec<IteratedView>,
    decreases: Option<FunctionDecrease>,
    /// The other members of this function's recursive C component, supplied
    /// by the source frontend; empty outside a component of two or more.
    recursion_peers: Vec<String>,
    structural_clauses: StructuralClauses,
    constructs: Vec<ResourceClause>,
    ensures: Vec<EnsureClause>,
    exceptional_ensures: Vec<EnsureClause>,
    /// The string literals the clauses name (`f.string_literal(0)`). A
    /// caller's entry views them, as it does the callee's own.
    named_string_literals: std::sync::Arc<BTreeSet<crate::kernel::StringLiteralId>>,
    /// As `requirement_source_clauses`, for `ensures`.
    ensure_source_clauses: Vec<usize>,
    /// Shared: every frontier `loop` binds its clause into a copy of this
    /// block, and the grouped proof is the whole claim's script.
    grouped_proof: Option<std::sync::Arc<SourceProof>>,
    /// The struct each opaque `void *` parameter is cast to in this block's
    /// clauses and proof, by parameter name. A block casts a parameter to at
    /// most one struct; proof synthesis reads memory through the parameter
    /// with that layout, as it does for a declared struct-pointer parameter.
    parameter_struct_casts: BTreeMap<String, String>,
    /// The scalar fields of each struct parameter's layout, and of each
    /// local struct pointer's, by name. Printing only: `click expand` writes a read at a field's
    /// offset as the field place.
    parameter_field_places: BTreeMap<crate::kernel::BindingName, Vec<FieldPlace>>,
    /// The scalar fields of each struct those places point to, by struct
    /// name, transitively. Printing only, as above.
    pointee_field_places: BTreeMap<String, Vec<FieldPlace>>,
    /// How many of the signature's parameters, at its end, are the value
    /// parameters its `let n: type;` declarations introduce. They are not C
    /// parameters: a call supplies them from the instance a clause selects
    /// or the call map names, and the body is proved for every value.
    witness_count: usize,
    /// The block's `allocates(result, n)`: the returned allocation is one
    /// the call creates, a block no earlier pointer reaches.
    allocates_result: bool,
}

/// Turns the source clause of each flattened clause into its position among
/// the distinct source clauses, with their count. A clause with no recorded
/// source counts as its own clause.
fn source_positions(sources: impl Iterator<Item = Option<usize>>) -> Vec<(usize, usize)> {
    let sources = sources.collect::<Vec<_>>();
    let mut ordinals = Vec::with_capacity(sources.len());
    let mut distinct: Vec<usize> = Vec::new();
    for (flattened, source) in sources.iter().enumerate() {
        let key = source.unwrap_or(usize::MAX - flattened);
        let ordinal = match distinct.iter().position(|seen| *seen == key) {
            Some(ordinal) => ordinal,
            None => {
                distinct.push(key);
                distinct.len() - 1
            }
        };
        ordinals.push(ordinal);
    }
    let count = distinct.len();
    ordinals
        .into_iter()
        .map(|ordinal| (ordinal, count))
        .collect()
}

/// A C function's `decreases` measure.
///
/// Decision D6: the clause is one expression, and functions and resources
/// share one namespace, so the parser cannot tell which kind of measure it
/// read. It stores [`FunctionDecrease::Unresolved`], and declared-resource
/// expansion — the pass that knows every declared resource and every contract
/// binder — classifies it into one of the resolved forms below.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FunctionDecrease {
    /// The parsed expression, before resolution decides what it names.
    Unresolved(SyntaxTerm),
    Numeric(SyntaxTerm),
    /// A tuple of numeric components, `decreases (m, n);`, ranked
    /// lexicographically as a loop's tuple is.
    Lexicographic(Vec<SyntaxTerm>),
    Resource(ResourceClause),
    /// A contract resource binder named without arguments, as in
    /// `owns t: tree_at(root); decreases t;`.
    Binder(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionSignature {
    return_type: InterfaceType,
    /// Declared nominal type of a pointer result, independent of its C carrier.
    return_pointee_constant: bool,
    return_reference: bool,
    name: String,
    /// Translation unit selected by a file-qualified C contract head.
    c_source: Option<String>,
    /// The sidecar an imported contract was written in, which proved it for
    /// the definitions in the C sources that sidecar verifies.
    origin: Option<std::sync::Arc<modules::ContractOrigin>>,
    parameters: Vec<FunctionParameter>,
    /// The payload type of the function's declared exceptional outcome.
    /// This surface slice currently accepts only `throws int32`.
    exceptional_type: Option<InterfaceType>,
    /// Whether the signature declares `diverges`: the function may not
    /// return. Termination is opt-in today, so the marker changes no
    /// judgment; it withholds the whole-function termination evidence a
    /// `decreases` clause would otherwise request.
    diverges: bool,
    /// Byte spans declared by sized array parameter spellings
    /// (`int32 p[2]`), used to certify requirement side-obligations.
    declared_loadable_bytes: Vec<(String, u32)>,
    /// How a diagnostic spells this function's places, from how its
    /// signature is written.
    rust_spelling: RustSignatureSpelling,
}

/// Source names of imported applications, indexed once for the sidecar.
/// For example, the size term for `Option<uint32>` names `Option<u32>` in Rust.
type RustLayoutNames = std::sync::Arc<BTreeMap<&'static str, String>>;

/// Presentation details for a Rust sidecar. The declared types themselves
/// distinguish slices from thin pointers, independently of the spelling.
#[derive(Clone, Debug, Default)]
pub(crate) struct RustSignatureSpelling {
    rust: bool,
    loop_iterators: std::sync::Arc<[Option<crate::languages::interface::RustLoopIterator>]>,
    /// Rust ownership information used when printing an equality.
    declared_values: std::sync::Arc<BTreeMap<String, parser::DeclaredRustType>>,
    layout_names: RustLayoutNames,
}

impl RustSignatureSpelling {
    pub(in crate::surface) fn rust(
        declared_values: BTreeMap<String, parser::DeclaredRustType>,
        layout_names: RustLayoutNames,
    ) -> Self {
        Self {
            rust: true,
            declared_values: declared_values.into(),
            layout_names,
            ..Self::default()
        }
    }
}

impl PartialEq for RustSignatureSpelling {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for RustSignatureSpelling {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionParameter {
    click_type: ClickType,
    name: String,
    constant: bool,
    pointee_constant: bool,
    /// Whether the source declares the parameter as a reference. Its name
    /// then denotes the referent; `click_type` is the pointer that carries it.
    reference: bool,
}

/// A scalar field or a complete array of scalars. Its declared type also
/// determines the width and bound at each subscript of an element read.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct FieldPlace {
    name: String,
    offset_bytes: u32,
    value_type: ProgramType,
    pointee_constant: bool,
}

/// The fields of `layout` a typed read can name: its scalar fields, and
/// those of a struct nested in it, `inner.x`, at their offset from the
/// start of `layout`, and its arrays of scalars, each one place whose
/// elements a read names by index. A union is not one place and is left out.
pub(in crate::surface) fn scalar_field_places(
    layout: &crate::languages::interface::RecordLayout,
    layouts: &impl syntax::StructLayouts,
) -> Vec<FieldPlace> {
    // Each nested struct is entered once per field that holds it, so the
    // places are as many as the scalar members the layout has. A struct
    // cannot contain itself by value; the depth bound is for a malformed
    // layout map and never for a real one.
    fn collect(
        layout: &crate::languages::interface::RecordLayout,
        layouts: &impl syntax::StructLayouts,
        prefix: &str,
        base: u32,
        depth: usize,
        places: &mut Vec<FieldPlace>,
    ) {
        for (name, field) in layout.fields() {
            if field.interface_type().union_name().is_some() || field.is_long_double() {
                continue;
            }
            // A symbolic layout's fields are at `offsetof` terms, which
            // these byte places do not hold.
            let Some(field_offset) = field.offset().bytes() else {
                continue;
            };
            let name = format!("{prefix}{name}");
            let offset_bytes = base + field_offset;
            let value_type = field.interface_type().to_kernel_type();
            if let Some(leaf) = value_type.array_leaf_type() {
                if leaf.byte_width() != 0 && !leaf.is_aggregate() {
                    places.push(FieldPlace {
                        name,
                        offset_bytes,
                        value_type,
                        pointee_constant: field.pointee_is_constant(),
                    });
                }
                continue;
            }
            match field.struct_name() {
                Some(nested) if !field.interface_type().is_thin_pointer() => {
                    if let Some(nested) = layouts.struct_layout(nested)
                        && depth < 8
                    {
                        collect(
                            nested,
                            layouts,
                            &format!("{name}."),
                            offset_bytes,
                            depth + 1,
                            places,
                        );
                    }
                }
                _ => places.push(FieldPlace {
                    name,
                    offset_bytes,
                    value_type,
                    pointee_constant: field.pointee_is_constant(),
                }),
            }
        }
    }
    let mut places = Vec::new();
    collect(layout, layouts, "", 0, 0, &mut places);
    places
}

/// The field places of every struct a pointer field of `places` reaches,
/// transitively, by struct name: what a read through a loaded pointer,
/// `p->next->second`, can name. Each struct is laid out once.
pub(in crate::surface) fn pointee_field_places<'a>(
    places: impl IntoIterator<Item = &'a Vec<FieldPlace>>,
    layouts: &impl syntax::StructLayouts,
) -> BTreeMap<String, Vec<FieldPlace>> {
    let mut reached = BTreeMap::new();
    let mut pending = places
        .into_iter()
        .flatten()
        .filter_map(|place| place.value_type.pointee()?.struct_name().map(str::to_owned))
        .collect::<Vec<_>>();
    while let Some(name) = pending.pop() {
        if reached.contains_key(&name) {
            continue;
        }
        let Some(layout) = layouts.struct_layout(&name) else {
            continue;
        };
        let fields = scalar_field_places(layout, layouts);
        pending.extend(
            fields
                .iter()
                .filter_map(|place| place.value_type.pointee()?.struct_name().map(str::to_owned)),
        );
        reached.insert(name, fields);
    }
    reached
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Requirement {
    LoadableSegment { segment: ContractSegment },
    Resource(ResourceClause),
    Proposition(SyntaxProposition),
}

/// An implementation obligation whose source is an interface or a model
/// member's definition. The implementation's covering proof proves it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) enum RefinementClaimOrigin {
    Interface {
        method: String,
        name: Option<String>,
        position: Option<SourcePosition>,
    },
    Preserves {
        member: String,
        position: SourcePosition,
    },
}

impl RefinementClaimOrigin {
    pub(in crate::surface) fn describe(&self) -> String {
        match self {
            Self::Interface {
                method,
                name,
                position,
            } => {
                let method = crate::languages::display_source_names(method);
                let mut description = match name {
                    Some(name) => format!("inherited clause `{name}` from `{method}`"),
                    None => format!("inherited ensures clause from `{method}`"),
                };
                if let Some(position) = position {
                    description.push_str(&format!(" at {position}"));
                }
                description
            }
            Self::Preserves { member, position } => {
                format!("shared receiver must preserve `{member}` (defined at {position})")
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnsureClause {
    refinement: Option<std::sync::Arc<RefinementClaimOrigin>>,
    /// Value aliases visible where this claim and its proof were written.
    proof_bindings: Vec<(String, Option<ClickType>, SyntaxTerm)>,
    /// The proposition as its proof reads it: each value alias in
    /// `proof_bindings` left as its name, which the proof binds, where
    /// `ensure` reads the alias through its `let`. `None` when the clause
    /// has no value alias.
    proof_goal: Option<SyntaxProposition>,
    name: Option<String>,
    ensure: Ensure,
    proof: SourceProof,
    /// A resource ensure desugared from `owns`: the function returns what it
    /// was lent, so the clause is evaluated at entry, not at exit.
    borrowed: bool,
    /// Source requirement index (before aggregate expansion) selected by `from`.
    view_source: Option<crate::kernel::ResourceViewSource>,
    /// A resource ensure nested in a contract `if`. The condition is a
    /// pre-state proposition; the clause is present in the post-state only
    /// when that proposition is established at the call boundary.
    condition: Option<SyntaxProposition>,
}

/// A loop or function region's clause. Its contents are shared by its
/// copies: a proof binds every earlier loop's clause into the function block
/// at each `loop` tactic, and copying the clauses whole made each loop pay
/// for the loops before it. Writing a field of a shared clause copies it.
#[derive(Clone, Eq, PartialEq)]
pub struct StructuralClause(std::sync::Arc<StructuralClauseData>);

impl std::ops::Deref for StructuralClause {
    type Target = StructuralClauseData;

    fn deref(&self) -> &StructuralClauseData {
        &self.0
    }
}

impl std::ops::DerefMut for StructuralClause {
    fn deref_mut(&mut self) -> &mut StructuralClauseData {
        std::sync::Arc::make_mut(&mut self.0)
    }
}

impl From<StructuralClauseData> for StructuralClause {
    fn from(data: StructuralClauseData) -> Self {
        Self(std::sync::Arc::new(data))
    }
}

impl std::fmt::Debug for StructuralClause {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let data = &self.0;
        formatter
            .debug_struct("StructuralClause")
            .field("region", &data.region)
            .field("label", &data.label)
            .field("decreases", &data.decreases)
            .field("diverges", &data.diverges)
            .field("items", &data.items)
            .field("scope", &data.scope)
            .field("resources", &data.resources)
            .field("initialize_proof", &data.initialize_proof)
            .field("preserve_proof", &data.preserve_proof)
            .field("otherwise_proof", &data.otherwise_proof)
            .field("ensuring", &data.ensuring)
            .finish()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructuralClauseData {
    region: CodeRegion,
    /// Proof-certificate routing for a checked source occurrence.
    source_occurrence: Option<usize>,
    label: Option<String>,
    decreases: Option<TerminationMeasure>,
    /// Whether the head declares `loop diverges`: this loop may not exit.
    /// It excludes a `decreases` clause and requires the enclosing function
    /// to be declared `diverges` too.
    diverges: bool,
    items: Vec<StructuralItem>,
    /// The proof locals in scope where a frontier loop clause was written: a
    /// proof `match` arm's bindings, `let { ... } = unfold(...)` names, call-result
    /// binders. The clause keeps its written spelling, which expansion
    /// prints; every lowering reads it through [`StructuralClause::resolved`].
    scope: BinderMap<SyntaxTerm>,
    /// Obtained algebraic witnesses have no program-expression spelling.
    /// Preserve their checked identities alongside the lexical names.
    algebraic_scope: PersistentBinderMap<SpecAlgebraicExpression>,
    /// Resource clauses declared beside the invariants. They give the region
    /// the write and read authority of a callee contract: the body executes
    /// owning exactly these resources, and the loop's write footprint is the
    /// memory they own.
    resources: Vec<ResourceClause>,
    initialize_proof: Option<SourceProof>,
    preserve_proof: Option<SourceProof>,
    otherwise_proof: Option<SourceProof>,
    ensuring: Option<Vec<ProofAssertion>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TerminationMeasure {
    components: Vec<SyntaxTerm>,
    /// The components as written, when resolving a loop clause's proof
    /// scope rewrote them. A proof-local name such as a `let { field: name }
    /// = unfold(...)` binder is replaced by the value it names, but the
    /// termination plan reads the written clause, so the loop head keeps the
    /// written spelling to name the component by.
    written: Option<Vec<Option<SyntaxTerm>>>,
}

impl TerminationMeasure {
    pub(crate) fn new(components: Vec<SyntaxTerm>) -> Self {
        Self {
            components,
            written: None,
        }
    }

    pub fn components(&self) -> &[SyntaxTerm] {
        &self.components
    }

    /// The written spelling of component `index` when resolving the proof
    /// scope changed it.
    pub(in crate::surface) fn rewritten_component_source(
        &self,
        index: usize,
    ) -> Option<&SyntaxTerm> {
        self.written.as_ref()?.get(index)?.as_ref()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum CodeRegion {
    Function,
    Loop(usize),
    Statement(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructuralItem {
    claim: SyntaxProposition,
    /// The label the invariant was written with, `invariant name: P;`.
    name: Option<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Ensure {
    Proposition(SyntaxProposition),
    Resource(ResourceClause),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum ResourceClause {
    /// A resource owned or viewed exactly when its contract condition holds.
    /// Initially exposed in loop contracts, using ordinary resource assertions.
    Conditional {
        condition: SyntaxProposition,
        resource: Box<ResourceClause>,
    },
    Named {
        binding: ResourceInstanceBinding,
        resource: Box<ResourceClause>,
    },
    ViewMemory(ContractSegment),
    OwnMemory(ContractSegment),
    /// A source-level aggregate place expanded into its typed leaf memory
    /// ranges. The kernel resource algebra remains a collection of ordinary
    /// typed memory facts; this node preserves the fact that one contract
    /// clause requested the complete aggregate.
    MemoryAggregate {
        access: ResourceAccessMode,
        segments: Vec<ContractSegment>,
    },
    Quantified {
        quantity: SyntaxTerm,
        resource: Box<ResourceClause>,
    },
    Declared {
        access: ResourceAccessMode,
        kind: ResourceKind,
        name: String,
        arguments: Vec<SyntaxTerm>,
        /// Checked field shape when this declaration is used as a resource type.
        /// This does not name an occurrence or provide any field observations.
        type_schema: Option<crate::kernel::ResourceFieldSchema>,
        /// Resource types passed as arguments, independently of named instances.
        resource_type_arguments: Vec<ResourceClause>,
        resource_arguments: Vec<ResourceInstanceBinding>,
        parameter_types: Vec<InterfaceType>,
    },
    /// `forall (k: int32) where lo <= k and k < hi { if g[k] == v { owns
    /// base[..]; } }` in a resource body: iterated guarded ownership. Only a
    /// resource body may contain one; see `lowering/iterated_lowering.rs`.
    Iterated(Box<IteratedResourceClause>),
}

struct AuthorityAnchor<'a> {
    clause: ResourceClause,
    schema: &'a crate::kernel::ResourceFieldSchema,
    population_arity: Option<usize>,
    source_argument: Option<&'a SyntaxTerm>,
}

impl<'a> AuthorityAnchor<'a> {
    fn new(types: &'a [ResourceClause]) -> Result<Self, ClickError> {
        let [protected] = types else {
            return Err(ClickError::new(
                "authority expects one checked resource type",
            ));
        };
        let ResourceClause::Declared {
            type_schema: Some(schema),
            arguments,
            ..
        } = protected
        else {
            return Err(ClickError::new(
                "authority requires a checked resource type",
            ));
        };
        let population_arity = (arguments.len() > 1).then_some(arguments.len());
        let mut clause = protected.clone();
        if population_arity.is_some()
            && let ResourceClause::Declared {
                arguments,
                parameter_types,
                ..
            } = &mut clause
        {
            arguments.truncate(1);
            parameter_types.truncate(1);
        }
        Ok(Self {
            clause,
            schema,
            population_arity,
            source_argument: arguments.first(),
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct IteratedView {
    index: String,
    lower: SyntaxTerm,
    upper: SyntaxTerm,
    element: ResourceClause,
}

/// A proof step on iterated guarded ownership.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IteratedTactic {
    Unfold(Box<IteratedTarget>),
    Fold(Box<IteratedTarget>),
}

/// An index or the whole (`[..]`) iterated clause of a resource. A saved
/// point selects the resource arguments only; guards use the current state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IteratedTarget {
    resource: ResourceClause,
    point: Option<ProgramPointSelector>,
    index: Option<SyntaxTerm>,
}

impl IteratedTactic {
    pub fn name(&self) -> &'static str {
        match self {
            Self::Unfold(_) => "unfold",
            Self::Fold(_) => "fold",
        }
    }
}

/// One iterated guarded-ownership clause as written. The shape the kernel
/// needs (index bounds, element stride and offsets, guard cell and value) is
/// derived from these by `crate::surface::lowering::iterated_clause_shape`,
/// which validation runs once per definition.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct IteratedResourceClause {
    /// The resource definition whose body declares the clause.
    pub(crate) owner: String,
    /// The index binder, as written.
    pub(crate) binder: SurfaceBinder,
    /// The `where` proposition bounding the index.
    pub(crate) range: SyntaxProposition,
    /// The optional `if` guard selecting which indices are held.
    pub(crate) guard: Option<SyntaxProposition>,
    /// The element range at index `binder`.
    pub(crate) element: ContractSegment,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct ResourceInstanceBinding {
    unnamed: bool,
    /// The spelling of a lexical binder or, for an unnamed instance, its
    /// resource application for presentation.
    name: String,
    /// What the binder names comes from its resource: an instance, or a
    /// mutex authority for a named mutex live, use or guard clause.
    identity: crate::kernel::ResourceBinder,
    children: Vec<String>,
    schema: Option<crate::kernel::ResourceFieldSchema>,
    fields: Option<crate::kernel::ResourceFieldValues>,
    /// Present only on an explicit proof-side resource construction.
    fold_fields: Option<Vec<(String, SyntaxTerm)>>,
    /// Explicit child slot, surface name, and instance identity. Shared to
    /// keep recursive tactic syntax small.
    child_bindings: Option<std::sync::Arc<[(String, String, crate::kernel::InstanceId)]>>,
    /// The instance a step that names its function produced. Its resource
    /// arguments are the values that call took, which the held instance
    /// records; the clause carries none, so it names the instance only by
    /// its binder.
    from_call: bool,
}

impl ResourceInstanceBinding {
    fn path_key(&self) -> Result<(crate::kernel::InstanceId, &[String]), ClickError> {
        Ok((self.instance()?, &self.children))
    }

    /// The instance this binding names. A binding of a named mutex live,
    /// use or guard authority names no instance, so a use that needs one
    /// (a field, a fold or unfold, a child, an instance argument) is refused.
    pub(crate) fn instance(&self) -> Result<crate::kernel::InstanceId, ClickError> {
        self.identity.instance().ok_or_else(|| {
            ClickError::new(format!(
                "`{}` names a mutex authority, not a resource instance",
                self.name
            ))
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct ResourceFieldAccess {
    owner: String,
    resource_name: String,
    identity: crate::kernel::InstanceRef,
    children: Vec<String>,
    field: String,
    field_index: usize,
    click_type: Option<ClickType>,
    /// Which names `owner` is read in.
    point_scope: PointScope,
}

/// The names a resource field's owner is read in.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum PointScope {
    /// Outside `at(point, ..)`: the lexical binding, `identity`.
    Lexical,
    /// Inside `at(point, ..)`, with an owner name bound here: the instance
    /// the name named in the proof scope at the point, if it named one
    /// there, else the lexical binding, `identity`.
    PointThenLexical,
    /// Inside `at(point, ..)`, with an owner name whose block had ended:
    /// only the names in scope at the point; `identity` is the parser's
    /// placeholder of the same resource.
    PointOnly,
    /// `shadowed(k, owner).field`: the instance value `owner` named before
    /// its `k`-th latest binding in the path's proof scope.
    Shadowed(u32),
}

impl ResourceFieldAccess {
    fn projected_name(&self) -> Option<String> {
        (!self.children.is_empty()
            || self.field_index == crate::kernel::ResourceFieldProjection::WITNESS)
            .then(|| self.field.clone())
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum ResourceSubject {
    /// The earlier descriptor in the proof scope. This conveys no ownership.
    Shadowed {
        depth: u32,
        name: String,
    },
    /// A resource descriptor evaluated in a recorded state.
    At {
        selector: ProgramPointSelector,
        resource: Box<ResourceSubject>,
    },
    Star(Box<ResourceSubject>, Box<ResourceSubject>),
    Emp,
    Instance {
        name: String,
        identity: crate::kernel::InstanceId,
        /// `at(point, name)`: the instance as it was held at that recorded
        /// state, for an instance the current state no longer holds.
        at: Option<ProgramPointSelector>,
    },
    Footprint(CodeRegionRef),
    /// `memory(R.parameter(name))`: the whole object the call at `R`
    /// receives as its by-value aggregate parameter `name`, from its
    /// allocation until the call returns.
    ParameterObject {
        region: CodeRegionRef,
        name: String,
    },
    Parameter {
        name: String,
        index: usize,
    },
    Captured {
        value: crate::kernel::Resource,
        source: Box<ResourceSubject>,
    },
    Memory(ContractSegment),
    /// A pointer range whose base or bounds may use proof expressions.
    SavedMemory {
        base: SyntaxTerm,
        start: SyntaxTerm,
        /// None names one cell at `start`, without computing `start + 1`.
        end: Option<SyntaxTerm>,
    },
    Declared {
        kind: ResourceKind,
        name: String,
        arguments: Vec<SyntaxTerm>,
        parameter_types: Vec<InterfaceType>,
        whole_iterated: bool,
    },
    /// `authority(R(anchor, _, ...))`: the population authority over a
    /// family scope, spelled and checked as the contract clause is.
    Authority(Box<ResourceClause>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ResourceAccessMode {
    Own,
    View,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ResourceKind {
    Composite,
    Token,
}

#[derive(Debug, Eq, PartialEq, Hash)]
pub enum SyntaxProposition {
    /// Assert a proposition-valued expression, such as a lambda application.
    Value(SyntaxTerm),
    Comparison {
        left: SyntaxTerm,
        operator: ComparisonOperator,
        right: SyntaxTerm,
    },
    FloatClassification {
        expression: SyntaxTerm,
        classification: syntax::CFloatClassification,
    },
    Separate {
        left: ResourceSubject,
        right: ResourceSubject,
    },
    Contains {
        parent: ResourceSubject,
        child: ResourceSubject,
    },
    ResourceViewable {
        resource: ResourceSubject,
    },
    Loadable {
        segment: ContractSegment,
    },
    /// `defined(e)`: the definedness special form. Unlike the point
    /// selectors `old`, `at` and `exact`, which are `SyntaxTerm`s, it is a
    /// proposition, and it lowers `e` keeping native address checks
    /// (`checking_definedness`). See `docs/reference/glossary.md#special-forms`.
    Defined {
        expression: SyntaxTerm,
    },
    /// `at(point, P)`: the `at` special form in proposition position, the
    /// whole proposition `P` stated at `point`. `SyntaxTerm::At` is the term
    /// position.
    At {
        selector: ProgramPointSelector,
        proposition: Box<SyntaxProposition>,
    },
    And(Box<SyntaxProposition>, Box<SyntaxProposition>),
    Or(Box<SyntaxProposition>, Box<SyntaxProposition>),
    Not(Box<SyntaxProposition>),
    Implies(Box<SyntaxProposition>, Box<SyntaxProposition>),
    ForAll {
        click_type: ClickType,
        /// The hygienic name used while lowering the body.
        name: SurfaceBinder,
        /// The source spelling retained when hygiene changes `name`.
        written_name: Option<String>,
        body: Box<SyntaxProposition>,
    },
    Exists {
        click_type: ClickType,
        /// The hygienic name used while lowering the body.
        name: SurfaceBinder,
        /// The source spelling retained when hygiene changes `name`.
        written_name: Option<String>,
        body: Box<SyntaxProposition>,
    },
    RangeAll {
        start: SyntaxTerm,
        end: SyntaxTerm,
        /// The hygienic name used while lowering the body.
        item: SurfaceBinder,
        /// The source spelling retained when hygiene changes `item`.
        written_item: Option<String>,
        body: Box<SyntaxProposition>,
    },
    RangeAny {
        start: SyntaxTerm,
        end: SyntaxTerm,
        /// The hygienic name used while lowering the body.
        item: SurfaceBinder,
        /// The source spelling retained when hygiene changes `item`.
        written_item: Option<String>,
        body: Box<SyntaxProposition>,
    },
    PredicateCall {
        name: String,
        arguments: CallArguments,
    },
    /// `is_a<T>(p)`: the object `p` points to is a `T`. It holds exactly
    /// where the proof has type evidence for `p`, such as a resource body's
    /// typed call or a typed parameter, and lowers to that evidence's fact.
    IsA {
        class: crate::kernel::effective_type::CAccessClass,
        pointer: SyntaxTerm,
    },
}

impl Clone for SyntaxProposition {
    fn clone(&self) -> Self {
        clone_click_proposition_iteratively(self)
    }
}

fn clone_click_proposition_atom(proposition: &SyntaxProposition) -> SyntaxProposition {
    match proposition {
        SyntaxProposition::Value(expression) => SyntaxProposition::Value(expression.clone()),

        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => SyntaxProposition::Comparison {
            left: left.clone(),
            operator: *operator,
            right: right.clone(),
        },
        SyntaxProposition::FloatClassification {
            expression,
            classification,
        } => SyntaxProposition::FloatClassification {
            expression: expression.clone(),
            classification: *classification,
        },
        SyntaxProposition::Separate { left, right } => SyntaxProposition::Separate {
            left: left.clone(),
            right: right.clone(),
        },
        SyntaxProposition::ResourceViewable { resource } => SyntaxProposition::ResourceViewable {
            resource: resource.clone(),
        },
        SyntaxProposition::Contains { parent, child } => SyntaxProposition::Contains {
            parent: parent.clone(),
            child: child.clone(),
        },
        SyntaxProposition::Loadable { segment } => SyntaxProposition::Loadable {
            segment: segment.clone(),
        },
        SyntaxProposition::Defined { expression } => SyntaxProposition::Defined {
            expression: expression.clone(),
        },
        SyntaxProposition::IsA { class, pointer } => SyntaxProposition::IsA {
            class: class.clone(),
            pointer: pointer.clone(),
        },
        SyntaxProposition::PredicateCall { name, arguments } => SyntaxProposition::PredicateCall {
            name: name.clone(),
            arguments: arguments.clone(),
        },
        SyntaxProposition::At { .. }
        | SyntaxProposition::And(..)
        | SyntaxProposition::Or(..)
        | SyntaxProposition::Not(..)
        | SyntaxProposition::Implies(..)
        | SyntaxProposition::ForAll { .. }
        | SyntaxProposition::Exists { .. }
        | SyntaxProposition::RangeAll { .. }
        | SyntaxProposition::RangeAny { .. } => {
            unreachable!("structural propositions are cloned by the iterative traversal")
        }
    }
}

#[cfg(test)]
thread_local! {
    /// How many nodes [`clone_click_proposition_iteratively`] has copied on
    /// this thread: the scaling regressions' measure of copying.
    pub(crate) static CLICK_PROPOSITION_NODES_COPIED: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

/// The specification `bool` literal `true` or `false`: a C `bool` value,
/// exactly `1` or `0`.
pub(crate) fn bool_literal(value: bool) -> SyntaxTerm {
    SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::bool_constant(value)))
}

/// The value of a `bool` literal written as `true` or `false`.
pub(crate) fn bool_literal_value(expression: &SyntaxTerm) -> Option<bool> {
    match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value.program_type() == ProgramType::Bool =>
        {
            match value.value() {
                crate::kernel::ExecutionValue::Native(ProgramValue::Bool(word)) => {
                    word.bool_constant_value()
                }
                crate::kernel::ExecutionValue::Shared(root) => {
                    crate::kernel::BooleanOperandView::Shared(root).constant()
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// A `bool` value claimed as a proposition: `value == true`.
pub(crate) fn bool_truth(value: SyntaxTerm) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: value,
        operator: ComparisonOperator::Equal,
        right: bool_literal(true),
    }
}

/// The truth value of a proposition written where a `bool` value is
/// expected. A claim `value == true` is `value` itself. Any other
/// proposition `p` is `if p { true } else { false }`, with each connective
/// opened into conditionals that test one atom, because a specification
/// conditional's value selects on one condition: `p and q` is
/// `if p { if q { true } else { false } } else { false }`, and `or`, `not`
/// and `implies` likewise. Opening a connective can repeat a branch, so the
/// result is bounded; a proposition past the bound is refused.
pub(crate) fn proposition_bool_value(proposition: SyntaxProposition) -> Result<SyntaxTerm, String> {
    const BOOL_VALUE_CONDITIONALS: usize = 256;
    fn branch(
        condition: SyntaxProposition,
        then_branch: SyntaxTerm,
        else_branch: SyntaxTerm,
        conditionals: &mut usize,
    ) -> Result<SyntaxTerm, String> {
        *conditionals += 1;
        if *conditionals > BOOL_VALUE_CONDITIONALS {
            return Err(format!(
                "a proposition used as a `bool` value opens into more than \
                 {BOOL_VALUE_CONDITIONALS} conditionals; name part of it with a `Bool` function"
            ));
        }
        match condition {
            SyntaxProposition::And(left, right) => {
                let then_branch = branch(*right, then_branch, else_branch.clone(), conditionals)?;
                branch(*left, then_branch, else_branch, conditionals)
            }
            SyntaxProposition::Or(left, right) => {
                let else_branch = branch(*right, then_branch.clone(), else_branch, conditionals)?;
                branch(*left, then_branch, else_branch, conditionals)
            }
            SyntaxProposition::Implies(left, right) => {
                let consequent = branch(*right, then_branch.clone(), else_branch, conditionals)?;
                branch(*left, consequent, then_branch, conditionals)
            }
            SyntaxProposition::Not(body) => branch(*body, else_branch, then_branch, conditionals),
            condition => Ok(SyntaxTerm::If {
                condition: Box::new(condition),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            }),
        }
    }
    match proposition {
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } if bool_literal_value(&right) == Some(true) => Ok(left),
        // A written `true` or `false` is that literal value.
        SyntaxProposition::Value(literal) if bool_literal_value(&literal).is_some() => Ok(literal),
        proposition => branch(proposition, bool_literal(true), bool_literal(false), &mut 0),
    }
}

fn typed_quantifier(
    all: bool,
    click_type: ClickType,
    name: SurfaceBinder,
    written_name: Option<String>,
    body: SyntaxProposition,
) -> SyntaxProposition {
    let body = Box::new(body);
    if all {
        SyntaxProposition::ForAll {
            click_type,
            name,
            written_name,
            body,
        }
    } else {
        SyntaxProposition::Exists {
            click_type,
            name,
            written_name,
            body,
        }
    }
}

fn range_quantifier(
    all: bool,
    start: SyntaxTerm,
    end: SyntaxTerm,
    item: SurfaceBinder,
    written_item: Option<String>,
    body: SyntaxProposition,
) -> SyntaxProposition {
    let body = Box::new(body);
    if all {
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            written_item,
            body,
        }
    } else {
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            written_item,
            body,
        }
    }
}

pub(crate) fn clone_click_proposition_iteratively(
    proposition: &SyntaxProposition,
) -> SyntaxProposition {
    use SyntaxProposition::*;
    enum Frame<'a> {
        Visit(&'a SyntaxProposition),
        Build(&'a SyntaxProposition),
    }

    let mut frames = vec![Frame::Visit(proposition)];
    let mut values = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Visit(node) => {
                #[cfg(test)]
                CLICK_PROPOSITION_NODES_COPIED.with(|copied| copied.set(copied.get() + 1));
                match node {
                    And(left, right) | Or(left, right) | Implies(left, right) => {
                        frames.push(Frame::Build(node));
                        frames.push(Frame::Visit(right));
                        frames.push(Frame::Visit(left));
                    }
                    At {
                        proposition: body, ..
                    }
                    | Not(body)
                    | ForAll { body, .. }
                    | Exists { body, .. }
                    | RangeAll { body, .. }
                    | RangeAny { body, .. } => {
                        frames.push(Frame::Build(node));
                        frames.push(Frame::Visit(body));
                    }
                    atom => values.push(clone_click_proposition_atom(atom)),
                }
            }
            Frame::Build(node) => {
                let child = values.pop().expect("the last child is cloned");
                let mut left = || Box::new(values.pop().expect("the left child is cloned"));
                let rebuilt = match node {
                    At { selector, .. } => At {
                        selector: selector.clone(),
                        proposition: Box::new(child),
                    },
                    Not(_) => Not(Box::new(child)),
                    And(..) => And(left(), Box::new(child)),
                    Or(..) => Or(left(), Box::new(child)),
                    Implies(..) => Implies(left(), Box::new(child)),
                    ForAll {
                        click_type,
                        name,
                        written_name,
                        ..
                    }
                    | Exists {
                        click_type,
                        name,
                        written_name,
                        ..
                    } => typed_quantifier(
                        matches!(node, ForAll { .. }),
                        click_type.clone(),
                        name.clone(),
                        written_name.clone(),
                        child,
                    ),
                    RangeAll {
                        start,
                        end,
                        item,
                        written_item,
                        ..
                    }
                    | RangeAny {
                        start,
                        end,
                        item,
                        written_item,
                        ..
                    } => range_quantifier(
                        matches!(node, RangeAll { .. }),
                        start.clone(),
                        end.clone(),
                        item.clone(),
                        written_item.clone(),
                        child,
                    ),
                    _ => unreachable!("atoms are cloned on visit"),
                };
                values.push(rebuilt);
            }
        }
    }
    values.pop().expect("the root proposition is cloned")
}

#[cfg(test)]
thread_local! {
    static THEOREM_DEFINITION_COPIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn theorem_definition_copies() -> usize {
    THEOREM_DEFINITION_COPIES.with(std::cell::Cell::get)
}

impl Clone for TheoremDefinition {
    fn clone(&self) -> Self {
        #[cfg(test)]
        THEOREM_DEFINITION_COPIES.with(|copies| copies.set(copies.get() + 1));
        TheoremDefinition {
            kind: self.kind,
            generic_pointer_parameters: self.generic_pointer_parameters.clone(),
            body: self.body.clone(),
            name: self.name.clone(),
            type_bounds: self.type_bounds.clone(),
            type_parameters: self.type_parameters.clone(),
            parameters: self.parameters.clone(),
            executes: self.executes.clone(),
            requires: self.requires.clone(),
            ensures: self.ensures.clone(),
            ensure_source_clauses: self.ensure_source_clauses.clone(),
        }
    }
}

pub(crate) fn collect_program_expression_variables(
    expression: &ProgramExpression,
    names: &mut BTreeSet<String>,
) {
    collect_program_expression_referenced_bindings(expression, names);
}

fn collect_current_segment_variables(segment: &ContractSegment, names: &mut BTreeSet<String>) {
    if segment.state != ContractSegmentState::Current {
        return;
    }
    collect_program_expression_variables(&segment.base, names);
    collect_program_expression_variables(&segment.start, names);
    collect_program_expression_variables(&segment.end, names);
}

fn collect_current_resource_clause_variables(
    resource: &ResourceClause,
    names: &mut BTreeSet<String>,
) {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => {
            collect_current_proposition_variables(condition, names);
            collect_current_resource_clause_variables(resource, names);
        }
        ResourceClause::Named { resource, .. } => {
            collect_current_resource_clause_variables(resource, names)
        }
        ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => {
            collect_current_segment_variables(segment, names);
        }
        ResourceClause::MemoryAggregate { segments, .. } => {
            for segment in segments {
                collect_current_segment_variables(segment, names);
            }
        }
        ResourceClause::Quantified { quantity, resource } => {
            collect_current_contract_expression_variables(quantity, names);
            collect_current_resource_clause_variables(resource, names);
        }
        ResourceClause::Declared {
            arguments,
            resource_type_arguments,
            ..
        } => {
            for argument in arguments {
                collect_current_contract_expression_variables(argument, names);
            }
            for resource in resource_type_arguments {
                collect_current_resource_clause_variables(resource, names);
            }
        }
        ResourceClause::Iterated(clause) => {
            let mut inner = BTreeSet::new();
            collect_current_segment_variables(&clause.element, &mut inner);
            collect_current_proposition_variables(&clause.range, &mut inner);
            if let Some(guard) = &clause.guard {
                collect_current_proposition_variables(guard, &mut inner);
            }
            if let Some(name) = clause.binder.written() {
                inner.remove(name);
            }
            names.extend(inner);
        }
    }
}

/// The arguments written in an `authority(R(...))` subject's protected
/// type: its anchor, then a `_` for each further population argument.
pub(crate) fn authority_subject_arguments(protected: &ResourceClause) -> &[SyntaxTerm] {
    match protected {
        ResourceClause::Declared { arguments, .. } => arguments,
        _ => &[],
    }
}

/// The `authority(R(...))` subject with each written argument of its
/// protected type mapped by `map`; a population wildcard `_` is kept.
pub(crate) fn map_authority_subject<E>(
    protected: &ResourceClause,
    mut map: impl FnMut(&SyntaxTerm) -> Result<SyntaxTerm, E>,
) -> Result<ResourceSubject, E> {
    let mut protected = protected.clone();
    if let ResourceClause::Declared { arguments, .. } = &mut protected {
        for argument in arguments.iter_mut() {
            if !matches!(argument, SyntaxTerm::ResourceWildcard) {
                *argument = map(argument)?;
            }
        }
    }
    Ok(ResourceSubject::Authority(Box::new(protected)))
}

fn collect_current_resource_subject_variables(
    subject: &ResourceSubject,
    names: &mut BTreeSet<String>,
) {
    match subject {
        ResourceSubject::At { .. } => {}
        ResourceSubject::Emp => (),
        ResourceSubject::Star(left, right) => {
            collect_current_resource_subject_variables(left, names);
            collect_current_resource_subject_variables(right, names);
        }
        ResourceSubject::Footprint(_) | ResourceSubject::ParameterObject { .. } => {}
        ResourceSubject::Parameter { name, .. } | ResourceSubject::Instance { name, .. } => {
            names.insert(name.clone());
        }
        ResourceSubject::Shadowed { .. } | ResourceSubject::Captured { .. } => {}
        ResourceSubject::Memory(segment) => collect_current_segment_variables(segment, names),
        ResourceSubject::SavedMemory { base, start, end } => {
            for expression in [base, start].into_iter().chain(end.iter()) {
                collect_current_contract_expression_variables(expression, names);
            }
        }
        ResourceSubject::Declared { arguments, .. } => {
            for argument in arguments {
                collect_current_contract_expression_variables(argument, names);
            }
        }
        ResourceSubject::Authority(protected) => {
            for argument in authority_subject_arguments(protected) {
                collect_current_contract_expression_variables(argument, names);
            }
        }
    }
}

pub(crate) fn collect_current_contract_expression_variables(
    expression: &SyntaxTerm,
    names: &mut BTreeSet<String>,
) {
    use validation::AnalysisInput;
    match expression {
        SyntaxTerm::Lambda {
            parameters, body, ..
        } => {
            let mut captures = BTreeSet::new();
            collect_current_contract_expression_variables(body, &mut captures);
            for (name, _) in parameters {
                if let Some(name) = name.written() {
                    captures.remove(name);
                }
            }
            names.extend(captures);
        }
        SyntaxTerm::AlgebraicVariable { name, .. } => {
            if let Some(name) = name.written() {
                names.insert(name.to_owned());
            }
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_current_contract_expression_variables(scrutinee, names);
            for arm in arms {
                let mut arm_names = BTreeSet::new();
                collect_current_contract_expression_variables(&arm.body, &mut arm_names);
                for binding in &arm.bindings {
                    if let Some(name) = binding.written() {
                        arm_names.remove(name);
                    }
                }
                names.extend(arm_names);
            }
        }
        SyntaxTerm::QualifiedC {
            lowered: expression,
            ..
        }
        | SyntaxTerm::ProgramExpression(expression) => {
            collect_program_expression_variables(expression, names);
        }
        // A `program::name` base is skipped like a bare `program::name`: its
        // lowered C form names the same binding, not a Click value such as
        // the contract `result`.
        SyntaxTerm::Field { base, lowered, .. } => {
            collect_current_contract_expression_variables(base, names);
            if !matches!(base.as_ref(), SyntaxTerm::ProgramBinding(_)) {
                collect_program_expression_variables(lowered, names);
            }
        }
        SyntaxTerm::ArrayIndex {
            base,
            indexes,
            lowered,
            ..
        } => {
            collect_current_contract_expression_variables(base, names);
            for index in indexes {
                collect_current_contract_expression_variables(index, names);
            }
            if !matches!(base.as_ref(), SyntaxTerm::ProgramBinding(_)) {
                collect_program_expression_variables(lowered, names);
            }
        }
        SyntaxTerm::Binding(name) => {
            names.insert(name.clone());
        }
        SyntaxTerm::ProgramBinding(_) | SyntaxTerm::ResourceWildcard => {}
        SyntaxTerm::ResourceCount(resource) => {
            collect_current_resource_clause_variables(resource, names);
        }
        // Explicitly anchored expressions are stable across a local write.
        SyntaxTerm::Old(_) | SyntaxTerm::At { .. } => {}
        _ => AnalysisInput::Term(expression).for_each_child(|child| match child {
            AnalysisInput::Term(term) => collect_current_contract_expression_variables(term, names),
            AnalysisInput::Proposition(prop) => collect_current_proposition_variables(prop, names),
            AnalysisInput::Resource(subject) => {
                collect_current_resource_subject_variables(subject, names)
            }
        }),
    }
}

fn collect_current_proposition_variables(
    proposition: &SyntaxProposition,
    names: &mut BTreeSet<String>,
) {
    use validation::AnalysisInput;
    let mut pending = vec![proposition];
    while let Some(proposition) = pending.pop() {
        match proposition {
            // Anchored reads are stable across current-local writes.
            SyntaxProposition::At { .. } => {}
            SyntaxProposition::Loadable { segment } => {
                collect_current_segment_variables(segment, names)
            }
            _ => {
                let first = pending.len();
                AnalysisInput::Proposition(proposition).for_each_child(|child| match child {
                    AnalysisInput::Term(term) => {
                        collect_current_contract_expression_variables(term, names)
                    }
                    AnalysisInput::Proposition(prop) => pending.push(prop),
                    AnalysisInput::Resource(subject) => {
                        collect_current_resource_subject_variables(subject, names)
                    }
                });
                pending[first..].reverse();
            }
        }
    }
}

mod binders;
pub use binders::SurfaceBinder;
use binders::{BinderMap, BinderSet, PersistentBinderMap, ScopedBinders};

/// `with_address(p, word)`: the pointer with `p`'s provenance, bounds and
/// type at address `word`, a `uint64`. It claims nothing about bounds or
/// alignment; `address(with_address(p, word)) == word`.
pub(crate) const WITH_ADDRESS: &str = "with_address";

/// The name-table entries of the built-in slice type
/// (`design/rust-slice-values.md`): `slice::len(s)` and `slice::as_ptr(s)`
/// read a slice's components, `slice::from_raw_parts(p, n)` builds one, and
/// `slice::subslice(s, a, b)`, Rust's `s[a..b]`, builds one that owes
/// `a <= b <= s.len()` where it is evaluated. None has a body; each lowers to
/// the kernel's slice operation.
pub(crate) const RUST_SLICE_LEN: &str = "click::rust::slice::len";
pub(crate) const RUST_SLICE_AS_PTR: &str = "click::rust::slice::as_ptr";
pub(crate) const RUST_SLICE_FROM_RAW_PARTS: &str = "click::rust::slice::from_raw_parts";
pub(crate) const RUST_SUBSLICE: &str = "click::rust::slice::subslice";

/// The name-table entries of the string slice type `Str`
/// (`design/rust-slice-values.md`, "String slices"): `str::len(s)` and
/// `str::as_ptr(s)` read a string slice's components, as the slice ones do,
/// and `str::as_bytes(s)` and `str::from_utf8_unchecked(v)` retype one
/// between `Str` and `Slice<uint8>`, keeping its data pointer and length.
/// None has a body; each lowers to the kernel's slice operation or cast.
pub(crate) const RUST_STR_LEN: &str = "click::rust::str::len";
pub(crate) const RUST_STR_AS_PTR: &str = "click::rust::str::as_ptr";
pub(crate) const RUST_STR_AS_BYTES: &str = "click::rust::str::as_bytes";
pub(crate) const RUST_STR_FROM_UTF8_UNCHECKED: &str = "click::rust::str::from_utf8_unchecked";

impl SyntaxTerm {
    /// A scalar reference names the first element behind its carrier.
    fn reference_read(carrier: crate::kernel::BindingName) -> Self {
        Self::Index(
            Box::new(Self::ProgramExpression(ProgramExpression::Variable(
                carrier,
            ))),
            Box::new(Self::IntegerLiteral("0".to_owned())),
        )
    }

    fn signed_literal(value: impl Into<i128>) -> Self {
        let value = value.into();
        let magnitude = Self::IntegerLiteral(value.unsigned_abs().to_string());
        if value < 0 {
            Self::Negate(Box::new(magnitude))
        } else {
            magnitude
        }
    }
}

/// Package formation and the two total observations used by typed matches.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum PackageForm {
    Pack,
    Tag,
    Project(Box<ClickType>),
}

impl PackageForm {
    fn result(&self) -> AlgebraicTypeApplication {
        match self {
            Self::Pack => AlgebraicTypeApplication::concrete("any"),
            Self::Tag => AlgebraicTypeApplication::concrete("type"),
            Self::Project(target) => AlgebraicTypeApplication {
                name: "Option".into(),
                rigid: false,
                arguments: vec![target.as_ref().clone()],
            },
        }
    }

    fn apply(self, operand: SyntaxTerm) -> SyntaxTerm {
        SyntaxTerm::Package {
            form: self,
            operand: Box::new(operand),
        }
    }
}

/// Source expressions shared by declarations, proof claims and raised terms.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum SyntaxTerm {
    /// A quotation in type syntax. Substitute its type operands with the
    /// rest of the declaration, even though it contains no value variables.
    TypeValue(Box<ClickType>),
    /// The operand is checked in its lexical scope and is never evaluated.
    TypeOf(Box<SyntaxTerm>),
    Package {
        form: PackageForm,
        operand: Box<SyntaxTerm>,
    },
    Resource(Box<ResourceSubject>),
    /// An unsuffixed decimal retained until specification type checking. The
    /// same source spelling can denote a C literal or an exact Integer when
    /// its surrounding expression supplies that context.
    IntegerLiteral(String),
    /// A calculation checked at a specific machine width and signedness.
    MachineContext(InterfaceType, Box<SyntaxTerm>),
    /// Mathematical Integer type context, written `(value : Integer)`.
    IntegerContext(Box<SyntaxTerm>),
    /// A translation-unit-qualified C object. Retain its spelling for checked
    /// proof expansion while lowering its stable storage identity, not a local.
    QualifiedC {
        name: String,
        lowered: ProgramExpression,
    },
    ResourceField(ResourceFieldAccess),
    /// A fully type-applied constructor of a specification-only algebraic
    /// datatype. The first slice permits C scalar and data-pointer fields.
    AlgebraicConstructor {
        algebraic_type: AlgebraicTypeApplication,
        variant: String,
        arguments: Vec<SyntaxTerm>,
    },
    /// A method call on a value of a Click type, `s.len()`, as written: its
    /// meaning comes from the receiver's type, so declaration expansion
    /// resolves it once types are known
    /// (`design/typed-method-resolution.md`). An index `s[i]` and a range
    /// index `s[a..b]` on such a receiver are the methods `[]` and `[..]`,
    /// `[a..]`, `[..b]` or `[a..b]`, with the written bounds as arguments.
    MethodCall {
        receiver: Box<SyntaxTerm>,
        method: String,
        arguments: Vec<SyntaxTerm>,
    },
    /// A Click-native binder whose value is not a C object or scalar.
    AlgebraicVariable {
        name: SurfaceBinder,
        algebraic_type: AlgebraicTypeApplication,
        binder_index: usize,
    },
    /// A bare source-level name whose Click type is resolved from its lexical
    /// environment. Unlike `ProgramBinding`, this can denote either a C value or a
    /// specification-only value such as an algebraic datatype.
    Binding(String),
    /// Exhaustive elimination of an algebraic value. Its arms may produce a
    /// common C or algebraic result type.
    AlgebraicMatch {
        scrutinee: Box<SyntaxTerm>,
        arms: Vec<AlgebraicMatchArm>,
    },
    /// An immutable, finite specification sequence. Elements remain ordinary
    /// scalar contract expressions and are evaluated at the surrounding
    /// state.
    SequenceLiteral(Vec<SyntaxTerm>),
    /// Persistent sequence concatenation. This is specification syntax only;
    /// it does not denote C pointer arithmetic or allocate C memory.
    SequenceConcat(Box<SyntaxTerm>, Box<SyntaxTerm>),
    /// A C expression fragment appearing inside Surface Click.
    ProgramExpression(ProgramExpression),
    /// A typed read in the surrounding memory. The pointer expression may
    /// select an address in a different state.
    MemoryLoad {
        pointer: Box<SyntaxTerm>,
        value_type: ProgramType,
        volatile: bool,
        pointee_constant: bool,
    },
    /// A C unary operation whose operand retains source and binding syntax.
    /// Casts, typed loads and `byte_offset` may also wrap a pure or
    /// historical expression. Its C form is `op` applied to the operand's C
    /// form, when the operand has one; see [`CUnaryOp`].
    CUnary {
        operand: Box<SyntaxTerm>,
        op: CUnaryOp,
    },
    /// A source-level struct field place paired with its lowered C expression.
    ///
    /// The source place is retained for certificates and diagnostics; only
    /// `lowered` crosses into semantic checking.
    Field {
        base: Box<SyntaxTerm>,
        field: String,
        /// The field's declared C type, as the front end resolved it. A
        /// read of the field has this type, so elaboration types it from
        /// the term alone.
        field_type: Option<InterfaceType>,
        lowered: ProgramExpression,
        /// Byte offset of `field` from the address denoted by `base`.
        /// Keeping this separately lets lowering rebuild the field load when
        /// `base` is evaluated in a different state from the field value.
        /// A number, or in a symbolic layout the field's `offsetof` term.
        offset_bytes: crate::kernel::LayoutOffset,
    },
    /// `program::name`: a binding from the verified program function's
    /// lexical environment, in any source language.
    ///
    /// This is distinct from contract built-ins such as bare `result`, even
    /// when the program binding has the same source name.
    ProgramBinding(String),
    /// The authoritative population count of one instantiated counted
    /// resource family. This expression is only meaningful while the
    /// family's population body is in scope.
    ResourceCount(Box<ResourceClause>),
    /// A wildcard argument inside the resource pattern accepted by
    /// `count(...)`. It is never a standalone contract expression.
    ResourceWildcard,
    /// The value a region produced, written `<region>.result`: for a call's
    /// region, the call's result. A region has `entry` and `exit` points and
    /// this one value; it is the result its region assigned, read at the
    /// region's exit.
    RegionResult(CodeRegionRef),
    /// The fresh heap identity of an allocation region, distinct from its nullable result.
    RegionAllocation(CodeRegionRef),
    /// A by-value aggregate parameter of a call's region as the call bound
    /// it, written `<region>.parameter(name)`: the callee's copy of the
    /// argument, read at the memory just after the copy. It is an object;
    /// a field or element of it is read through it, `R.parameter(v).f[0]`.
    RegionParameter {
        region: CodeRegionRef,
        name: String,
    },
    /// `old(e)`: a point-selecting special form, sugar for
    /// `at(function.entry, e)`. The special forms are `old`, `at`, `exact`
    /// and `defined` (`SyntaxProposition::Defined`); see
    /// `docs/reference/glossary.md#special-forms`.
    Old(Box<SyntaxTerm>),
    /// `at(point, e)`: a point-selecting special form, `e` read when the
    /// proof path was at `point`. `SyntaxProposition::At` is the same form in
    /// proposition position.
    At {
        selector: ProgramPointSelector,
        expression: Box<SyntaxTerm>,
    },
    /// `exact(place)`, a point-selecting special form: the read of `place`
    /// named by the state in scope itself, with no version walk
    /// (`design/exact-reads.md`). It applies to the outermost read only;
    /// reads computing the place's address stay ordinary. It grants no
    /// access and adds no facts.
    Exact(Box<SyntaxTerm>),
    Negate(Box<SyntaxTerm>),
    Add(Box<SyntaxTerm>, Box<SyntaxTerm>),
    Subtract(Box<SyntaxTerm>, Box<SyntaxTerm>),
    Multiply(Box<SyntaxTerm>, Box<SyntaxTerm>),
    Divide(Box<SyntaxTerm>, Box<SyntaxTerm>),
    Remainder(Box<SyntaxTerm>, Box<SyntaxTerm>),
    ShiftLeft(Box<SyntaxTerm>, Box<SyntaxTerm>),
    /// Rust shifts preserve the operand width and owe only count bounds.
    RustShiftLeft(Box<SyntaxTerm>, Box<SyntaxTerm>),
    RustShiftRight(Box<SyntaxTerm>, Box<SyntaxTerm>),
    ShiftRight(Box<SyntaxTerm>, Box<SyntaxTerm>),
    BitwiseAnd(Box<SyntaxTerm>, Box<SyntaxTerm>),
    BitwiseOr(Box<SyntaxTerm>, Box<SyntaxTerm>),
    BitwiseXor(Box<SyntaxTerm>, Box<SyntaxTerm>),
    BitwiseNot(Box<SyntaxTerm>),
    Index(Box<SyntaxTerm>, Box<SyntaxTerm>),
    /// A multidimensional C array access. `lowered` carries the flattened
    /// pointer access used by the kernel while `indexes` retain their binding
    /// syntax. The declaration supplies row-major strides when the source
    /// operands need separate namespace lowering.
    ArrayIndex {
        base: Box<SyntaxTerm>,
        indexes: Vec<SyntaxTerm>,
        array_type: ProgramType,
        lowered: ProgramExpression,
    },
    If {
        condition: Box<SyntaxProposition>,
        then_branch: Box<SyntaxTerm>,
        else_branch: Box<SyntaxTerm>,
    },
    /// A proposition carried as a specification value.
    Proposition(Box<SyntaxProposition>),
    /// A typed, lexically scoped specification function; reads use application state.
    Lambda {
        parameters: Vec<(SurfaceBinder, ClickType)>,
        result: ClickType,
        body: Box<SyntaxTerm>,
    },
    /// Application of an expression whose value is a specification function.
    Apply {
        function: Box<SyntaxTerm>,
        arguments: Vec<SyntaxTerm>,
    },
    RangeFold {
        start: Box<SyntaxTerm>,
        end: Box<SyntaxTerm>,
        initial: Box<SyntaxTerm>,
        accumulator: SurfaceBinder,
        item: SurfaceBinder,
        body: Box<SyntaxTerm>,
    },
    Let {
        name: SurfaceBinder,
        click_type: Option<ClickType>,
        value: Box<SyntaxTerm>,
        body: Box<SyntaxTerm>,
    },
    Call {
        name: String,
        arguments: CallArguments,
    },
}

/// Matches every arithmetic, bitwise and indexing binary [`SyntaxTerm`], binding the
/// operands to `$left` and `$right`.
macro_rules! binary_contract_expression {
    ($left:pat, $right:pat) => {
        $crate::surface::SyntaxTerm::Add($left, $right)
            | $crate::surface::SyntaxTerm::Subtract($left, $right)
            | $crate::surface::SyntaxTerm::Multiply($left, $right)
            | $crate::surface::SyntaxTerm::Divide($left, $right)
            | $crate::surface::SyntaxTerm::Remainder($left, $right)
            | $crate::surface::SyntaxTerm::BitwiseAnd($left, $right)
            | $crate::surface::SyntaxTerm::BitwiseOr($left, $right)
            | $crate::surface::SyntaxTerm::BitwiseXor($left, $right)
            | $crate::surface::SyntaxTerm::ShiftLeft($left, $right)
            | $crate::surface::SyntaxTerm::RustShiftLeft($left, $right)
            | $crate::surface::SyntaxTerm::ShiftRight($left, $right)
            | $crate::surface::SyntaxTerm::RustShiftRight($left, $right)
            | $crate::surface::SyntaxTerm::Index($left, $right)
    };
}
pub(crate) use binary_contract_expression;

#[derive(Clone, Debug, Eq, PartialEq)]
struct ClickArrayRef {
    point: crate::kernel::ProgramPoint,
    pointer: Address,
    element_type: ProgramType,
}

type ClickArrayRefs = BTreeMap<String, ClickArrayRef>;

/// The names a contract expression reads: scalar values and array
/// references, as `contract_environment_at_state` builds them.
#[derive(Clone, Copy)]
struct ContractEnvironment<'a> {
    values: &'a ProgramValueBindings,
    array_refs: &'a ClickArrayRefs,
    parameters: ParameterBinding<'a>,
    /// The declared types of a theorem's native parameters the values bind,
    /// by name.
    click_parameter_types: Option<&'a BTreeMap<String, ClickType>>,
}

impl<'a> ContractEnvironment<'a> {
    fn new(values: &'a ProgramValueBindings, array_refs: &'a ClickArrayRefs) -> Self {
        Self {
            values,
            array_refs,
            parameters: ParameterBinding::default(),
            click_parameter_types: None,
        }
    }
    fn with_parameters(self, parameters: ParameterBinding<'a>) -> Self {
        Self { parameters, ..self }
    }
    /// These values as a theorem's native parameters, at the types the
    /// theorem declares them.
    fn with_click_parameter_types(self, types: &'a BTreeMap<String, ClickType>) -> Self {
        Self {
            click_parameter_types: Some(types),
            ..self
        }
    }
    /// Ordinal lookup is checked against the exact prepared declaration: another
    /// function's parameter with the same spelling never acquires this value.
    fn parameter_value(
        self,
        binding: &crate::kernel::BindingName,
    ) -> Option<&'a RetainedProgramValue> {
        if let Some(referent) = binding.reference_referent() {
            if let Some(index) = self.parameters.index {
                let position = index.position(referent.source_name())?;
                let parameter = self.parameters.parameters.get(position)?;
                if !parameter.matches_binding(binding) {
                    return None;
                }
                let ProgramExpression::Value(value) = self.parameters.arguments.get(position)?
                else {
                    return None;
                };
                return Some(value.retained());
            }
            // An unresolved carrier uses the explicit source-parameter value
            // table, just as an unresolved ordinary parameter does. This is
            // a source name lookup, never decoding a fabricated identifier.
            if let Some(name) = referent.named() {
                return self.values.get_retained(name);
            }
        }
        let id = binding
            .local_id()
            .or_else(|| binding.reference_referent()?.local_id())?;
        if !id.is_parameter() {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        let position = id.ordinal() as usize;
        let parameter = self.parameters.parameters.get(position)?;
        if parameter.binding_name() != binding {
            return None;
        }
        let ProgramExpression::Value(value) = self.parameters.arguments.get(position)? else {
            return None;
        };
        Some(value.retained())
    }
}
/// Ordinary parameters use their source identifier in the current scope.
/// A reference carrier retains its typed binding so it raises as `&x`.
fn surface_parameter_binding(binding: &crate::kernel::BindingName) -> crate::kernel::BindingName {
    if binding.reference_referent().is_some() {
        binding.clone()
    } else {
        binding.source_name().into()
    }
}

/// How many recorded points holding a pointer's block the raiser tries.
const POINTER_POINTS_OFFERED: usize = 4;

type ReadEventNames<T> =
    crate::persistent::PersistentMap<T, crate::persistent::PersistentSet<(usize, usize)>>;

/// Borrow a raw C Boolean word. Logical Booleans have condition syntax.
fn written_program_bool(
    value: &crate::kernel::ExecutionValue,
) -> Option<crate::kernel::MachineOperandView<'_>> {
    use crate::kernel::ExecutionValue;

    match value {
        ExecutionValue::Native(ProgramValue::Bool(word)) => Some(word.operand_view()),
        ExecutionValue::Shared(root) => written_program_bool_root(root),
        _ => None,
    }
}

fn written_program_bool_root(
    root: &crate::kernel::KernelTerm,
) -> Option<crate::kernel::MachineOperandView<'_>> {
    use crate::kernel::{KernelType, MachineOperandView};

    if root.ty() != &KernelType::Program(ProgramType::Bool) {
        return None;
    }
    let word = match root.written_argument().and_then(|arg| arg.program_input()) {
        Some(ProgramValue::Bool(word)) => word.operand_view(),
        _ => MachineOperandView::Shared(root),
    };
    Some(word)
}

/// Recorded Boolean binders are named directly by the variable and cast that
/// produced them. Other operands use the kernel's exact written scalar key.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum RecordedScalar {
    BooleanVariable(crate::kernel::MachineIntegerType, crate::kernel::Variable),
    Operand(ScalarStorageKey),
}

impl RecordedScalar {
    fn of(word: crate::kernel::MachineOperandView<'_>) -> Self {
        use crate::kernel::{KernelTermNode, KernelType, MachineIntegerType, MachineOperandView};

        let word = word.written_input_view();
        if let MachineOperandView::Shared(root) = word
            && root.ty() == &KernelType::Bool
            && let KernelTermNode::Variable(variable) = root.node()
        {
            return Self::BooleanVariable(MachineIntegerType::UInt8, *variable);
        }
        if let Some((destination, condition)) = word.boolean_conversion()
            && let Some(variable) = condition.producer_view().variable()
        {
            return Self::BooleanVariable(destination, *variable);
        }
        Self::Operand(word.written_scalar_key())
    }
}

/// A position in a path's recorded history.
#[derive(Clone, Default)]
struct RecordedHistoryMark(Option<std::sync::Arc<RecordedStateChange>>);

type RecordedCallResults = crate::persistent::PersistentMap<usize, RetainedProgramValue>;

/// Why a point inside a loop names no one state after it.
#[derive(Clone, Copy)]
struct AmbiguousExitPoint {
    loop_index: usize,
    /// The ways out of the loop, and how many of them recorded the point.
    paths: usize,
    recorded: usize,
}

/// The loops this path entered a pass of by stepping, in the order it first
/// entered them. Reaching the header of one of them again is a return, not a
/// new entry. A return ends the entries made after it: those loops are inside
/// the pass that ended, and the next pass enters them anew.
#[derive(Clone, Default)]
struct SteppedLoops {
    order_of: crate::persistent::PersistentMap<usize, usize>,
    by_order: crate::persistent::PersistentMap<usize, usize>,
    /// The loops whose header the path has come back to, for the refusal of
    /// their entry's name while it has no state.
    returned: crate::persistent::PersistentMap<usize, ()>,
}

impl SteppedLoops {
    fn contains(&self, loop_index: usize) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        self.order_of.contains_key(&loop_index)
    }

    fn enter(&mut self, loop_index: usize) {
        if self.contains(loop_index) {
            return;
        }
        let order = self.by_order.last().map_or(0, |(last, _)| last + 1);
        self.order_of.insert(loop_index, order);
        self.by_order.insert(order, loop_index);
    }

    /// The loops entered, and those returned to, on either of two paths that
    /// join. The diffs skip what the paths share.
    fn merged_with(&self, other: &Self) -> Self {
        let mut merged = self.clone();
        for (_, loop_index, _) in other.by_order.diff(&self.by_order) {
            if let Some(loop_index) = loop_index {
                merged.enter(*loop_index);
            }
        }
        for (loop_index, returned, _) in other.returned.diff(&self.returned) {
            if returned.is_some() {
                merged.returned.insert(*loop_index, ());
            }
        }
        merged
    }

    /// Each entry is removed once, so this costs what the ended pass entered.
    fn return_to(&mut self, loop_index: usize) {
        let Some(&order) = self.order_of.get(&loop_index) else {
            return;
        };
        self.returned.insert(loop_index, ());
        while let Some((&last, &inner)) = self.by_order.last()
            && last > order
        {
            crate::instrumentation::record_deterministic_work(1);
            self.by_order.remove(&last);
            self.order_of.remove(&inner);
        }
    }
}

/// Points one path recorded at a range of regions, with their call results.
#[derive(Clone, Default)]
struct RecordedRegionPoints {
    retained_states: Vec<(
        ProgramPointSelector,
        ExecutionState,
        Option<RecordedCallResults>,
    )>,
    call_results: Vec<(usize, RetainedProgramValue)>,
    /// The proof names in scope at each of those points where it was recorded.
    scopes: Vec<(ProgramPointSelector, ProofScopeNames)>,
}

#[derive(Default)]
struct EntrySeparationSources {
    /// The checked memory input for each name, installed after the
    /// canonical entry partition has established occurrence identities.
    named_ranges: Vec<(crate::kernel::AuthorityId, MemoryRange)>,
    facts: Vec<Proposition>,
    ranges: BTreeMap<MemoryRange, ContractSegment>,
}

/// Why a branch join dropped a point its arms recorded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JoinDroppedPoint {
    OneArm,
    ArmsDiffer,
}

/// Several selectors can name one point, e.g. a statement's exit and
/// the next statement's entry. Keep the newest spelling directly, and
/// index older spellings in both directions so dropping any selector at
/// a join costs logarithmic work even for a long run of aliases.
#[derive(Clone)]
struct RecordedPointNames {
    newest: ProgramPointSelector,
    older: crate::persistent::PersistentMap<usize, ProgramPointSelector>,
    ranks: crate::persistent::PersistentMap<ProgramPointSelector, usize>,
}

impl RecordedPointNames {
    fn new(newest: ProgramPointSelector) -> Self {
        Self {
            newest,
            older: Default::default(),
            ranks: Default::default(),
        }
    }

    /// The caller withdraws the selector's previous recording first.
    fn push(&mut self, selector: ProgramPointSelector) {
        let rank = self.older.last().map_or(0, |(last, _)| last + 1);
        let previous = std::mem::replace(&mut self.newest, selector);
        self.ranks.insert(previous.clone(), rank);
        self.older.insert(rank, previous);
    }

    fn oldest(&self) -> &ProgramPointSelector {
        self.older
            .iter()
            .next()
            .map_or(&self.newest, |(_, selector)| selector)
    }

    /// Returns true when the last spelling was removed.
    fn remove(&mut self, selector: &ProgramPointSelector) -> bool {
        let rank = if selector == &self.newest {
            let Some((&rank, previous)) = self.older.last() else {
                return true;
            };
            self.newest = previous.clone();
            self.ranks.remove(previous);
            rank
        } else {
            let Some(&rank) = self.ranks.get(selector) else {
                return false;
            };
            self.ranks.remove(selector);
            rank
        };
        self.older.remove(&rank);
        false
    }
}

#[derive(Clone)]
struct RecordedStates {
    /// Source ranges from the contract's checked incoming resource section.
    /// An alias for this point can cite their exact pre-copy terms.
    entry_separation_sources: Option<(
        crate::kernel::program_point::ProgramPointId,
        std::sync::Arc<EntrySeparationSources>,
    )>,
    unnamed_entry_resource_calls:
        Option<std::sync::Arc<BTreeMap<crate::kernel::InstanceId, String>>>,
    effect_log: imbl::Vector<crate::kernel::Resource>,
    effect_gaps: imbl::Vector<usize>,
    effect_offsets: imbl::OrdMap<ProgramPointSelector, usize>,
    footprint_values: std::sync::Arc<
        std::sync::Mutex<
            std::collections::HashMap<
                (
                    ProgramPointSelector,
                    ProgramPointSelector,
                    usize,
                    usize,
                    Option<crate::kernel::Resource>,
                    crate::kernel::SharedMemory,
                    crate::kernel::SharedMemory,
                ),
                crate::kernel::Resource,
            >,
        >,
    >,
    version: std::sync::Arc<RecordedStateVersion>,
    /// The interface target shadows the common history while lowering the join.
    interface_history: Option<std::sync::Arc<RecordedInterfaceHistory>>,
    /// The labels the proof gave loops on this path. A program point is
    /// recorded once, under its loop's first label when it has one and as
    /// `loop(N)` otherwise; a lookup by either spelling, or by another label
    /// of the same loop, reads that one entry.
    loop_labels: Option<std::sync::Arc<LoopLabels>>,
    /// The function's source layout, through which a path through the
    /// statements as written, such as `statement(2).exit`, is spelled as the
    /// `region(N)` point it is recorded at.
    source_layout: Option<lowering::SourceExecutionLayout>,
    /// The name of each recorded point, by the identity of the point its
    /// state's path reached there ([`crate::kernel::ProgramPoint`]): a
    /// direct lookup, independent of what the memory there holds.
    point_names: imbl::HashMap<crate::kernel::program_point::ProgramPointId, RecordedPointNames>,
    /// The region each recorded span runs across, by the identities of its
    /// recorded entry and exit points: the first whose exit is recorded, the
    /// innermost of regions that enter and exit together.
    /// [`Self::footprint_region`] names a footprint's region by its span. A
    /// region that makes no transition enters and exits at one point, which
    /// is also the exit of the region before it and the entry of the region
    /// after it, so neither point alone names it.
    span_regions: imbl::HashMap<RecordedSpan, CodeRegionRef>,
    /// The span each recorded exit named in [`Self::span_regions`], so that
    /// recording the exit again, or removing it, stops naming it.
    exit_spans: imbl::HashMap<CodeRegionRef, RecordedSpan>,
    /// The points each region exit or effect named on its way back to the
    /// last named point ([`Self::name_region_points`]), so that recording
    /// the selector again, or removing it, stops naming them: each point is
    /// forgotten once, as it was named once.
    region_points: imbl::HashMap<
        ProgramPointSelector,
        std::sync::Arc<[crate::kernel::program_point::ProgramPointId]>,
    >,
    /// The name each mint is spelled at: the narrowest recorded transition
    /// that made it. A region's exit or a loop's head or exit is recorded
    /// with the state its entry was, and the mints the path logged between
    /// the two are the ones that transition made
    /// (`crate::kernel::MintLog`). Keyed by the mint, not by a point id, so
    /// points that share an id cannot take each other's mints.
    mint_transitions: imbl::HashMap<crate::kernel::model_fields::MintId, MintName>,
    /// The first recorded state after a proof-step mint that still holds
    /// its instance. A program point also needs the proof binder in scope.
    proof_mint_points: imbl::HashMap<crate::kernel::model_fields::MintId, ProgramPointSelector>,
    /// Recorded states that hold exact resources made in proof steps. A
    /// later recorded state can name the same value under its binder.
    proof_resource_points: imbl::HashMap<crate::kernel::ResourceInstance, ProgramPointSelector>,
    /// The instance each recorded reference binding of a named parameter
    /// produced, by the binding's acquisition region: what
    /// `R.parameter(name)` names for a reference parameter. Written where
    /// the binding's exit names its mints, together with its inverse, so
    /// each holds exactly the pairs the other does.
    reference_views: imbl::HashMap<usize, crate::kernel::InstanceId>,
    /// The acquisition region whose binding produced each instance: the
    /// inverse of `reference_views`.
    view_bindings: imbl::HashMap<crate::kernel::InstanceId, usize>,
    /// The newest recorded point whose memory reads each set of program
    /// bytes, keyed by the memory's read identity. A load registered in a
    /// memory other than the one being spelled is looked up here and
    /// spelled `at(point, ...)` in one step, instead of trying recorded
    /// states in turn. Ordered, because identities are made in program
    /// order: a load registered in a memory between recorded points is read
    /// at the first recorded memory after it.
    memory_points: imbl::OrdMap<(u32, u32), ProgramPointSelector>,
    /// The region whose recorded footprint ends at each memory, by that
    /// exit memory: the first region recorded to change memory and end
    /// there, so the narrowest of nested regions that end at one write.
    /// A read is followed back across writes one lookup per write, instead
    /// of trying recently recorded points in turn.
    writing_regions: imbl::HashMap<crate::kernel::SharedMemory, CodeRegionRef>,
    /// The recorded point at which each scalar local first held each integer
    /// value, keyed like the locals' held-term index by the value's
    /// fingerprint and the local's name. A value no nearer state names is
    /// spelled `at(point, local)` from here in one lookup. Entries are made
    /// from the locals each insert changed, and checked against the point's
    /// state when read.
    value_points:
        crate::persistent::PersistentMap<(u64, crate::kernel::BindingName), ProgramPointSelector>,
    /// The recorded point at which each local first held a pointer into
    /// each block, keyed by the block and the local's name: a pointer no
    /// nearer state names is spelled at such a point, from that local.
    /// Filled and checked as `value_points` is.
    pointer_points: crate::persistent::PersistentMap<
        (crate::kernel::AddressBase, crate::kernel::BindingName),
        ProgramPointSelector,
    >,
    /// Allocation results keep the region that introduced them, independently
    /// of later pointer reads or assignments to the result local.
    allocation_results: crate::persistent::PersistentMap<crate::kernel::Address, CodeRegionRef>,
    /// Values produced at call exits, independent of destination locals.
    call_results: RecordedCallResults,
    /// Prelowered result steps retain their result table at each citable
    /// state. An `at` expression selects a table by its program point.
    call_result_snapshots: imbl::OrdMap<ProgramPointSelector, RecordedCallResults>,
    /// The points inside a loop with several ways out, by the loop and its
    /// ways out: after the loop such a name has no one state.
    ambiguous_exit_points:
        crate::persistent::PersistentMap<ProgramPointSelector, AmbiguousExitPoint>,
    /// The points a branch join dropped, by why: recorded on one arm only,
    /// or by both arms each at its own state. A read of one after the join
    /// is refused naming the join, not as a point never reached.
    join_dropped_points: crate::persistent::PersistentMap<ProgramPointSelector, JoinDroppedPoint>,
    stepped_loops: SteppedLoops,
    call_result_points: crate::persistent::PersistentMap<(RecordedScalar, usize), ()>,
    /// A typed program expression must lower to the recorded carrier as well as the word.
    machine_call_results: crate::persistent::PersistentMap<(StoredProgramValue, usize), ()>,
    read_event_results: crate::persistent::PersistentMap<(usize, usize), RetainedProgramValue>,
    read_event_counts: crate::persistent::PersistentMap<usize, usize>,
    read_event_names: ReadEventNames<StoredProgramValue>,
    read_event_scalar_names: ReadEventNames<RecordedScalar>,
    read_event_pointer_names: ReadEventNames<crate::kernel::Address>,
    /// The call that produced each algebraic value a call returned, a Rust
    /// enum's: the value is spelled `<region>.result`.
    algebraic_call_results: crate::persistent::PersistentMap<StoredProgramValue, usize>,
    /// The call that produced each pointer a call returned, by the
    /// pointer's address: the value is spelled `<region>.result`, which
    /// lowers to the exact returned value.
    pointer_call_results: crate::persistent::PersistentMap<crate::kernel::Address, usize>,
    /// Each exited loop's pass count, the head's `iterations`, which the
    /// facts past the loop state over: spelled `loop(i).iterations`.
    loop_iterations: crate::persistent::PersistentMap<usize, crate::kernel::KernelTerm>,
    /// The loop whose pass count each variable is: one lookup spells it.
    loop_iteration_variables: crate::persistent::PersistentMap<crate::kernel::Variable, usize>,
    /// The locals of the state inserted last, against which the next insert
    /// finds the locals it changed.
    last_locals: Option<crate::kernel::LocalEnvironment>,
    /// The recorded points at which a memory cell came to hold each integer
    /// value, keyed by the value's held-term fingerprint and then newest
    /// first (by the count of entries made before, subtracted from the
    /// largest count): a value no nearer state names is spelled in such a
    /// point's state, as the field or element it is there. Filled from the
    /// cells each insert's memory changed; whether the point's state spells
    /// the value is the reader's check.
    cell_points: crate::persistent::PersistentMap<(u64, usize), ProgramPointSelector>,
    /// The cells that came to hold each integer value at a recorded point,
    /// keyed as `cell_points` and then by the value's read identity when it
    /// is a read (the fingerprint keys every read alike; the kernel's
    /// `held_read_key_hash`), newest first. Filled from the same changed
    /// cells; within a point, local cells are entered after others, so a
    /// value a local object holds is found at the local's cell even where
    /// the point also wrote it elsewhere, such as the block it was copied
    /// from. A local aggregate's field is placed by this cell; whether the
    /// spelled state still holds the value there is the reader's check.
    holding_cells:
        crate::persistent::PersistentMap<(u64, Option<u64>, usize), crate::kernel::Address>,
    /// The memory of the state inserted last, against which the next insert
    /// finds the cells it changed.
    last_memory: Option<crate::kernel::SymbolicMemory>,
    /// The proof's resource instance names in scope on this path now. A
    /// binding inserts its name as it takes effect; a block's end restores
    /// the enclosing scope's map.
    scope_names: ProofScopeNames,
    /// The names in scope at each recorded point, as `scope_names` stood
    /// when the point was recorded: `at(point, name.field)` reads a name
    /// whose block has ended through the point's entry here.
    scope_at: imbl::OrdMap<ProgramPointSelector, ProofScopeNames>,
}

/// The recorded transition a mint is named at, with what ranks it against
/// another transition that also made the mint.
#[derive(Clone, Debug, PartialEq, Eq)]
struct MintName {
    rank: MintNameRank,
    selector: ProgramPointSelector,
}

/// Lower ranks name a mint first, whatever the recording order: the
/// transition that made fewer mints (one inside another makes no more than
/// it); then a loop's own head or exit over the region of its statement;
/// then the later region in executable preorder, which for two regions that
/// made exactly the same mints is the one inside the other.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct MintNameRank {
    made: usize,
    loop_point: std::cmp::Reverse<bool>,
    region: std::cmp::Reverse<usize>,
}

/// Resource instance names in a proof scope: each name's instance and the
/// resource it is, and the name each instance is bound under. Persistent, so
/// recording a point's scope is one clone.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ProofScopeNames {
    names: crate::persistent::PersistentMap<String, (crate::kernel::InstanceId, String)>,
    /// The name each instance in scope is bound under: the latest binding
    /// that named it, while that name still names it.
    binders: crate::persistent::PersistentMap<crate::kernel::InstanceId, String>,
    /// Each name's earlier values, which `shadowed(k, name)` reads: the
    /// instance value the name named just before each binding that changed
    /// it, by the name and that binding's ordinal (from 1).
    shadows: crate::persistent::PersistentMap<
        (String, u32),
        std::sync::Arc<crate::kernel::ResourceInstance>,
    >,
    /// How many bindings have changed each name's value.
    depth: crate::persistent::PersistentMap<String, u32>,
    /// The name and ordinal each shadowed value is kept under, by the mint
    /// that made the instance value.
    by_mint: crate::persistent::PersistentMap<crate::kernel::model_fields::MintId, (String, u32)>,
}

/// Why `shadowed(k, name)` names no value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ShadowedGap {
    /// `name` has been bound with a new value only `bound` times here.
    TooDeep { bound: u32 },
    /// `k` is 0: `shadowed(0, name)` is the name itself.
    Zero,
}

impl ProofScopeNames {
    /// The instance and resource `name` names here.
    pub(crate) fn get(&self, name: &str) -> Option<&(crate::kernel::InstanceId, String)> {
        self.names.get(name)
    }

    /// The name `identity` is bound under here.
    pub(crate) fn name_of(&self, identity: crate::kernel::InstanceId) -> Option<&str> {
        self.binders.get(&identity).map(String::as_str)
    }

    /// Binds `name` to `identity` of `resource`. A name rebound to another
    /// instance no longer names its earlier one.
    pub(crate) fn insert(
        &mut self,
        name: String,
        (identity, resource): (crate::kernel::InstanceId, String),
    ) {
        if let Some((earlier, _)) = self.names.get(&name)
            && *earlier != identity
            && self
                .binders
                .get(earlier)
                .is_some_and(|bound| *bound == name)
        {
            let earlier = *earlier;
            self.binders.remove(&earlier);
        }
        self.binders.insert(identity, name.clone());
        self.names.insert(name, (identity, resource));
    }

    /// Records that a binding of `name` replaced the instance value it named,
    /// `earlier`. Three keyed inserts.
    pub(crate) fn shadow(&mut self, name: &str, earlier: crate::kernel::ResourceInstance) {
        let ordinal = self.depth.get(name).copied().unwrap_or(0) + 1;
        if let Some(mint) = earlier
            .introduction()
            .and_then(|introduced| introduced.mint_id)
        {
            self.by_mint.insert(mint, (name.to_string(), ordinal));
        }
        self.shadows
            .insert((name.to_string(), ordinal), std::sync::Arc::new(earlier));
        self.depth.insert(name.to_string(), ordinal);
    }

    /// The value `name` named before its `k`-th latest binding: two keyed
    /// lookups.
    pub(crate) fn shadowed(
        &self,
        k: u32,
        name: &str,
    ) -> Result<&std::sync::Arc<crate::kernel::ResourceInstance>, ShadowedGap> {
        if k == 0 {
            return Err(ShadowedGap::Zero);
        }
        let bound = self.depth.get(name).copied().unwrap_or(0);
        if k > bound {
            return Err(ShadowedGap::TooDeep { bound });
        }
        self.shadows
            .get(&(name.to_string(), bound + 1 - k))
            .ok_or(ShadowedGap::TooDeep { bound })
    }

    /// The `(k, name)` that spells, here, the shadowed instance value `mint`
    /// made, with that value: one keyed lookup, then the history lookup.
    pub(crate) fn shadowed_by_mint(
        &self,
        mint: crate::kernel::model_fields::MintId,
    ) -> Option<(u32, &str, &std::sync::Arc<crate::kernel::ResourceInstance>)> {
        let (name, ordinal) = self.by_mint.get(&mint)?;
        let depth = *self.depth.get(name.as_str())?;
        let instance = self.shadows.get(&(name.clone(), *ordinal))?;
        Some((depth + 1 - ordinal, name, instance))
    }

    #[cfg(test)]
    pub(crate) fn shares_root_with(&self, other: &Self) -> bool {
        self.names.shares_root_with(&other.names) && self.binders.shares_root_with(&other.binders)
    }

    #[cfg(test)]
    pub(crate) fn lookup_comparisons(&self, name: &str) -> usize {
        self.names.lookup_comparisons(&name.to_string())
    }

    /// The comparisons `shadowed(k, name)` makes in the history maps.
    #[cfg(test)]
    pub(crate) fn shadowed_lookup_comparisons(&self, k: u32, name: &str) -> usize {
        let depth = self.depth.get(name).copied().unwrap_or(0);
        self.depth.lookup_comparisons(&name.to_string())
            + self
                .shadows
                .lookup_comparisons(&(name.to_string(), depth + 1 - k))
    }

    /// The comparisons `shadowed_by_mint(mint)` makes in the history maps.
    #[cfg(test)]
    pub(crate) fn shadowed_by_mint_comparisons(
        &self,
        mint: crate::kernel::model_fields::MintId,
    ) -> usize {
        let Some((name, ordinal)) = self.by_mint.get(&mint) else {
            return self.by_mint.lookup_comparisons(&mint);
        };
        self.by_mint.lookup_comparisons(&mint)
            + self.depth.lookup_comparisons(name)
            + self.shadows.lookup_comparisons(&(name.clone(), *ordinal))
    }
}

/// A recorded region's entry and exit points, by identity.
type RecordedSpan = (
    crate::kernel::program_point::ProgramPointId,
    crate::kernel::program_point::ProgramPointId,
);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LoopLabels {
    loops: BTreeMap<String, usize>,
    preferred: BTreeMap<usize, String>,
}

struct RecordedStateVersion {
    root: Option<std::sync::Arc<RecordedStateNode>>,
    history: Option<std::sync::Arc<RecordedStateChange>>,
    origin: std::sync::Arc<()>,
}

struct RecordedInterfaceHistory {
    root: Option<std::sync::Arc<RecordedStateNode>>,
    call_result_snapshots: imbl::OrdMap<ProgramPointSelector, RecordedCallResults>,
}

impl Default for RecordedStates {
    fn default() -> Self {
        Self {
            entry_separation_sources: None,
            unnamed_entry_resource_calls: None,
            effect_log: imbl::Vector::new(),
            effect_gaps: imbl::Vector::new(),
            effect_offsets: imbl::OrdMap::new(),
            footprint_values: std::sync::Arc::new(std::sync::Mutex::new(
                std::collections::HashMap::new(),
            )),
            version: std::sync::Arc::new(RecordedStateVersion {
                root: None,
                history: None,
                origin: std::sync::Arc::new(()),
            }),
            interface_history: None,
            loop_labels: None,
            source_layout: None,
            point_names: imbl::HashMap::new(),
            span_regions: imbl::HashMap::new(),
            exit_spans: imbl::HashMap::new(),
            region_points: imbl::HashMap::new(),
            mint_transitions: imbl::HashMap::new(),
            proof_mint_points: imbl::HashMap::new(),
            proof_resource_points: imbl::HashMap::new(),
            reference_views: imbl::HashMap::new(),
            view_bindings: imbl::HashMap::new(),
            memory_points: imbl::OrdMap::new(),
            writing_regions: imbl::HashMap::new(),
            value_points: crate::persistent::PersistentMap::default(),
            pointer_points: crate::persistent::PersistentMap::default(),
            allocation_results: crate::persistent::PersistentMap::default(),
            call_results: RecordedCallResults::default(),
            call_result_snapshots: imbl::OrdMap::new(),
            ambiguous_exit_points: crate::persistent::PersistentMap::default(),
            join_dropped_points: crate::persistent::PersistentMap::default(),
            stepped_loops: SteppedLoops::default(),
            call_result_points: crate::persistent::PersistentMap::default(),
            machine_call_results: Default::default(),
            read_event_results: Default::default(),
            read_event_counts: Default::default(),
            read_event_names: Default::default(),
            read_event_scalar_names: Default::default(),
            read_event_pointer_names: Default::default(),
            algebraic_call_results: crate::persistent::PersistentMap::default(),
            pointer_call_results: crate::persistent::PersistentMap::default(),
            loop_iterations: crate::persistent::PersistentMap::default(),
            loop_iteration_variables: crate::persistent::PersistentMap::default(),
            last_locals: None,
            cell_points: crate::persistent::PersistentMap::default(),
            holding_cells: crate::persistent::PersistentMap::default(),
            last_memory: None,
            scope_names: ProofScopeNames::default(),
            scope_at: imbl::OrdMap::new(),
        }
    }
}

#[derive(Clone)]
struct RecordedStateNode {
    selector: ProgramPointSelector,
    state: Option<ExecutionState>,
    left: Option<std::sync::Arc<RecordedStateNode>>,
    right: Option<std::sync::Arc<RecordedStateNode>>,
    height: u8,
}

/// Whether `state` holds instance `identity` as made by `mint`: one lookup.
fn holds_mint(
    state: &ExecutionState,
    identity: crate::kernel::InstanceId,
    mint: crate::kernel::model_fields::MintId,
) -> bool {
    state
        .resource_instance_at_path(identity, &[])
        .and_then(crate::kernel::ResourceInstance::introduction)
        .is_some_and(|held| held.mint_id == Some(mint))
}

/// One persistent map mutation. Proof branches share their complete prefix;
/// an audited join can therefore visit only the keys changed in either arm
/// instead of intersecting every state accumulated by the project.
#[derive(Clone)]
struct RecordedStateChange {
    selector: ProgramPointSelector,
    parent: Option<std::sync::Arc<RecordedStateChange>>,
}

/// The history is one node per recorded change, so a proof that steps a few
/// thousand statements owns a chain that long. Dropping it through the
/// derived `Drop` recurses once per node and overflowed the 8 MB main thread
/// of `click verify` at about 6,000 recorded steps, well inside the budget an
/// implicit proof may spend; the test harness only hid it behind a 64 MB
/// worker. The chain is unlinked here instead, node by node, for as long as
/// this drop holds the last reference to the next one; a node another
/// version still shares stops the walk and is dropped by that version later.
impl Drop for RecordedStateChange {
    fn drop(&mut self) {
        let mut next = self.parent.take();
        while let Some(node) = next {
            next = match std::sync::Arc::try_unwrap(node) {
                Ok(mut node) => node.parent.take(),
                Err(_) => None,
            };
        }
    }
}

#[cfg(test)]
thread_local! {
    static RECORDED_STATE_NODE_ALLOCATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn recorded_state_node_allocations() -> usize {
    RECORDED_STATE_NODE_ALLOCATIONS.with(std::cell::Cell::get)
}

/// Why `at(P, X)` reads no instance `X` at `P`'s recorded state.
pub(in crate::surface) enum PointInstanceGap<'s> {
    /// No state the term can read holds or retired `X`.
    NotOwned,
    /// `X` is the current state's instance, introduced after `P`.
    NotYet(&'s crate::kernel::ResourceInstance),
}

/// The instance `identity` that `at(P, X)` reads in `P`'s recorded state
/// `at_point`, with `current` the state the term is read in: the instance
/// `at_point` holds, else [`unheld_point_instance`]. Lowering and raising
/// both read a point-scoped instance here, so a raised `at(P, X)` names the
/// instance lowering reads. Each case is one lookup.
pub(in crate::surface) fn point_instance<'s>(
    at_point: &'s ExecutionState,
    current: Option<&'s ExecutionState>,
    identity: crate::kernel::InstanceRef,
) -> Result<&'s crate::kernel::ResourceInstance, PointInstanceGap<'s>> {
    match at_point.resource_instance_at_path(identity, &[]) {
        Some(instance) => Ok(instance),
        None => unheld_point_instance(at_point, current, identity),
    }
}

/// The instance `identity` a term reads at a point whose recorded state
/// `at_point` does not hold it: where it was retired at or before the point,
/// the value it last held; else, where it was introduced at the point's
/// program point after the state was recorded (by a loop head, a join,
/// refinement or a contract entry; a call's instance exists only after the
/// call), its current value in `current`. Each case is one lookup.
pub(in crate::surface) fn unheld_point_instance<'s>(
    at_point: &'s ExecutionState,
    current: Option<&'s ExecutionState>,
    identity: crate::kernel::InstanceRef,
) -> Result<&'s crate::kernel::ResourceInstance, PointInstanceGap<'s>> {
    if let Some(instance) = at_point.retired_resource_instance(identity) {
        return Ok(instance);
    }
    let Some(instance) = current.and_then(|current| {
        current
            .resource_instance_fields(identity)
            .or_else(|| current.retired_resource_instance(identity))
    }) else {
        return Err(PointInstanceGap::NotOwned);
    };
    // A call's mint records the call's entry, but the instance exists only
    // after the call; every other mint's point is where the instance exists.
    if instance.introduction().is_some_and(|introduced| {
        Some(introduced.point) == at_point.program_point_id()
            && !matches!(
                introduced.minted_by,
                crate::kernel::model_fields::ModelMint::CallReturn { .. }
                    | crate::kernel::model_fields::ModelMint::Produced { .. }
            )
    }) {
        return Ok(instance);
    }
    Err(PointInstanceGap::NotYet(instance))
}

impl RecordedStates {
    /// Puts `name` in the path's current proof scope, naming `identity` of
    /// `resource`, where a binding takes effect.
    pub(crate) fn bind_scope_name(
        &mut self,
        name: &str,
        identity: crate::kernel::InstanceId,
        resource: &str,
    ) {
        self.scope_names
            .insert(name.to_string(), (identity, resource.to_string()));
    }

    /// Puts the instances a call step or tactic application produces in
    /// the path's proof scope under their `let` names. They take effect
    /// before the step runs, so the points it records have them in scope.
    pub(crate) fn bind_produced_scope_names(&mut self, produced: &[CallBinderBinding]) {
        for binding in produced {
            crate::instrumentation::record_deterministic_work(1);
            if let (Some(identity), Some(resource)) =
                (binding.identity().instance(), binding.family())
                && !binding.instance().contains('.')
            {
                self.bind_scope_name(binding.instance(), identity, resource);
            }
        }
    }

    /// After a call step or tactic application, keeps the earlier value of
    /// each of the step's binders, `names`, whose instance value the step
    /// replaced, for `shadowed(k, name)`. `scope_before` and `before` are the
    /// scope and state the step started from, `after` the state it made.
    /// One scope lookup and one instance lookup per binder of the step,
    /// whatever else the scope or state holds. Consumption alone, with no
    /// new value under the name, is not a binding.
    pub(crate) fn record_shadowed_binders<'a>(
        &mut self,
        names: impl IntoIterator<Item = &'a str>,
        scope_before: &ProofScopeNames,
        before: &crate::kernel::ExecutionState,
        after: &crate::kernel::ExecutionState,
    ) {
        for name in names {
            crate::instrumentation::record_deterministic_work(1);
            if name.contains('.') {
                continue;
            }
            let Some((earlier_identity, _)) = scope_before.get(name) else {
                continue;
            };
            let Some(earlier) = before
                .resource_instance_at_path(*earlier_identity, &[])
                .or_else(|| before.retired_resource_instance(*earlier_identity))
            else {
                continue;
            };
            let Some((identity, _)) = self.scope_names.get(name) else {
                continue;
            };
            let Some(now) = after.resource_instance_at_path(*identity, &[]) else {
                continue;
            };
            let mint = |instance: &crate::kernel::ResourceInstance| {
                instance
                    .introduction()
                    .and_then(|introduced| introduced.mint_id)
            };
            if *identity == *earlier_identity && mint(now) == mint(earlier) && now == earlier {
                continue;
            }
            self.scope_names.shadow(name, earlier.clone());
        }
    }

    /// The path's current proof scope, for a block to restore at its end.
    pub(crate) fn scope_names(&self) -> &ProofScopeNames {
        &self.scope_names
    }

    /// Restores the proof scope a block began in, as the block ends.
    pub(crate) fn restore_scope_names(&mut self, names: ProofScopeNames) {
        self.scope_names = names;
    }

    /// The instance and resource `name` named in the proof scope at the
    /// recorded point `selector`.
    pub(crate) fn scope_name_at(
        &self,
        selector: &ProgramPointSelector,
        name: &str,
    ) -> Option<&(crate::kernel::InstanceId, String)> {
        let selector = self.recorded_spelling(selector.clone());
        self.scope_at.get(&selector)?.get(name)
    }

    /// The name `identity` was bound under in the proof scope at the
    /// recorded point `selector`.
    pub(crate) fn scope_binder_at(
        &self,
        selector: &ProgramPointSelector,
        identity: crate::kernel::InstanceId,
    ) -> Option<&str> {
        let selector = self.recorded_spelling(selector.clone());
        self.scope_at.get(&selector)?.name_of(identity)
    }

    fn record_effect(&mut self, effect: Option<&std::sync::Arc<crate::kernel::RegionFootprint>>) {
        if let Some(effect) = effect {
            let gap = self.effect_log.back().is_some_and(|previous| {
                let crate::kernel::Resource::Footprint(previous) = previous else {
                    unreachable!()
                };
                crate::kernel::intern_memory_ref(&previous.after)
                    != crate::kernel::intern_memory_ref(&effect.before)
                    || !previous
                        .after_resources
                        .shares_storage_with(&effect.before_resources)
            });
            self.effect_gaps
                .push_back(self.effect_gaps.back().copied().unwrap_or(0) + usize::from(gap));
            self.effect_log
                .push_back(crate::kernel::Resource::Footprint(effect.clone()));
        }
    }

    /// The one recorded effect among `effects` that is not an empty step,
    /// when there is exactly one and it is complete. An empty step records
    /// no member and leaves memory and resources unchanged.
    fn single_effect_among_no_ops(
        effects: &imbl::Vector<crate::kernel::Resource>,
    ) -> Option<&std::sync::Arc<crate::kernel::RegionFootprint>> {
        let mut found = None;
        for effect in effects {
            crate::instrumentation::record_deterministic_work(1);
            let crate::kernel::Resource::Footprint(effect) = effect else {
                return None;
            };
            let empty = effect.complete
                && effect.members.is_empty()
                && crate::kernel::intern_memory_ref(&effect.before)
                    == crate::kernel::intern_memory_ref(&effect.after)
                && effect
                    .before_resources
                    .shares_storage_with(&effect.after_resources);
            if empty {
                continue;
            }
            if found.is_some() || !effect.complete {
                return None;
            }
            found = Some(effect);
        }
        found
    }

    fn footprint(&self, region: &CodeRegionRef) -> Result<crate::kernel::Resource, String> {
        // A source path that names no point says why, as `at` and
        // `step_until` do, before its spelling is looked up.
        self.source_point(&ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Entry,
        })?;
        let before = self.recorded_spelling(ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Entry,
        }));
        let after = self.recorded_spelling(ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Exit,
        }));
        let start = *self
            .effect_offsets
            .get(&before)
            .ok_or("region footprint requires a recorded entry")?;
        let end = *self
            .effect_offsets
            .get(&after)
            .ok_or("region footprint requires a recorded exit")?;
        if start > end {
            return Err("region footprint endpoints belong to different executions".into());
        }
        let before_state = self.get(&before).ok_or("missing footprint entry")?;
        let after_state = self.get(&after).ok_or("missing footprint exit")?;
        let memory_is = |a: &crate::kernel::SymbolicMemory, b: &crate::kernel::SymbolicMemory| {
            crate::kernel::intern_memory_ref(a) == crate::kernel::intern_memory_ref(b)
        };
        let covered = if start == end {
            memory_is(before_state.memory(), after_state.memory())
                && before_state
                    .resources()
                    .shares_storage_with(after_state.resources())
        } else {
            match (self.effect_log.get(start), self.effect_log.get(end - 1)) {
                (
                    Some(crate::kernel::Resource::Footprint(first)),
                    Some(crate::kernel::Resource::Footprint(last)),
                ) => {
                    memory_is(before_state.memory(), &first.before)
                        && memory_is(after_state.memory(), &last.after)
                        && before_state
                            .resources()
                            .shares_storage_with(&first.before_resources)
                        && after_state
                            .resources()
                            .shares_storage_with(&last.after_resources)
                        && self.effect_gaps.get(start) == self.effect_gaps.get(end - 1)
                }
                _ => false,
            }
        };
        if !covered {
            return Err("region footprint is not recorded across this execution boundary".into());
        }
        // A single atomic effect already is the execution-produced descriptor.
        // Keep its identity so its published containment fact names this term.
        if end == start + 1
            && let Some(crate::kernel::Resource::Footprint(effect)) = self.effect_log.get(start)
        {
            return Ok(crate::kernel::Resource::Footprint(effect.clone()));
        }
        let key = (
            before.clone(),
            after.clone(),
            start,
            end,
            end.checked_sub(1)
                .and_then(|i| self.effect_log.get(i).cloned()),
            crate::kernel::intern_memory_ref(before_state.memory()),
            crate::kernel::intern_memory_ref(after_state.memory()),
        );
        if let Some(value) = self.footprint_values.lock().unwrap().get(&key) {
            return Ok(value.clone());
        }
        let mut members = self.effect_log.clone().split_off(start);
        members.truncate(end - start);
        // A state comparison cannot establish that an unrecorded region had
        // no effects: a write may restore the same value. Only the matching
        // producer's atomic region is currently a complete footprint.
        let complete = match (&before, &after, members.front()) {
            (
                ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Region(a),
                    ..
                }),
                ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Region(b),
                    ..
                }),
                Some(crate::kernel::Resource::Footprint(effect)),
            ) => a == b && members.len() == 1 && effect.source == format!("region({a}).footprint"),
            _ => false,
        };
        // A recorded atomic effect that writes nothing and leaves memory and
        // resources as they were adds nothing to a statement's footprint, so
        // a statement whose other effects are all such steps is its one
        // complete effect (a store into owned global storage records an
        // empty step before its write). It names that effect's own
        // descriptor, as the effect's region does, so both spellings lower to
        // one footprint and the footprint raises back to that region.
        if !complete && let Some(effect) = Self::single_effect_among_no_ops(&members) {
            let value = crate::kernel::Resource::Footprint(effect.clone());
            self.footprint_values
                .lock()
                .unwrap()
                .insert(key, value.clone());
            return Ok(value);
        }
        let value = crate::kernel::Resource::Footprint(crate::kernel::RegionFootprint::sequence(
            format!(
                "{}.footprint",
                diagnostics::describe_code_region_ref(region)
            ),
            self.get(&before).ok_or("missing footprint entry")?,
            self.get(&after).ok_or("missing footprint exit")?,
            members,
            complete,
        ));
        self.footprint_values
            .lock()
            .unwrap()
            .insert(key, value.clone());
        Ok(value)
    }

    fn new() -> Self {
        Self::default()
    }

    /// The abstract interface can read its target and shared recorded states.
    /// Its target is only a lowering input. Publication at the continuation
    /// adds the checked successor to the ordinary indexes once.
    fn for_branch_interface(
        &self,
        common: &Self,
        target: &ProgramPointRef,
        state: &ExecutionState,
    ) -> Self {
        let selector = self.recorded_spelling(target.clone().into());
        let mut records = Self {
            version: std::sync::Arc::new(RecordedStateVersion {
                root: Some(recorded_state_node(
                    selector.clone(),
                    Some(state.clone()),
                    None,
                    None,
                )),
                history: None,
                origin: std::sync::Arc::new(()),
            }),
            interface_history: Some(std::sync::Arc::new(RecordedInterfaceHistory {
                root: common.version.root.clone(),
                call_result_snapshots: common.call_result_snapshots.clone(),
            })),
            loop_labels: self.loop_labels.clone(),
            source_layout: self.source_layout.clone(),
            stepped_loops: self.stepped_loops.clone(),
            loop_iterations: self.loop_iterations.clone(),
            loop_iteration_variables: self.loop_iteration_variables.clone(),
            // Shared states retain their own binding scopes.
            scope_names: self.scope_names.clone(),
            scope_at: common.scope_at.clone(),
            ..Self::new()
        };
        records.effect_offsets.insert(selector.clone(), 0);
        if records.records_call_snapshots() {
            records.set_call_result_snapshot(&selector, Some(RecordedCallResults::default()));
        }
        records
    }

    fn get<K: RecordedStateKey + ?Sized>(&self, key: &K) -> Option<&ExecutionState> {
        if self.loop_labels.is_some() || key.is_source_path() {
            let selector = self.recorded_spelling(key.to_selector());
            return self.get_exact(&selector);
        }
        self.get_exact(key)
    }

    /// Resolves statement paths through `layout`, the function's own.
    fn with_source_layout(mut self, layout: lowering::SourceExecutionLayout) -> Self {
        self.source_layout = Some(layout);
        self
    }

    /// The `region(N)` point a path through the statements as written names.
    fn source_point(&self, point: &ProgramPointRef) -> Result<ProgramPointRef, String> {
        let CodeRegionRef::Path(steps) = &point.region else {
            return Ok(point.clone());
        };
        // A table built for a fixed-state proof inside the function may not
        // carry the layout; the function being checked is the same one.
        let fallback;
        let layout = match &self.source_layout {
            Some(layout) => layout,
            None => {
                fallback = diagnostics::spelling_layout().ok_or(
                    "`statement(i)` regions name points of a function body being executed",
                )?;
                &fallback
            }
        };
        Ok(ProgramPointRef {
            region: CodeRegionRef::Region(layout.source_path_region(steps, point.kind)?),
            kind: point.kind,
        })
    }

    /// The exit point of the call region `region` names, recorded as its
    /// `region(N)`, and the local that call assigns its result to: what
    /// `<region>.result` reads.
    pub(crate) fn region_result(
        &self,
        region: &CodeRegionRef,
    ) -> Result<(ProgramPointRef, crate::kernel::BindingName), String> {
        let fallback;
        let layout = match &self.source_layout {
            Some(layout) => layout,
            None => {
                fallback = diagnostics::spelling_layout()
                    .ok_or("`.result` names a region of a function body being executed")?;
                &fallback
            }
        };
        let (index, local) = layout.region_result_local(region)?;
        Ok((
            ProgramPointRef {
                region: CodeRegionRef::Region(index),
                kind: ProgramPointKind::Exit,
            },
            local.clone(),
        ))
    }

    fn result_region_index(&self, region: &CodeRegionRef) -> Result<usize, String> {
        match region {
            CodeRegionRef::Region(index) => Ok(*index),
            CodeRegionRef::Path(steps) => self
                .source_layout
                .clone()
                .or_else(diagnostics::spelling_layout)
                .ok_or("`.result` requires a function execution")?
                .source_path_region(steps, ProgramPointKind::Exit),
            _ => Err("`.result` names a call's region".into()),
        }
    }

    fn read_event_region(&self, index: usize, event: usize) -> CodeRegionRef {
        let mut steps = self
            .source_layout
            .as_ref()
            .and_then(|layout| layout.source_path_spelling(index, ProgramPointKind::Exit))
            .unwrap_or_else(|| vec![SourcePathStep::Region(index)]);
        steps.push(SourcePathStep::ReadEvent(event));
        CodeRegionRef::Path(steps)
    }

    fn add_read_event_name<T: Ord + Clone>(
        names: &mut ReadEventNames<T>,
        value: &T,
        event: (usize, usize),
    ) {
        let events = names
            .get(value)
            .cloned()
            .unwrap_or_default()
            .with_value(event);
        names.insert(value.clone(), events);
    }

    fn remove_read_event_name<T: Ord + Clone>(
        names: &mut ReadEventNames<T>,
        value: &T,
        event: (usize, usize),
    ) {
        let Some(events) = names.get(value) else {
            return;
        };
        let events = events.without_value(&event);
        if events.is_empty() {
            names.remove(value);
        } else {
            names.insert(value.clone(), events);
        }
    }

    fn record_read_events(&mut self, index: usize, facts: &crate::kernel::ExecutionFacts) {
        self.record_read_retained_event_values(
            index,
            facts.iter().filter_map(|fact| {
                crate::instrumentation::record_deterministic_work(1);
                fact.volatile_read_retained_result().cloned()
            }),
        );
    }

    fn record_read_event_values<'a>(
        &mut self,
        index: usize,
        values: impl Iterator<Item = &'a ProgramValue>,
    ) {
        self.record_read_retained_event_values(index, values.map(|value| value.clone().into()));
    }

    fn read_scalar_key(value: &RetainedProgramValue) -> Option<RecordedScalar> {
        use crate::kernel::{KernelType, MachineOperandView};

        let value = value.value();
        if let Some((_, word)) = value.written_machine() {
            return Some(RecordedScalar::of(word));
        }
        written_program_bool(value)
            .or_else(|| {
                value
                    .shared()
                    .filter(|root| root.ty() == &KernelType::Bool)
                    .map(MachineOperandView::Shared)
            })
            .map(RecordedScalar::of)
    }

    fn call_scalar_key(value: &RetainedProgramValue) -> Option<RecordedScalar> {
        Self::read_scalar_key(value).or_else(|| {
            let written = match value.value() {
                crate::kernel::ExecutionValue::Native(input) => Some(input),
                crate::kernel::ExecutionValue::Shared(root) => {
                    root.written_argument().and_then(|arg| arg.program_input())
                }
            };
            let value @ ProgramValue::PointerInteger(_) = written? else {
                return None;
            };
            let (_, word) = value.numeric_value().written_integer_operand()?;
            Some(RecordedScalar::of(word))
        })
    }

    fn recorded_algebraic_key(value: &RetainedProgramValue) -> Option<StoredProgramValue> {
        matches!(value.program_type(), ProgramType::Parameter(_)).then(|| value.clone().into())
    }

    fn record_read_retained_event_values(
        &mut self,
        index: usize,
        values: impl Iterator<Item = crate::kernel::ExecutionValue>,
    ) {
        // Only this completed statement's output is visited, never prior facts.
        for event in 0..self.read_event_counts.get(&index).copied().unwrap_or(0) {
            crate::instrumentation::record_deterministic_work(1);
            let key = (index, event);
            if let Some(value) = self.read_event_results.get(&key).cloned() {
                self.read_event_results.remove(&key);
                Self::remove_read_event_name(
                    &mut self.read_event_names,
                    &value.clone().into(),
                    key,
                );
                if let Some(word) = Self::read_scalar_key(&value) {
                    Self::remove_read_event_name(&mut self.read_event_scalar_names, &word, key);
                } else if let Some(pointer) = value.value().pointer() {
                    Self::remove_read_event_name(
                        &mut self.read_event_pointer_names,
                        pointer.address(),
                        key,
                    );
                }
            }
        }
        let mut count = 0;
        for value in values {
            crate::instrumentation::record_deterministic_work(1);
            let key = (index, count);
            let retained = RetainedProgramValue::from(value);
            Self::add_read_event_name(&mut self.read_event_names, &retained.clone().into(), key);
            if let Some(word) = Self::read_scalar_key(&retained) {
                Self::add_read_event_name(&mut self.read_event_scalar_names, &word, key);
            } else if let Some(pointer) = retained.value().pointer() {
                Self::add_read_event_name(
                    &mut self.read_event_pointer_names,
                    pointer.address(),
                    key,
                );
            }
            self.read_event_results.insert(key, retained);
            count += 1;
        }
        if count == 0 {
            self.read_event_counts.remove(&index);
        } else {
            self.read_event_counts.insert(index, count);
        }
    }

    fn read_event_values(&self, index: usize) -> impl Iterator<Item = &RetainedProgramValue> {
        (0..self.read_event_counts.get(&index).copied().unwrap_or(0)).map(move |event| {
            self.read_event_results
                .get(&(index, event))
                .expect("recorded read")
        })
    }

    fn read_event_naming_value(&self, value: &ProgramValue) -> Option<CodeRegionRef> {
        self.read_event_naming_stored_value(&value.clone().into())
    }

    fn read_event_naming_stored_value(&self, value: &StoredProgramValue) -> Option<CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        let events = self.read_event_names.get(value)?;
        let &(index, event) = events.iter().rev().find(|key| {
            self.read_event_results.get(*key).is_some_and(|held| {
                same_recorded_machine_value(held, value.retained()) != Some(false)
            })
        })?;
        Some(self.read_event_region(index, event))
    }

    fn read_event_naming_scalar(
        &self,
        value: crate::kernel::MachineOperandView<'_>,
    ) -> Option<CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        let events = self
            .read_event_scalar_names
            .get(&RecordedScalar::of(value))?;
        let &(index, event) = events.iter().rev().find(|key| {
            self.read_event_results
                .get(*key)
                .is_some_and(|held| recorded_scalar_names(held, value))
        })?;
        Some(self.read_event_region(index, event))
    }

    fn read_event_naming_pointer(&self, value: &crate::kernel::Address) -> Option<CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        let &(index, event) = self.read_event_pointer_names.get(value)?.last()?;
        Some(self.read_event_region(index, event))
    }

    fn region_result_value(&self, region: &CodeRegionRef) -> Result<RetainedProgramValue, String> {
        self.region_result_value_at(region, None)
    }

    fn call_results_at(&self, selector: &ProgramPointSelector) -> Option<&RecordedCallResults> {
        crate::instrumentation::record_deterministic_work(1);
        let selector = self.recorded_spelling(selector.clone());
        if let Some(history) = self.interface_history_for(&selector) {
            return history.call_result_snapshots.get(&selector);
        }
        self.call_result_snapshots.get(&selector)
    }

    fn records_call_snapshots(&self) -> bool {
        self.source_layout
            .as_ref()
            .is_some_and(lowering::SourceExecutionLayout::snapshots_step_results)
    }

    fn result_uses_snapshot(&self, index: usize) -> bool {
        self.records_call_snapshots()
            && self.source_layout.as_ref().is_some_and(|layout| {
                layout.call_number(index).is_some()
                    || layout
                        .call_result_local(index)
                        .and_then(crate::kernel::BindingName::local_id)
                        .is_some_and(crate::kernel::LocalBindingId::is_return_place)
            })
    }

    fn region_result_value_at(
        &self,
        region: &CodeRegionRef,
        selector: Option<&ProgramPointSelector>,
    ) -> Result<RetainedProgramValue, String> {
        if let CodeRegionRef::Path(steps) = region
            && let Some((SourcePathStep::ReadEvent(event), parent)) = steps.split_last()
        {
            let index = match parent {
                [SourcePathStep::Region(index)] => *index,
                _ => self.result_region_index(&CodeRegionRef::Path(parent.to_vec()))?,
            };
            return self
                .read_event_results
                .get(&(index, *event))
                .cloned()
                .ok_or_else(|| {
                    format!(
                        "`{}.result` has no recorded volatile read result",
                        diagnostics::describe_code_region_ref(region)
                    )
                });
        }
        let index = self.result_region_index(region)?;
        if let Some(selector) = selector
            && self.result_uses_snapshot(index)
        {
            return self
                .call_results_at(selector)
                .and_then(|results| results.get(&index))
                .cloned()
                .ok_or_else(|| {
                    format!(
                        "`{}.result` has no recorded non-void result at `{}`",
                        diagnostics::describe_code_region_ref(region),
                        diagnostics::describe_program_point_selector(selector)
                    )
                });
        }
        if let Some(result) = self.call_results.get(&index) {
            return Ok(result.clone());
        }
        if self.read_event_counts.get(&index) == Some(&1) {
            return Ok(self
                .read_event_results
                .get(&(index, 0))
                .expect("recorded read")
                .clone());
        }
        if self
            .read_event_counts
            .get(&index)
            .is_some_and(|count| *count > 1)
        {
            return Err("multiple volatile reads: select `.read_event(i).result`".into());
        }
        Err(format!(
            "`{}.result` has no recorded non-void result at this region's exit",
            diagnostics::describe_code_region_ref(region)
        ))
    }

    /// Where this path's change history stands now: `recorded_since` reads
    /// the points recorded after it.
    fn history_mark(&self) -> RecordedHistoryMark {
        RecordedHistoryMark(self.version.history.clone())
    }

    /// The program points this path recorded since `mark`, newest state of
    /// each, with the call results recorded at them: what a loop's exit
    /// carries out of the pass that left, so the proof after the loop can
    /// name the points of that pass. The walk visits the changes made since
    /// `mark` and no others, so it costs what the pass itself recorded.
    fn recorded_since(&self, mark: &RecordedHistoryMark) -> RecordedRegionPoints {
        let mut seen = std::collections::BTreeSet::new();
        let mut points = RecordedRegionPoints::default();
        let mut change = self.version.history.as_ref();
        while let Some(entry) = change {
            if mark
                .0
                .as_ref()
                .is_some_and(|marked| std::sync::Arc::ptr_eq(marked, entry))
            {
                break;
            }
            crate::instrumentation::record_deterministic_work(1);
            if let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Region(index),
                kind,
            }) = &entry.selector
                && seen.insert(entry.selector.clone())
                && let Some(state) = self.get(&entry.selector)
            {
                points.retained_states.push((
                    entry.selector.clone(),
                    state.clone(),
                    self.call_result_snapshots.get(&entry.selector).cloned(),
                ));
                if let Some(scope) = self.scope_at.get(&entry.selector) {
                    points.scopes.push((entry.selector.clone(), scope.clone()));
                }
                if *kind == ProgramPointKind::Exit
                    && let Some(value) = self.call_results.get(index)
                {
                    points.call_results.push((*index, value.clone()));
                }
            }
            change = entry.parent.as_ref();
        }
        points.retained_states.reverse();
        points
    }

    /// Notes that loop `loop_index` has several ways out, which recorded
    /// these points: no one state is each point's after the loop, so none is
    /// recorded here and a read of one is refused naming the paths.
    fn record_ambiguous_exit_points(&mut self, loop_index: usize, paths: &[RecordedRegionPoints]) {
        let mut recorded = BTreeMap::<&ProgramPointSelector, usize>::new();
        for points in paths {
            for (selector, _, _) in &points.retained_states {
                crate::instrumentation::record_deterministic_work(1);
                *recorded.entry(selector).or_insert(0) += 1;
            }
        }
        for (selector, recorded) in recorded {
            self.ambiguous_exit_points.insert(
                selector.clone(),
                AmbiguousExitPoint {
                    loop_index,
                    paths: paths.len(),
                    recorded,
                },
            );
        }
    }

    /// Notes that this path starts a pass of loop `loop_index` by stepping.
    fn enter_stepped_pass(&mut self, loop_index: usize) {
        self.stepped_loops.enter(loop_index);
    }

    /// The loop whose entry `selector` is, as `loop(i).entry` or as its
    /// statement's entry.
    fn entered_loop(&self, selector: &ProgramPointSelector) -> Option<usize> {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region,
            kind: ProgramPointKind::Entry,
        }) = selector
        else {
            return None;
        };
        match region {
            CodeRegionRef::Loop(index) => Some(*index),
            CodeRegionRef::Region(index) => {
                self.source_layout.as_ref()?.loop_index_at_header(*index)
            }
            _ => None,
        }
    }

    /// Why `selector` has no recorded state after a loop that left on
    /// several paths, or after a branch join that dropped it, when that is
    /// the reason.
    fn unavailable_point_refusal(&self, selector: &ProgramPointSelector) -> Option<String> {
        if let Some(loop_index) = self.entered_loop(&self.recorded_spelling(selector.clone()))
            && self.stepped_loops.returned.contains_key(&loop_index)
        {
            let ProgramPointSelector::ProgramPoint(point) = selector;
            return Some(format!(
                "`{}` names no one state: this path stepped a pass of `loop({loop_index})` and came back to its header; name the point before the loop another way, such as the exit of the statement before it",
                crate::surface::diagnostics::describe_program_point_ref(point)
            ));
        }
        if let Some(dropped) = self.join_dropped_points.get(selector) {
            let named = match selector {
                ProgramPointSelector::ProgramPoint(point) => format!(
                    "`{}`",
                    crate::surface::diagnostics::describe_program_point_ref(point)
                ),
            };
            return Some(match dropped {
                JoinDroppedPoint::OneArm => format!(
                    "{named} was recorded inside one arm of a branch, so it is not available after the arms join; read it inside that arm, or state what you need there as a fact both arms prove"
                ),
                JoinDroppedPoint::ArmsDiffer => format!(
                    "both arms of a branch recorded {named}, each on its own path, so after the arms join it is not one point; read it inside each arm, or state what you need there as a fact both arms prove"
                ),
            });
        }
        let AmbiguousExitPoint {
            loop_index,
            paths,
            recorded,
        } = self.ambiguous_exit_points.get(selector)?;
        let ProgramPointSelector::ProgramPoint(point) = selector;
        let named = crate::surface::diagnostics::describe_program_point_ref(point);
        Some(if recorded < paths {
            format!(
                "`loop({loop_index})` can be left on {paths} paths, and only {recorded} of them recorded `{named}`, so after the loop it names no one state; read it inside the loop, or state what you need after the loop as an invariant that also holds where a `break` leaves"
            )
        } else {
            format!(
                "`loop({loop_index})` left on {paths} paths, and each recorded `{named}` at its own state, so after the loop it names no one state; a fact every leaving path states about that point is kept after the loop, so state what you need on each path before it leaves"
            )
        })
    }

    /// Records points another path recorded, as `recorded_since` returned
    /// them.
    fn record_region_points(&mut self, points: &RecordedRegionPoints) {
        for (selector, state, results) in &points.retained_states {
            self.insert(selector.clone(), state.clone());
            self.set_call_result_snapshot(selector, results.clone());
        }
        for (selector, scope) in &points.scopes {
            self.scope_at.insert(selector.clone(), scope.clone());
        }
        for (index, value) in &points.call_results {
            self.record_retained_call_result(*index, Some(value.clone()));
        }
    }

    fn set_call_result_snapshot(
        &mut self,
        selector: &ProgramPointSelector,
        results: Option<RecordedCallResults>,
    ) {
        if let Some(results) = results {
            self.call_result_snapshots.insert(selector.clone(), results);
        } else {
            self.call_result_snapshots.remove(selector);
        }
    }

    /// The result of a contract call is already a value at its effect
    /// point. The caller's local bindings still have their entry values
    /// there, so the call itself is the name of the result storage.
    fn record_result_at_call_point(
        &mut self,
        index: usize,
        kind: ProgramPointKind,
        value: &RetainedProgramValue,
    ) {
        if self.records_call_snapshots() {
            let point = ProgramPointSelector::from(ProgramPointRef {
                region: CodeRegionRef::Region(index),
                kind,
            });
            if let Some(results) = self.call_result_snapshots.get_mut(&point) {
                results.insert(index, value.clone());
            }
        }
    }

    /// Some transition certificates expose the return value separately
    /// from the state recorded at the call's exit.
    fn record_call_transition_result(&mut self, index: usize, value: RetainedProgramValue) {
        self.record_result_at_call_point(index, ProgramPointKind::Effect, &value);
        self.record_result_at_call_point(index, ProgramPointKind::Exit, &value);
        self.record_retained_call_result(index, Some(value));
    }

    fn record_call_result(&mut self, index: usize, value: Option<ProgramValue>) {
        self.record_retained_call_result(index, value.map(RetainedProgramValue::from));
    }

    fn record_retained_call_result(&mut self, index: usize, value: Option<RetainedProgramValue>) {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(previous) = self.call_results.get(&index) {
            if previous.value().written_machine().is_some() {
                self.machine_call_results
                    .remove(&(previous.clone().into(), index));
            }
            if let Some(key) = Self::call_scalar_key(previous) {
                self.call_result_points.remove(&(key, index));
            }
            if let Some(key) = Self::recorded_algebraic_key(previous)
                && self.algebraic_call_results.get(&key) == Some(&index)
            {
                self.algebraic_call_results.remove(&key);
            }
            if let Some(pointer) = previous.value().pointer()
                && self.pointer_call_results.get(pointer.address()) == Some(&index)
            {
                self.pointer_call_results.remove(pointer.address());
            }
        }
        self.call_results.remove(&index);
        if let Some(value) = value.filter(|value| value.program_type() != ProgramType::Void) {
            if value.value().written_machine().is_some() {
                self.machine_call_results
                    .insert((value.clone().into(), index), ());
            }
            if let Some(key) = Self::call_scalar_key(&value) {
                self.call_result_points.insert((key, index), ());
            }
            if let Some(key) = Self::recorded_algebraic_key(&value)
                && self.algebraic_call_results.get(&key).is_none()
            {
                self.algebraic_call_results.insert(key, index);
            }
            if let Some(pointer) = value.value().pointer()
                && self.pointer_call_results.get(pointer.address()).is_none()
            {
                self.pointer_call_results
                    .insert(pointer.address().clone(), index);
            }
            self.call_results.insert(index, value);
        }
    }

    /// The object the call `region` names receives as its by-value
    /// aggregate parameter `name`, with its layout: what
    /// `<region>.parameter(name)` names.
    pub(crate) fn region_parameter(
        &self,
        region: &CodeRegionRef,
        name: &str,
    ) -> Result<(crate::kernel::BindingName, crate::kernel::AggregateLayout), String> {
        let fallback;
        let layout = match &self.source_layout {
            Some(layout) => layout,
            None => {
                fallback = diagnostics::spelling_layout()
                    .ok_or("`.parameter(name)` names a call of a function body being executed")?;
                &fallback
            }
        };
        let (object, aggregate) = layout.region_parameter_object(region, name)?;
        Ok((object.clone(), aggregate.clone()))
    }

    /// The view the call `region` names binds for its reference parameter
    /// `name`, as the binding's exit holds it: what `<region>.parameter(name)`
    /// names for a reference parameter. `None` when `name` is no reference
    /// parameter the call binds. Each step is one keyed lookup: the call's
    /// region, its binding's region, the instance that binding produced.
    pub(crate) fn region_view(
        &self,
        region: &CodeRegionRef,
        name: &str,
    ) -> Option<Result<&crate::kernel::ResourceInstance, String>> {
        let layout = self.source_layout.as_ref()?;
        let index = match region {
            CodeRegionRef::Path(steps) => layout
                .source_path_region(steps, ProgramPointKind::Exit)
                .ok()?,
            CodeRegionRef::Region(index) => *index,
            _ => return None,
        };
        let binding = layout.reference_parameter_binding(index, name)?;
        let refused = || {
            format!(
                "the call at `{}` binds no view for reference parameter `{name}`",
                diagnostics::describe_code_region_ref(region)
            )
        };
        let Some(&identity) = self.reference_views.get(&binding) else {
            return Some(Err(refused()));
        };
        let exit = ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Region(binding),
            kind: ProgramPointKind::Exit,
        });
        Some(
            self.get(&exit)
                .and_then(|state| state.resource_instance_at_path(identity, &[]))
                .ok_or_else(refused),
        )
    }

    /// The call and reference parameter whose binding produced `identity`,
    /// spelled as `<call>.parameter(name)` names it: the inverse of
    /// [`Self::region_view`], by two keyed lookups.
    pub(crate) fn view_parameter(
        &self,
        identity: crate::kernel::InstanceId,
    ) -> Option<(CodeRegionRef, String)> {
        let layout = self.source_layout.as_ref()?;
        let binding = *self.view_bindings.get(&identity)?;
        let (call, name) = layout.reference_parameter_at(binding)?;
        let selector = layout.call_region_source(call)?;
        Some((selector, name.to_string()))
    }

    /// The call region selector, parameter, and layout of a prepared
    /// argument object: it is spelled `<region>.parameter(name)`.
    pub(crate) fn prepared_parameter(
        &self,
        object: &crate::kernel::BindingName,
    ) -> Option<(CodeRegionRef, String, crate::kernel::AggregateLayout)> {
        let fallback;
        let layout = match &self.source_layout {
            Some(layout) => layout,
            None => {
                fallback = diagnostics::spelling_layout()?;
                &fallback
            }
        };
        let (region, parameter, aggregate) = layout.prepared_parameter(object)?;
        Some((region, parameter.to_owned(), aggregate.clone()))
    }

    /// Records the pass count `iterations` of loop `loop_index`'s head,
    /// which the facts of a path past the loop state over.
    pub(crate) fn record_loop_iterations(
        &mut self,
        loop_index: usize,
        iterations: &crate::kernel::IntegerTerm,
    ) {
        let root = crate::kernel::KernelTermImport::default().integer(&iterations.clone().into());
        self.record_loop_iterations_root(loop_index, root);
    }

    pub(crate) fn record_loop_iterations_root(
        &mut self,
        loop_index: usize,
        iterations: crate::kernel::KernelTerm,
    ) {
        if let Some(prior) = self.loop_iterations.get(&loop_index)
            && let crate::kernel::KernelTermNode::Variable(prior) = prior.node()
        {
            self.loop_iteration_variables.remove(prior);
        }
        if let crate::kernel::KernelTermNode::Variable(variable) = iterations.node() {
            self.loop_iteration_variables.insert(*variable, loop_index);
        }
        self.loop_iterations.insert(loop_index, iterations);
    }

    /// The loop whose pass count `variable` is: one lookup.
    pub(crate) fn loop_naming_iterations(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<usize> {
        let index = *self.loop_iteration_variables.get(&variable)?;
        matches!(self.loop_iterations.get(&index).map(|root| root.node()), Some(crate::kernel::KernelTermNode::Variable(held)) if *held == variable)
            .then_some(index)
    }

    /// Resolve just the pass count a written proof argument names.
    fn loop_iterations_named(&self, name: &str) -> Option<crate::kernel::SharedIntegerTerm> {
        let index = loop_iterations_digits(name)?.parse::<usize>().ok()?;
        let root = self.loop_iterations.get(&index)?;
        Some(
            crate::kernel::KernelTermExport::default()
                .integer(root)
                .expect("recorded Integer output"),
        )
    }

    /// Selected diagnostic output; retained loop counts remain common roots.
    pub(crate) fn loop_iteration_bindings(
        &self,
    ) -> impl Iterator<Item = (String, crate::kernel::SharedIntegerTerm)> {
        self.loop_iterations.iter().map(|(index, term)| {
            (
                loop_iterations_spelling(*index),
                crate::kernel::KernelTermExport::default()
                    .integer(term)
                    .expect("recorded Integer output"),
            )
        })
    }

    /// A capture in a recorded state names the call result in that
    /// snapshot. An unqualified capture names the path's current result.
    fn call_capture_expression(
        &self,
        binding: &crate::kernel::BindingName,
        value: &crate::kernel::StoredExecutionValue,
        selector: Option<&ProgramPointSelector>,
    ) -> Option<SyntaxTerm> {
        if !binding
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
        {
            return None;
        }
        let layout = self.source_layout.as_ref()?;
        let (index, source) = layout.call_capture_source(binding)?;
        let results = match selector {
            Some(point) => self.call_results_at(point)?,
            None => &self.call_results,
        };
        let recorded = results.get(&index)?;
        if recorded.program_type() != value.program_type() {
            return None;
        }
        let captured = RetainedProgramValue::from(value.clone().into_value());
        let matches = same_recorded_machine_value(recorded, &captured)
            .unwrap_or_else(|| recorded.old_form() == value.native().as_ref());
        if !matches {
            return None;
        }
        let expression = SyntaxTerm::RegionResult(source);
        Some(match selector {
            Some(selector) => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(expression),
            },
            None => expression,
        })
    }

    /// Each recorded call's result with the source spelling that names it,
    /// `<call>.result`. Diagnostics only.
    pub(in crate::surface) fn call_result_bindings(
        &self,
    ) -> Vec<(String, &crate::kernel::ExecutionValue)> {
        let Some(layout) = self.source_layout.as_ref() else {
            return Vec::new();
        };
        self.call_results
            .iter()
            .filter_map(|(index, value)| {
                let steps = layout.source_path_spelling(*index, ProgramPointKind::Exit)?;
                Some((
                    format!(
                        "{}.result",
                        diagnostics::describe_code_region_ref(&CodeRegionRef::Path(steps))
                    ),
                    value.value(),
                ))
            })
            .collect()
    }

    /// The call that produced the algebraic value `term`: one index lookup.
    fn call_result_naming_algebraic(
        &self,
        term: &crate::kernel::AlgebraicTerm,
    ) -> Option<CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        let key = StoredProgramValue::from(ProgramValue::Parameter(Box::new(term.clone())));
        let index = *self.algebraic_call_results.get(&key)?;
        (Self::recorded_algebraic_key(self.call_results.get(&index)?)? == key)
            .then(|| self.source_call_region(CodeRegionRef::Region(index)))
    }

    /// The call that returned the pointer at `pointer`'s address: one index
    /// lookup, checked against the recorded value.
    fn call_result_naming_pointer(
        &self,
        pointer: &crate::kernel::Address,
    ) -> Option<CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        let index = *self.pointer_call_results.get(pointer)?;
        // A slice result is named only as the slice
        // ([`Self::call_result_naming_slice`]); its data pointer is
        // `R.as_ptr()`, never `R`.
        self.call_results
            .get(&index)?
            .value()
            .pointer()
            .is_some_and(|held| held.address() == pointer && !held.is_wide())
            .then_some(CodeRegionRef::Region(index))
    }

    /// The region whose call returned the slice whose data pointer is
    /// `data` (`design/rust-slice-values.md`, step 3c-i), with that slice.
    pub(crate) fn call_result_naming_slice(
        &self,
        data: &crate::kernel::Address,
    ) -> Option<(CodeRegionRef, crate::kernel::Pointer)> {
        crate::instrumentation::record_deterministic_work(1);
        let index = *self.pointer_call_results.get(data)?;
        match self.call_results.get(&index)?.value().pointer() {
            Some(held) if held.address() == data && held.is_wide() => {
                Some((CodeRegionRef::Region(index), held.clone()))
            }
            _ => None,
        }
    }

    fn call_result_naming_machine(&self, value: &StoredProgramValue) -> Option<CodeRegionRef> {
        let region = first_recorded_call(&self.machine_call_results, value.clone(), |index| {
            self.call_results.get(&index).is_some_and(|result| {
                same_recorded_machine_value(result, value.retained()) == Some(true)
            })
        })?;
        Some(self.source_call_region(region))
    }

    /// A recorded call's region as the source wrote it, by the call's
    /// retained provenance: `statement(0).call(f, 0)`. A body without a
    /// source path for the region keeps its numbered `region(N)`.
    fn source_call_region(&self, region: CodeRegionRef) -> CodeRegionRef {
        let CodeRegionRef::Region(index) = region else {
            return region;
        };
        self.source_layout
            .as_ref()
            .and_then(|layout| layout.result_code_region(index))
            .unwrap_or(region)
    }

    /// The declared type of the recorded call result that names `term`:
    /// the value the call returned retains the type its callee declared.
    pub(crate) fn call_result_type_naming_integer(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<ProgramType> {
        let CodeRegionRef::Region(index) = self.call_region_naming_integer(term)? else {
            return None;
        };
        Some(self.call_results.get(&index)?.value().program_type())
    }

    fn call_result_naming_integer(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<CodeRegionRef> {
        Some(self.source_call_region(self.call_region_naming_integer(term)?))
    }

    /// The numbered region of the recorded call that returned `term`.
    fn call_region_naming_integer(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<CodeRegionRef> {
        first_recorded_call(
            &self.call_result_points,
            RecordedScalar::of(term),
            |index| {
                self.call_results
                    .get(&index)
                    .is_some_and(|held| recorded_scalar_names(held, term))
            },
        )
    }

    fn region_allocation(&self, region: &CodeRegionRef) -> Result<ProgramValue, String> {
        let (point, local) = self.region_result(region)?;
        let CodeRegionRef::Region(index) = &point.region else {
            unreachable!("resolved region")
        };
        let layout = self
            .source_layout
            .clone()
            .or_else(diagnostics::spelling_layout)
            .ok_or("`.allocation` names an allocation region being executed")?;
        if layout.allocation_result_local(*index).is_none() {
            return Err("`.allocation` requires a fresh allocation region".to_string());
        }
        let state = self
            .get(&ProgramPointSelector::ProgramPoint(point))
            .ok_or("`.allocation` names an allocation this proof has not executed yet")?;
        let result_value = state.locals().get(&local);
        let Some(result) = result_value.and_then(|value| value.pointer()) else {
            return Err("allocation result was not recorded at its exit".to_string());
        };
        state
            .memory()
            .fresh_allocation_identity(result)
            .map(ProgramValue::Pointer)
            .ok_or_else(|| "region has no fresh allocation identity".to_string())
    }

    /// The program point `selector` names, spelled as it is recorded: a
    /// statement path as its `region(N)`, and a loop under its first label
    /// when the loop has one.
    fn recorded_spelling(&self, selector: ProgramPointSelector) -> ProgramPointSelector {
        let selector = match &selector {
            ProgramPointSelector::ProgramPoint(
                point @ ProgramPointRef {
                    region: CodeRegionRef::Path(_),
                    ..
                },
            ) => match self.source_point(point) {
                Ok(point) => ProgramPointSelector::ProgramPoint(point),
                Err(_) => return selector,
            },
            _ => selector,
        };
        let Some(labels) = &self.loop_labels else {
            return selector;
        };
        let ProgramPointSelector::ProgramPoint(ProgramPointRef { region, kind }) = &selector;
        let index = match region {
            CodeRegionRef::Loop(index) => *index,
            CodeRegionRef::Label(label) => match labels.loops.get(label) {
                Some(index) => *index,
                None => return selector,
            },
            _ => return selector,
        };
        match labels.preferred.get(&index) {
            Some(label) => ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Label(label.clone()),
                kind: *kind,
            }),
            None => ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Loop(index),
                kind: *kind,
            }),
        }
    }

    /// Records that the proof calls loop `index` `label` on this path.
    /// Record a loop's labels before its first state.
    fn label_loop(&mut self, index: usize, label: &str) {
        if self
            .loop_labels
            .as_ref()
            .is_some_and(|labels| labels.loops.get(label) == Some(&index))
        {
            return;
        }
        let mut labels = self.loop_labels.as_deref().cloned().unwrap_or_default();
        labels.loops.insert(label.to_string(), index);
        let first = !labels.preferred.contains_key(&index);
        labels
            .preferred
            .entry(index)
            .or_insert_with(|| label.to_string());
        // A state recorded before the loop had a label moves to the
        // label's spelling, so it stays the one entry for its point.
        let unlabeled = if first {
            [ProgramPointKind::Entry, ProgramPointKind::Exit]
                .into_iter()
                .filter_map(|kind| {
                    let point = ProgramPointRef {
                        region: CodeRegionRef::Loop(index),
                        kind,
                    };
                    let state = self.get_exact(&point)?.clone();
                    Some((point, state))
                })
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        for (point, _) in &unlabeled {
            self.remove(point);
        }
        self.loop_labels = Some(std::sync::Arc::new(labels));
        for (point, state) in unlabeled {
            self.insert(point, state);
        }
    }

    /// The span a recorded exit closes, from its region's recorded entry,
    /// unless a region whose exit was recorded earlier runs across it too:
    /// that one is nested in this one.
    fn name_span_region(&mut self, selector: &ProgramPointSelector, state: &ExecutionState) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region,
            kind: ProgramPointKind::Exit,
        }) = selector
        else {
            return;
        };
        let entry = self
            .get(&ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: region.clone(),
                kind: ProgramPointKind::Entry,
            }))
            .and_then(ExecutionState::observation_point_id);
        let (Some(entry), Some(exit)) = (entry, state.observation_point_id()) else {
            return;
        };
        let span = (entry, exit);
        if !self.span_regions.contains_key(&span) {
            self.span_regions.insert(span, region.clone());
            self.exit_spans.insert(region.clone(), span);
        }
    }

    /// Stops naming the span an earlier recording of the exit `selector`
    /// named, when it still names it.
    fn forget_span_region(&mut self, selector: &ProgramPointSelector) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region,
            kind: ProgramPointKind::Exit,
        }) = selector
        else {
            return;
        };
        if let Some(span) = self.exit_spans.remove(region)
            && self.span_regions.get(&span) == Some(region)
        {
            self.span_regions.remove(&span);
        }
    }

    /// The region a footprint runs across, which `R.footprint` names: the
    /// region recorded across its two points ([`Self::span_regions`]), when
    /// that region's recorded entry and exit are still those points and its
    /// recorded footprint is this one.
    pub(in crate::surface) fn footprint_region(
        &self,
        footprint: &crate::kernel::RegionFootprint,
    ) -> Option<CodeRegionRef> {
        let region = self
            .span_regions
            .get(&(footprint.before_point.id()?, footprint.after_point.id()?))?;
        let point = |kind| {
            self.get(&ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: region.clone(),
                kind,
            }))?
            .observation_point_id()
        };
        if point(ProgramPointKind::Entry) != footprint.before_point.id()
            || point(ProgramPointKind::Exit) != footprint.after_point.id()
        {
            return None;
        }
        // A region of several recorded effects has a combined footprint of
        // its own, which `R.footprint` lowers to; only the region whose
        // recorded footprint is this one names it.
        match self.footprint(region) {
            Ok(crate::kernel::Resource::Footprint(recorded)) if *recorded == *footprint => {
                Some(region.clone())
            }
            _ => None,
        }
    }

    /// Where a population total a lock acquired is spelled: the exit of the
    /// region whose recorded entry the lock started from, when that exit's
    /// state still counts exactly that total.
    pub(in crate::surface) fn acquired_total_point(
        &self,
        variable: crate::kernel::Variable,
        acquired_from: crate::kernel::program_point::ProgramPointId,
    ) -> Option<ProgramPointSelector> {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region,
            kind: ProgramPointKind::Entry,
        }) = self.point_name(acquired_from)?
        else {
            return None;
        };
        let exit = ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Exit,
        });
        let state = self.get(&exit)?;
        (state.population_count_acquired_point(variable) == Some(acquired_from)
            && state.population_total_unchanged(variable))
        .then_some(exit)
    }

    /// Where a resource instance is spelled by the mint that introduced it,
    /// `at(P, b)`: the point [`Self::mint_point`] names for its mint, when
    /// `at(P, b)` reads this very instance there ([`point_instance`], with
    /// `current` the state the term is read in).
    pub(in crate::surface) fn introduced_instance_point(
        &self,
        instance: &crate::kernel::ResourceInstance,
        current: Option<&ExecutionState>,
    ) -> Option<ProgramPointSelector> {
        let introduced = instance.introduction()?;
        // A proof step's value can first appear in a state recorded later
        // than the introduction.
        if introduced.minted_by.proof_step_callee().is_some() {
            return None;
        }
        let (selector, state) = self.mint_point(instance.identity(), introduced)?;
        point_instance(state, current, instance.identity().into())
            .is_ok_and(|held| held.is_same_value(instance))
            .then_some(selector)
    }

    /// The recorded point where the mint that introduced instance `identity`
    /// is named, with its state: one lookup each way.
    ///
    /// A tactic or lemma call runs without a C transition. Its mint names
    /// an instance at the next recorded state that holds it
    /// ([`Self::name_recorded_proof_mints`]). A mint made at a recorded point,
    /// such as an interface join, is named by that point: the state
    /// recorded there holds the instance of this very mint. A mint a
    /// program transition made is named by that transition
    /// ([`Self::minted_point`]): a call's mint is introduced at the call's
    /// entry, whose recorded state precedes the call and holds no instance of
    /// it.
    pub(in crate::surface) fn mint_point(
        &self,
        identity: crate::kernel::InstanceId,
        introduced: &crate::kernel::IntroducedAt,
    ) -> Option<(ProgramPointSelector, &ExecutionState)> {
        let mint = introduced.mint_id?;
        if introduced.minted_by.proof_step_callee().is_some() {
            let selector = self.proof_mint_points.get(&mint)?;
            let state = self.get(selector)?;
            return holds_mint(state, identity, mint).then(|| (selector.clone(), state));
        }
        if let Some(selector) = self.point_name(introduced.point)
            && let Some(state) = self.get(selector)
            && holds_mint(state, identity, mint)
        {
            return Some((selector.clone(), state));
        }
        self.minted_point(mint)
    }

    /// The recorded spelling of a resource made in a proof. A selector
    /// can be recorded again, so confirm that it still reads this value.
    pub(in crate::surface) fn proof_resource_point(
        &self,
        instance: &crate::kernel::ResourceInstance,
    ) -> Option<(&ProgramPointSelector, &str)> {
        let selector = self.proof_resource_points.get(instance)?;
        let identity = instance.identity();
        let held = self
            .get(selector)?
            .resource_instance_at_path(identity, &[])?;
        (held.is_same_value(instance) || held == instance)
            .then_some((selector, self.scope_binder_at(selector, identity)?))
    }

    /// A selected call entry names its supplied instances, including an
    /// unfolded child that kept its existing identity instead of a new mint.
    fn name_call_input_resources(
        &mut self,
        entry: ProgramPointRef,
        bindings: &crate::kernel::ResourceBindings,
    ) {
        let selector = self.recorded_spelling(entry.into());
        for (_, actual) in bindings.iter() {
            crate::instrumentation::record_deterministic_work(1);
            let crate::kernel::ResourceBinder::Instance(identity) = actual else {
                continue;
            };
            if self.scope_binder_at(&selector, identity).is_none() {
                continue;
            }
            if let Some(instance) = self
                .get(&selector)
                .and_then(|state| state.resource_instance_at_path(identity, &[]))
                .filter(|instance| instance.introduction().is_none())
                .cloned()
            {
                self.proof_resource_points
                    .insert(instance, selector.clone());
            }
        }
    }

    /// The recorded transition that made `mint`, with its state at the
    /// transition's end: one lookup. The caller confirms in O(1) that the
    /// state holds what was minted.
    pub(in crate::surface) fn minted_point(
        &self,
        mint: crate::kernel::model_fields::MintId,
    ) -> Option<(ProgramPointSelector, &ExecutionState)> {
        let selector = self.mint_transitions.get(&mint)?.selector.clone();
        let state = self.get(&selector)?;
        Some((selector, state))
    }

    /// Names the mints the transition ending at `selector` made: those its
    /// path logged after the state recorded at the transition's entry. Each
    /// keeps the name of lowest rank, so nested transitions (a call inside
    /// its statement, a body inside its loop) name a mint innermost in any
    /// recording order. Costs the mints the transition made.
    fn name_mints(&mut self, selector: &ProgramPointSelector, state: &ExecutionState) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef { region, kind }) = selector;
        let (loop_point, region_index) = match (region, kind) {
            (CodeRegionRef::Region(index), ProgramPointKind::Exit) => (false, *index),
            (CodeRegionRef::Loop(_), ProgramPointKind::Head | ProgramPointKind::Exit) => (true, 0),
            _ => return,
        };
        let entry = ProgramPointSelector::from(ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Entry,
        });
        let Some(entry) = self.get(&entry) else {
            return;
        };
        let entry_log = entry.mint_log().clone();
        self.name_mints_since(
            selector,
            &entry_log,
            state.mint_log(),
            loop_point,
            region_index,
        );
        if !loop_point {
            self.name_released_instances(selector, region_index, &entry_log, state);
        }
    }

    /// At a reference binding's release, `region`, puts each held instance
    /// it produced in the proof scope under the name of the instance its
    /// acquisition consumed under the same held binder, which the release
    /// recorded as the instance it continues. The point `selector` names
    /// the scope with them, so `at(release.exit, name.field)` reads the
    /// released instance. An owner no name binds here gets no name. Costs
    /// the mints the release made.
    fn name_released_instances(
        &mut self,
        selector: &ProgramPointSelector,
        region: usize,
        entry_log: &crate::kernel::MintLog,
        state: &ExecutionState,
    ) {
        if self
            .source_layout
            .as_ref()
            .is_none_or(|layout| !layout.is_reference_release(region))
        {
            return;
        }
        let log = state.mint_log();
        let start = entry_log.len();
        if log.len() <= start || !log.continues(entry_log) {
            return;
        }
        let mut renamed = false;
        for &mint in log.made_in(start..log.len()) {
            crate::instrumentation::record_deterministic_work(1);
            let Some(identity) = log.instance(mint) else {
                continue;
            };
            let Some(crate::kernel::BindingProvenance::Continues(owner)) = state
                .resource_instance_at_path(identity, &[])
                .and_then(crate::kernel::ResourceInstance::introduction)
                .and_then(|introduced| introduced.binding.as_ref())
            else {
                continue;
            };
            let Some(name) = self.scope_names.name_of(*owner).map(str::to_string) else {
                continue;
            };
            let Some((_, resource)) = self.scope_names.get(&name).cloned() else {
                continue;
            };
            self.bind_scope_name(&name, identity, &resource);
            renamed = true;
        }
        if renamed {
            self.scope_at
                .insert(selector.clone(), self.scope_names.clone());
        }
    }

    /// Names the points a statement's path passed on its way to the point
    /// recorded at `selector`, its effect or its exit, since the last point
    /// this path named: a read whose version is one of them, such as a write
    /// a call made inside its atomic region, is spelled at that transition
    /// when its state there selects that version. The walk ends at a named
    /// point, not at the statement's entry, since a resolved thread create
    /// continues from the create's own point rather than from the entry the
    /// path recorded after it. Each point is named once, by the first
    /// transition recorded after it: a contract call's effect before its
    /// exit, a nested statement before the one holding it. Runs before the
    /// recorded point itself is named. Costs the points named.
    fn name_region_points(&mut self, selector: &ProgramPointSelector, state: &ExecutionState) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Region(_),
            kind: ProgramPointKind::Entry | ProgramPointKind::Exit | ProgramPointKind::Effect,
        }) = selector
        else {
            return;
        };
        // An entry can own previously unnamed setup points, such as a
        // by-value parameter copy. A point already named ends at a
        // transition recorded before.
        if state
            .program_point_id()
            .is_none_or(|id| self.point_names.contains_key(&id))
        {
            return;
        }
        let points = state
            .path_link()
            .points_back_to_named(|id| self.point_names.contains_key(&id));
        if points.is_empty() {
            return;
        }
        for &id in &points {
            crate::instrumentation::record_deterministic_work(1);
            self.point_names
                .insert(id, RecordedPointNames::new(selector.clone()));
        }
        self.region_points.insert(selector.clone(), points.into());
    }

    /// Stops naming the points an earlier recording of `selector` named on
    /// its way back ([`Self::name_region_points`]), retaining any other names.
    /// Costs the points it named.
    fn forget_region_points(&mut self, selector: &ProgramPointSelector) {
        let Some(points) = self.region_points.remove(selector) else {
            return;
        };
        for id in points.iter() {
            crate::instrumentation::record_deterministic_work(1);
            self.forget_point_name(*id, selector);
        }
    }

    /// A loop's head is recorded before its entry, so that names the entry
    /// shares with it stay the entry's. Recording the entry names the mints
    /// the head and exit already recorded on this path made since it.
    fn name_loop_mints_from_entry(
        &mut self,
        selector: &ProgramPointSelector,
        entry: &ExecutionState,
    ) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: region @ CodeRegionRef::Loop(_),
            kind: ProgramPointKind::Entry,
        }) = selector
        else {
            return;
        };
        for kind in [ProgramPointKind::Head, ProgramPointKind::Exit] {
            let point = ProgramPointSelector::from(ProgramPointRef {
                region: region.clone(),
                kind,
            });
            let Some(log) = self.get(&point).map(|state| state.mint_log().clone()) else {
                continue;
            };
            self.name_mints_since(&point, entry.mint_log(), &log, true, 0);
        }
    }

    /// Names proof-step mints made since the preceding recorded state on
    /// this path. A program point can capture the
    /// checked instance while its binder holds that value.
    fn name_recorded_proof_mints(
        &mut self,
        selector: &ProgramPointSelector,
        state: &ExecutionState,
    ) {
        let Some(before) = self
            .version
            .history
            .as_ref()
            .and_then(|change| self.get(&change.selector))
        else {
            return;
        };
        let start = before.mint_log().len();
        let log = state.mint_log();
        if log.len() <= start || !log.continues(before.mint_log()) {
            return;
        }
        let mints = log.made_in(start..log.len()).copied().collect::<Vec<_>>();
        for mint in mints {
            crate::instrumentation::record_deterministic_work(1);
            let Some(identity) = log.instance(mint) else {
                continue;
            };
            if self.scope_names.name_of(identity).is_some()
                && state
                    .resource_instance_at_path(identity, &[])
                    .and_then(crate::kernel::ResourceInstance::introduction)
                    .is_some_and(|held| {
                        held.mint_id == Some(mint) && held.minted_by.proof_step_callee().is_some()
                    })
            {
                self.proof_mint_points.insert(mint, selector.clone());
            }
        }
    }

    /// Index newly held proof resources from the resource changes between
    /// this recording and the preceding one on the path.
    fn name_recorded_proof_resources(
        &mut self,
        selector: &ProgramPointSelector,
        state: &ExecutionState,
    ) {
        if self.scope_names.binders.is_empty() {
            return;
        }
        let Some(before) = self
            .version
            .history
            .as_ref()
            .and_then(|change| self.get(&change.selector))
        else {
            return;
        };
        let Some(changes) = state.resources().changed_facts_since(before.resources()) else {
            return;
        };
        for fact in changes {
            let crate::kernel::ResourceFact::Own(crate::kernel::Resource::Instance(instance), _) =
                fact
            else {
                continue;
            };
            let identity = instance.identity();
            if instance
                .introduction()
                .is_none_or(|origin| origin.minted_by.proof_step_callee().is_some())
                && self.scope_names.name_of(identity).is_some()
                && state
                    .resource_instance_at_path(identity, &[])
                    .is_some_and(|held| held.is_same_value(&instance) || held == &instance)
            {
                self.proof_resource_points
                    .insert(instance, selector.clone());
            }
        }
    }

    fn name_mints_since(
        &mut self,
        selector: &ProgramPointSelector,
        entry_log: &crate::kernel::MintLog,
        log: &crate::kernel::MintLog,
        loop_point: bool,
        region_index: usize,
    ) {
        let start = entry_log.len();
        // An entry another path recorded spans nothing of this one.
        if log.len() <= start || !log.continues(entry_log) {
            return;
        }
        let rank = MintNameRank {
            made: log.len() - start,
            loop_point: std::cmp::Reverse(loop_point),
            region: std::cmp::Reverse(region_index),
        };
        let mints = log.made_in(start..log.len()).copied().collect::<Vec<_>>();
        if !loop_point {
            self.name_reference_view(region_index, &mints, log);
        }
        for mint in mints {
            crate::instrumentation::record_deterministic_work(1);
            if self
                .mint_transitions
                .get(&mint)
                .is_none_or(|named| rank < named.rank)
            {
                self.mint_transitions.insert(
                    mint,
                    MintName {
                        rank,
                        selector: selector.clone(),
                    },
                );
            }
        }
    }

    /// Records the instance the reference binding acquired at `region`
    /// produced, when `region` binds a named reference parameter and its
    /// transition made mints of one instance. The pair replaces any earlier
    /// one for the region or the instance in both maps, so a lookup either
    /// way finds only a pair the other also holds. Costs the mints made.
    fn name_reference_view(
        &mut self,
        region: usize,
        mints: &[crate::kernel::model_fields::MintId],
        log: &crate::kernel::MintLog,
    ) {
        if self
            .source_layout
            .as_ref()
            .is_none_or(|layout| layout.reference_parameter_at(region).is_none())
        {
            return;
        }
        let mut produced = None;
        for &mint in mints {
            crate::instrumentation::record_deterministic_work(1);
            let Some(identity) = log.instance(mint) else {
                continue;
            };
            if produced.is_some_and(|produced| produced != identity) {
                return;
            }
            produced = Some(identity);
        }
        let Some(identity) = produced else {
            return;
        };
        if let Some(previous) = self.reference_views.insert(region, identity)
            && previous != identity
        {
            self.view_bindings.remove(&previous);
        }
        if let Some(previous) = self.view_bindings.insert(identity, region)
            && previous != region
        {
            self.reference_views.remove(&previous);
        }
    }

    /// The name of the recorded point a path reached, by that point's
    /// identity.
    fn point_name(
        &self,
        id: crate::kernel::program_point::ProgramPointId,
    ) -> Option<&ProgramPointSelector> {
        Some(&self.point_names.get(&id)?.newest)
    }

    fn forget_point_name(
        &mut self,
        id: crate::kernel::program_point::ProgramPointId,
        selector: &ProgramPointSelector,
    ) {
        if self
            .point_names
            .get_mut(&id)
            .is_some_and(|names| names.remove(selector))
        {
            self.point_names.remove(&id);
        }
    }

    /// Name the worker's retained view when a checked path selects a create's
    /// success. The source layout indexes the region by its call step.
    fn record_resolved_pthread_create_effect(
        &mut self,
        before: &ExecutionState,
        resolved: &ExecutionState,
    ) {
        let Some(index) = before
            .pending_pthread_create_call()
            .and_then(|call| self.source_layout.as_ref()?.step_region(call))
        else {
            return;
        };
        let region = CodeRegionRef::Region(index);
        let entry = ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Entry,
        };
        let Some(effect) = self
            .get(&entry)
            .and_then(|entry| before.resolved_pthread_create_effect(resolved, entry))
        else {
            return;
        };
        self.insert(
            ProgramPointRef {
                region,
                kind: ProgramPointKind::Effect,
            },
            effect,
        );
    }

    fn interface_history_for<K: RecordedStateKey + ?Sized>(
        &self,
        key: &K,
    ) -> Option<&RecordedInterfaceHistory> {
        let history = self.interface_history.as_deref()?;
        let target = self.version.root.as_ref()?;
        (!key.compare(&target.selector).is_eq()).then_some(history)
    }

    fn get_exact<K: RecordedStateKey + ?Sized>(&self, key: &K) -> Option<&ExecutionState> {
        let root = self
            .interface_history_for(key)
            .map_or(&self.version.root, |history| &history.root);
        let mut node = root.as_deref();
        while let Some(current) = node {
            match key.compare(&current.selector) {
                std::cmp::Ordering::Less => node = current.left.as_deref(),
                std::cmp::Ordering::Greater => node = current.right.as_deref(),
                std::cmp::Ordering::Equal => return current.state.as_ref(),
            }
        }
        None
    }

    /// The newest recorded point whose memory reads the same program bytes
    /// as `memory`, with its state. One hash lookup; no state is visited.
    fn point_reading_memory(
        &self,
        memory: &crate::kernel::SharedMemory,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        match self.memory_points.get(&memory.read_identity()) {
            Some(selector) => Some((selector, self.get_exact(selector)?)),
            None => self.point_holding_shared_memory(memory),
        }
    }

    /// Index a region exit under its memory when the region changed memory
    /// and no region already ends there. One lookup of the region's entry.
    fn record_writing_region(&mut self, selector: &ProgramPointSelector, state: &ExecutionState) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: region @ CodeRegionRef::Region(_),
            kind: ProgramPointKind::Exit,
        }) = selector
        else {
            return;
        };
        crate::instrumentation::record_deterministic_work(1);
        let entry = self.recorded_spelling(ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: region.clone(),
            kind: ProgramPointKind::Entry,
        }));
        let Some(before) = self.get(&entry) else {
            return;
        };
        let exit = crate::kernel::intern_memory_ref(state.memory());
        if crate::kernel::intern_memory_ref(before.memory()) == exit
            || self.writing_regions.contains_key(&exit)
        {
            return;
        }
        self.writing_regions.insert(exit, region.clone());
    }

    /// The region whose recorded footprint ends at `memory` after changing
    /// it, when one is recorded. One hash lookup.
    fn region_writing_memory(
        &self,
        memory: &crate::kernel::SharedMemory,
    ) -> Option<&CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        self.writing_regions.get(memory)
    }

    /// Select a recorded read by its own point and verify the retained view.
    fn point_naming_read(
        &self,
        point: &crate::kernel::ProgramPoint,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        crate::instrumentation::record_deterministic_work(1);
        let selector = self.point_name(point.id()?)?;
        let state = self.get_exact(selector)?;
        state
            .program_point()
            .names_read_view(point)
            .then_some((selector, state))
    }

    /// As [`Self::point_naming_read`], at the point's oldest name: the
    /// locals there are the ones the point was reached with, before any
    /// later assignment that made no point of its own.
    fn first_point_naming_read(
        &self,
        point: &crate::kernel::ProgramPoint,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        crate::instrumentation::record_deterministic_work(1);
        let selector = self.point_names.get(&point.id()?)?.oldest();
        let state = self.get_exact(selector)?;
        state
            .program_point()
            .names_read_view(point)
            .then_some((selector, state))
    }

    /// A recorded point in the state a resource is described in: the point it
    /// was described at, or else where that memory first occurred. Two hash
    /// lookups.
    fn point_describing(
        &self,
        moment: &crate::kernel::ResourceMoment,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        moment
            .point_id()
            .and_then(|id| self.recorded_point_holding(id))
            .filter(|(_, state)| moment.is_of(state.memory()))
            .or_else(|| {
                self.point_holding_shared_memory(moment.shared_memory())
                    .filter(|(_, state)| moment.is_of(state.memory()))
            })
    }

    /// The recorded point a memory first occurred at, when it has a name.
    fn point_holding_shared_memory(
        &self,
        memory: &crate::kernel::SharedMemory,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        self.recorded_point_holding(crate::kernel::ProgramPoint::memory_occurrence_id(memory)?)
    }

    fn recorded_point_holding(
        &self,
        id: crate::kernel::program_point::ProgramPointId,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        crate::instrumentation::record_deterministic_work(1);
        // The memory is that point's state; the state recorded there may be
        // a view of it with more cells named. The raiser checks that its
        // spelling there reads the same cell, and lowering it there names
        // the same snapshot.
        let selector = self.point_name(id)?;
        Some((selector, self.get_exact(selector)?))
    }

    /// A recorded point at which a scalar local held exactly `term`, the
    /// local's name, and that point's state: one index range over the
    /// locals that held a term of this fingerprint, each checked there.
    fn point_naming_integer(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<(
        &ProgramPointSelector,
        &crate::kernel::BindingName,
        &ExecutionState,
    )> {
        self.point_naming_recorded(crate::kernel::recorded_integer_of(term)?, |_, _| true)
    }

    /// The recorded point, and the scalar local, that introduced `variable`:
    /// the same single index range as [`Self::point_naming_integer`], keyed by
    /// the variable's own leaf.
    pub(in crate::surface) fn point_naming_variable(
        &self,
        variable: crate::kernel::Variable,
    ) -> Option<(&ProgramPointSelector, &crate::kernel::BindingName)> {
        let leaf = crate::kernel::WrittenMachineLeaf::Variable(variable);
        let (selector, name, _) =
            self.point_naming_recorded(crate::kernel::RecordedInteger::Leaf(leaf), |_, _| true)?;
        Some((selector, name))
    }

    fn point_naming_recorded(
        &self,
        term: crate::kernel::RecordedInteger<'_>,
        accepts: impl Fn(&crate::kernel::BindingName, &ExecutionState) -> bool,
    ) -> Option<(
        &ProgramPointSelector,
        &crate::kernel::BindingName,
        &ExecutionState,
    )> {
        let fingerprint = term.fingerprint();
        let mut key = (fingerprint, crate::kernel::BindingName::from(""));
        let mut found = self.value_points.get_key_value(&key);
        loop {
            let ((found_fingerprint, name), selector) =
                found.or_else(|| self.value_points.get_greater_than(&key))?;
            if *found_fingerprint != fingerprint {
                return None;
            }
            crate::instrumentation::record_deterministic_work(1);
            if let Some(state) = self.get_exact(selector)
                && state.locals().holds_integer(name, term.clone())
                && accepts(name, state)
            {
                return Some((selector, name, state));
            }
            key = (fingerprint, name.clone());
            found = None;
        }
    }

    /// Indexes the integer values, and the blocks of the pointers, that
    /// `state`'s locals hold and the state inserted before it did not, at
    /// `selector`. A value keeps the first
    /// point that names it while that point's state still holds it.
    fn record_value_points(&mut self, selector: &ProgramPointSelector, state: &ExecutionState) {
        for (name, term) in state
            .locals()
            .changed_integer_holdings(self.last_locals.as_ref())
        {
            crate::instrumentation::record_deterministic_work(1);
            let key = (term.fingerprint(), name.clone());
            let named = self.value_points.get(&key).is_some_and(|earlier| {
                earlier != selector
                    && self
                        .get_exact(earlier)
                        .is_some_and(|earlier| earlier.locals().holds_integer(name, term))
            });
            if !named {
                self.value_points.insert(key, selector.clone());
            }
        }
        for (name, block) in state
            .locals()
            .changed_address_bases(self.last_locals.as_ref())
        {
            crate::instrumentation::record_deterministic_work(1);
            let key = (block.clone(), name.clone());
            let named = self.pointer_points.get(&key).is_some_and(|earlier| {
                earlier != selector
                    && self
                        .get_exact(earlier)
                        .is_some_and(|earlier| earlier.locals().holds_pointer_in_block(name, block))
            });
            if !named {
                self.pointer_points.insert(key, selector.clone());
            }
        }
        self.last_locals = Some(state.locals().clone());
        let mut holdings = state
            .memory()
            .changed_cell_integer_holdings(self.last_memory.as_ref());
        holdings.sort_by_key(|(_, _, cell)| cell.base.is_local_block());
        for (fingerprint, read, cell) in holdings {
            crate::instrumentation::record_deterministic_work(1);
            let newest_first = usize::MAX - self.cell_points.len();
            self.cell_points
                .insert((fingerprint, newest_first), selector.clone());
            self.holding_cells
                .insert((fingerprint, read, newest_first), cell.clone());
        }
        self.last_memory = Some(state.memory().clone());
    }

    fn update_allocation_result(
        &mut self,
        selector: &ProgramPointSelector,
        prior: Option<&ExecutionState>,
        next: Option<&ExecutionState>,
    ) {
        let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        }) = selector
        else {
            return;
        };
        let Some(local) = self
            .source_layout
            .as_ref()
            .and_then(|layout| layout.allocation_result_local(*index))
        else {
            return;
        };
        let result = |state: &ExecutionState| {
            let value = state.locals().get(local)?.pointer()?;
            state
                .memory()
                .fresh_allocation_identity(value)
                .map(|value| value.address().clone())
        };
        let region = CodeRegionRef::Region(*index);
        if let Some(old) = prior.and_then(result)
            && self.allocation_results.get(&old) == Some(&region)
        {
            self.allocation_results.remove(&old);
        }
        if let Some(new) = next.and_then(result)
            && self.allocation_results.get(&new).is_none()
        {
            self.allocation_results.insert(new, region);
        }
    }

    fn allocation_result(&self, pointer: &crate::kernel::Address) -> Option<CodeRegionRef> {
        crate::instrumentation::record_deterministic_work(1);
        self.allocation_results.get(pointer).cloned()
    }

    /// Name the address of frontend-owned storage by its producing region.
    fn produced_address_expression(&self, pointer: &crate::kernel::Address) -> Option<SyntaxTerm> {
        use crate::kernel::AddressBase;
        match &pointer.base {
            AddressBase::AutomaticLocal { binding, .. } if binding.is_temporary() => {
                self.call_result_address_expression(pointer)
            }
            AddressBase::Heap(_) => Self::displaced_result_address(pointer, |base| {
                Some(SyntaxTerm::RegionAllocation(self.allocation_result(base)?))
            }),
            _ => None,
        }
    }

    fn call_result_address_expression(
        &self,
        pointer: &crate::kernel::Address,
    ) -> Option<SyntaxTerm> {
        if let Some(region) = self.call_result_naming_pointer(pointer) {
            return Some(SyntaxTerm::RegionResult(region));
        }
        Self::displaced_result_address(pointer, |base| {
            Some(SyntaxTerm::RegionResult(
                self.call_result_naming_pointer(base)?,
            ))
        })
    }

    fn displaced_result_address(
        pointer: &crate::kernel::Address,
        name_base: impl FnOnce(&crate::kernel::Address) -> Option<SyntaxTerm>,
    ) -> Option<SyntaxTerm> {
        use crate::kernel::{
            AddressOffset, OffsetTree, OffsetView, ProgramType, SymbolicLayoutName,
        };
        if let Some((rest, layout, field)) = SymbolicLayoutName::field_displacement(&pointer.offset)
        {
            let start = rest.cloned().unwrap_or_else(|| AddressOffset::constant(0));
            let base = Self::displaced_result_address(&pointer.with_offset(start), name_base)?;
            let byte_base = crate::surface::lowering::click_cast_term(
                base,
                ProgramType::UInt8.ptr(),
                false,
                false,
            );
            return Some(SyntaxTerm::Add(
                Box::new(byte_base),
                Box::new(SyntaxTerm::ProgramExpression(
                    layout.offset_program_expression(field),
                )),
            ));
        }
        let OffsetView::Constant(bytes) = pointer.offset.view() else {
            return None;
        };
        let bytes = u32::try_from(bytes).ok()?;
        if bytes == 0 {
            return name_base(pointer);
        }
        let base = pointer.with_offset(AddressOffset::constant(0));
        Some(crate::surface::lowering::byte_offset_term(
            name_base(&base)?,
            bytes,
        ))
    }

    /// The recorded points at which some local held a pointer into `block`,
    /// with their states, in the locals' name order: at most
    /// [`POINTER_POINTS_OFFERED`], each checked against its state.
    pub(crate) fn points_holding_address_base<'a>(
        &'a self,
        block: &'a crate::kernel::AddressBase,
    ) -> impl Iterator<Item = (&'a ProgramPointSelector, &'a ExecutionState)> {
        let mut key = (block.clone(), crate::kernel::BindingName::from(""));
        let mut found = self.pointer_points.get_key_value(&key);
        std::iter::from_fn(move || {
            loop {
                let ((found_block, name), selector) = found
                    .take()
                    .or_else(|| self.pointer_points.get_greater_than(&key))?;
                if found_block != block {
                    return None;
                }
                crate::instrumentation::record_deterministic_work(1);
                key = (block.clone(), name.clone());
                if let Some(state) = self.get_exact(selector)
                    && state.locals().holds_pointer_in_block(name, block)
                {
                    return Some((selector, state));
                }
            }
        })
        .take(POINTER_POINTS_OFFERED)
    }

    /// The newest recorded point at which a memory cell held an integer term
    /// of `term`'s fingerprint, with its state: one keyed lookup, the first
    /// entry of the fingerprint's bucket (keys run newest first).
    fn newest_point_holding_cell_integer(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<(&ProgramPointSelector, &ExecutionState)> {
        let fingerprint = crate::kernel::held_operand_fingerprint(term)?;
        let key = (fingerprint, 0);
        let (found_key, selector) = self
            .cell_points
            .get_key_value(&key)
            .or_else(|| self.cell_points.get_greater_than(&key))?;
        if found_key.0 != fingerprint {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        Some((selector, self.get_exact(selector)?))
    }

    /// The cell most recently recorded as coming to hold `term`, keyed by its
    /// fingerprint and, for a read, its read identity: one keyed lookup.
    fn newest_cell_holding(
        &self,
        term: crate::kernel::MachineOperandView<'_>,
    ) -> Option<&crate::kernel::Address> {
        let fingerprint = crate::kernel::held_operand_fingerprint(term)?;
        let read = crate::kernel::held_operand_read_identity(term);
        let key = (fingerprint, read, 0);
        let (found_key, cell) = self
            .holding_cells
            .get_key_value(&key)
            .or_else(|| self.holding_cells.get_greater_than(&key))?;
        if (found_key.0, found_key.1) != (fingerprint, read) {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        Some(cell)
    }

    fn contains_key<K: RecordedStateKey + ?Sized>(&self, key: &K) -> bool {
        self.get(key).is_some()
    }

    fn insert(
        &mut self,
        selector: impl Into<ProgramPointSelector>,
        state: ExecutionState,
    ) -> Option<ExecutionState> {
        let selector = self.recorded_spelling(selector.into());
        // The path is back at the header of a loop it already entered a pass
        // of, so the entry's name has no one state from here on.
        if let Some(loop_index) = self.entered_loop(&selector) {
            if self.stepped_loops.contains(loop_index) {
                self.stepped_loops.return_to(loop_index);
                return self.remove(&selector);
            }
            self.stepped_loops.returned.remove(&loop_index);
        }
        self.ambiguous_exit_points.remove(&selector);
        self.join_dropped_points.remove(&selector);
        self.scope_at
            .insert(selector.clone(), self.scope_names.clone());
        self.effect_offsets
            .insert(selector.clone(), self.effect_log.len());
        let prior = self.get(&selector).cloned();
        self.update_allocation_result(&selector, prior.as_ref(), Some(&state));
        // A later pass that records this selector again replaces the state
        // the selector names; the earlier pass's point is no longer named
        // by it ([`Self::remove`] drops it the same way).
        if let Some(id) = prior.as_ref().and_then(|state| state.program_point_id()) {
            self.forget_point_name(id, &selector);
        }
        self.forget_region_points(&selector);
        self.name_region_points(&selector, &state);
        if let Some(id) = state.observation_point_id() {
            if let Some(names) = self.point_names.get_mut(&id) {
                names.push(selector.clone());
            } else {
                self.point_names
                    .insert(id, RecordedPointNames::new(selector.clone()));
            }
        }
        self.forget_span_region(&selector);
        self.name_span_region(&selector, &state);
        self.name_mints(&selector, &state);
        self.name_loop_mints_from_entry(&selector, &state);
        self.name_recorded_proof_mints(&selector, &state);
        self.name_recorded_proof_resources(&selector, &state);
        if let Some(memory) = crate::kernel::interned_storage_of(state.memory()) {
            self.memory_points
                .insert(memory.read_identity(), selector.clone());
        }
        self.record_writing_region(&selector, &state);
        if let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        }) = &selector
        {
            // A call inside an expression leaves its result in the state by
            // its number; one assigned to a local leaves it there.
            let result =
                self.source_layout
                    .as_ref()
                    .and_then(|layout| match layout.call_number(*index) {
                        Some(call) => state
                            .step_result(call)
                            .map(|value| RetainedProgramValue::from(value.clone().into_value())),
                        None => {
                            let local = layout.call_result_local(*index)?;
                            if let Some(value) = state.locals().get(local) {
                                return Some(RetainedProgramValue::from(
                                    value.clone().into_value(),
                                ));
                            }
                            local.local_id().filter(|id| id.is_temporary())?;
                            let address = state.locals().aggregate_object_pointer(local)?;
                            Some(RetainedProgramValue::from(ProgramValue::typed_pointer(
                                address.clone(),
                                crate::kernel::ProgramType::UInt8.ptr(),
                            )))
                        }
                    });
            if let Some(value) = &result {
                self.record_result_at_call_point(*index, ProgramPointKind::Effect, value);
            }
            self.record_retained_call_result(*index, result);
        }
        if self.records_call_snapshots() {
            self.call_result_snapshots
                .insert(selector.clone(), self.call_results.clone());
        }
        self.record_value_points(&selector, &state);
        self.version = std::sync::Arc::new(RecordedStateVersion {
            root: Some(recorded_state_insert(
                self.version.root.as_ref(),
                selector.clone(),
                Some(state),
            )),
            history: Some(std::sync::Arc::new(RecordedStateChange {
                selector,
                parent: self.version.history.clone(),
            })),
            origin: self.version.origin.clone(),
        });
        prior
    }

    /// The index of the C statement whose state was recorded most
    /// recently and is still recorded: the statement an execution path last
    /// stepped. Diagnostics read this to name where a path ended.
    ///
    /// The walk follows the change history from its newest entry and stops
    /// at the first statement, so it costs the few non-statement changes
    /// (loop and label points) recorded after that statement. It
    /// gives up after `LATEST_STATEMENT_WALK` changes rather than scan a
    /// long history for a location note.
    fn latest_statement(&self) -> Option<usize> {
        const LATEST_STATEMENT_WALK: usize = 64;
        let mut change = self.version.history.as_ref();
        for _ in 0..LATEST_STATEMENT_WALK {
            let entry = change?;
            if let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Region(index),
                ..
            }) = &entry.selector
                && self.contains_key(&entry.selector)
            {
                return Some(*index);
            }
            change = entry.parent.as_ref();
        }
        None
    }

    fn remove<K: RecordedStateKey + ?Sized>(&mut self, key: &K) -> Option<ExecutionState> {
        let selector = self.recorded_spelling(key.to_selector());
        let prior = self.get(key).cloned();
        self.call_result_snapshots.remove(&selector);
        self.scope_at.remove(&selector);
        self.update_allocation_result(&selector, prior.as_ref(), None);
        if let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Region(index),
            kind: ProgramPointKind::Exit,
        }) = &selector
        {
            self.record_call_result(*index, None);
            self.record_read_event_values(*index, std::iter::empty());
        }

        if let Some(id) = prior.as_ref().and_then(|state| state.program_point_id()) {
            self.forget_point_name(id, &selector);
        }
        self.forget_region_points(&selector);
        self.forget_span_region(&selector);
        if let Some(memory) = prior
            .as_ref()
            .and_then(|state| crate::kernel::interned_storage_of(state.memory()))
            && self.memory_points.get(&memory.read_identity()) == Some(&selector)
        {
            self.memory_points.remove(&memory.read_identity());
        }
        if let ProgramPointSelector::ProgramPoint(ProgramPointRef {
            region,
            kind: ProgramPointKind::Exit,
        }) = &selector
            && let Some(prior) = prior.as_ref()
        {
            let exit = crate::kernel::intern_memory_ref(prior.memory());
            if self.writing_regions.get(&exit) == Some(region) {
                self.writing_regions.remove(&exit);
            }
        }
        if prior.is_some() {
            self.version = std::sync::Arc::new(RecordedStateVersion {
                root: Some(recorded_state_insert(
                    self.version.root.as_ref(),
                    selector.clone(),
                    None,
                )),
                history: Some(std::sync::Arc::new(RecordedStateChange {
                    selector,
                    parent: self.version.history.clone(),
                })),
                origin: self.version.origin.clone(),
            });
        }
        prior
    }

    /// Intersects two descendants of one exact persistent ancestor by
    /// visiting only the keys changed after the fork.
    ///
    /// This is the recorded-state merge required by a proof-level execution
    /// case split. Returning `None` for unrelated histories prevents a caller
    /// from treating structurally similar maps as branches of the same proof.
    fn common_descendant(&self, other: &Self, ancestor: &Self) -> Option<Self> {
        fn changed_keys_since(
            descendant: &RecordedStates,
            ancestor: &RecordedStates,
            changed: &mut BTreeSet<ProgramPointSelector>,
        ) -> bool {
            let mut current = descendant.version.history.as_ref();
            loop {
                match (current, ancestor.version.history.as_ref()) {
                    (Some(left), Some(right)) if std::sync::Arc::ptr_eq(left, right) => {
                        return true;
                    }
                    (None, None) => return true,
                    (Some(change), _) => {
                        changed.insert(change.selector.clone());
                        current = change.parent.as_ref();
                    }
                    (None, Some(_)) => return false,
                }
            }
        }

        if !std::sync::Arc::ptr_eq(&self.version.origin, &ancestor.version.origin)
            || !std::sync::Arc::ptr_eq(&other.version.origin, &ancestor.version.origin)
        {
            return None;
        }
        let mut changed = BTreeSet::new();
        if !changed_keys_since(self, ancestor, &mut changed)
            || !changed_keys_since(other, ancestor, &mut changed)
        {
            return None;
        }
        let mut common = ancestor.clone();
        // Labels both arms agree on stay; an arm's own labels end at the join.
        if self.loop_labels == other.loop_labels {
            common.loop_labels = self.loop_labels.clone();
        }
        // A point a join inside an arm dropped stays dropped after this
        // join. The loop below re-records or drops again any selector an
        // arm changed. The diff skips shared subtrees.
        for arm in [self, other] {
            for (selector, dropped, _) in
                arm.join_dropped_points.diff(&ancestor.join_dropped_points)
            {
                if let Some(dropped) = dropped {
                    common
                        .join_dropped_points
                        .insert(selector.clone(), *dropped);
                }
            }
        }
        // Overlay agreed counts on the ancestor. A key with the ancestor's
        // value in this arm cannot change the result, regardless of the
        // other arm's value. The diff skips shared subtrees.
        for (index, iterations, _) in self.loop_iterations.diff(&ancestor.loop_iterations) {
            if let Some(iterations) = iterations
                && other.loop_iterations.get(index) == Some(iterations)
            {
                common.record_loop_iterations_root(*index, iterations.clone());
            }
        }
        // An entry both arms recorded is no return of the joined path, so the
        // merged marks go in once the points are.
        common.stepped_loops = SteppedLoops::default();
        for selector in changed {
            match (self.get(&selector), other.get(&selector)) {
                (Some(left), Some(right))
                    if ancestor.last_memory.as_ref().map_or_else(
                        || left == right,
                        |base| left.eq_with_memories_from(right, base),
                    ) =>
                {
                    common.insert(selector.clone(), left.clone());
                    // The point keeps the names in scope there when both
                    // arms recorded it under the same names.
                    match (self.scope_at.get(&selector), other.scope_at.get(&selector)) {
                        (Some(left), Some(right)) if left == right => {
                            common.scope_at.insert(selector.clone(), left.clone());
                        }
                        _ => {
                            common.scope_at.remove(&selector);
                        }
                    }
                    if let (Some(left), Some(right)) = (
                        self.call_result_snapshots.get(&selector),
                        other.call_result_snapshots.get(&selector),
                    ) {
                        let mut results = left.clone();
                        for (index, left, _) in left.diff(right) {
                            if left.is_some() {
                                results.remove(index);
                            }
                        }
                        common
                            .call_result_snapshots
                            .insert(selector.clone(), results);
                    } else {
                        common.call_result_snapshots.remove(&selector);
                    }
                    if let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: CodeRegionRef::Region(index),
                        kind: ProgramPointKind::Exit,
                    }) = selector
                    {
                        if self
                            .read_event_values(index)
                            .eq(other.read_event_values(index))
                        {
                            common.record_read_retained_event_values(
                                index,
                                self.read_event_values(index)
                                    .map(|value| value.value().clone()),
                            );
                        } else {
                            common.record_read_event_values(index, std::iter::empty());
                        }
                    }
                }
                (left, right) => {
                    common.remove(&selector);
                    let dropped = match (left, right) {
                        (Some(_), Some(_)) => Some(JoinDroppedPoint::ArmsDiffer),
                        (Some(_), None) | (None, Some(_)) => Some(JoinDroppedPoint::OneArm),
                        (None, None) => None,
                    };
                    if let Some(dropped) = dropped {
                        common.join_dropped_points.insert(selector.clone(), dropped);
                    }
                }
            }
        }
        common.stepped_loops = self.stepped_loops.merged_with(&other.stepped_loops);
        Some(common)
    }

    fn iter(&self) -> std::vec::IntoIter<(&ProgramPointSelector, &ExecutionState)> {
        let mut entries = Vec::new();
        recorded_state_entries(self.version.root.as_deref(), &mut entries);
        entries.into_iter()
    }

    /// The entries newest selector first, read from the persistent tree as
    /// they are taken: a reader that stops at the first one it wants visits
    /// a logarithm of the tree, not every state the path recorded.
    fn iter_newest_first(&self) -> RecordedStatesNewestFirst<'_> {
        let mut entries = RecordedStatesNewestFirst {
            pending: Vec::new(),
        };
        entries.push_right_spine(self.version.root.as_deref());
        entries
    }

    fn keys_newest_first(&self) -> impl Iterator<Item = &ProgramPointSelector> {
        self.iter_newest_first().map(|(selector, _)| selector)
    }

    /// Bounded, newest-first source points for diagnostic reconstruction.
    /// History can repeat a key; only its currently recorded state is returned.
    fn recent(&self, limit: usize) -> Vec<(&ProgramPointSelector, &ExecutionState)> {
        let mut result = Vec::new();
        let mut seen = BTreeSet::new();
        let mut change = self.version.history.as_ref();
        while let Some(current) = change {
            if seen.insert(&current.selector)
                && let Some(state) = self.get(&current.selector)
            {
                result.push((&current.selector, state));
                if result.len() >= limit {
                    break;
                }
            }
            change = current.parent.as_ref();
        }
        result
    }
}

trait RecordedStateKey {
    fn compare(&self, selector: &ProgramPointSelector) -> std::cmp::Ordering;
    fn to_selector(&self) -> ProgramPointSelector;
    /// Whether the key is a path through the statements as written, which
    /// is recorded under the `region(N)` it resolves to.
    fn is_source_path(&self) -> bool;
}

impl RecordedStateKey for ProgramPointSelector {
    fn compare(&self, selector: &ProgramPointSelector) -> std::cmp::Ordering {
        self.cmp(selector)
    }

    fn to_selector(&self) -> ProgramPointSelector {
        self.clone()
    }

    fn is_source_path(&self) -> bool {
        matches!(
            self,
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Path(_),
                ..
            })
        )
    }
}

impl RecordedStateKey for ProgramPointRef {
    fn compare(&self, selector: &ProgramPointSelector) -> std::cmp::Ordering {
        ProgramPointSelector::ProgramPoint(self.clone()).cmp(selector)
    }

    fn to_selector(&self) -> ProgramPointSelector {
        ProgramPointSelector::ProgramPoint(self.clone())
    }

    fn is_source_path(&self) -> bool {
        matches!(self.region, CodeRegionRef::Path(_))
    }
}

impl std::fmt::Debug for RecordedStates {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.debug_map().entries(self.iter()).finish()
    }
}

impl PartialEq for RecordedStates {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for RecordedStates {}

fn recorded_state_height(node: Option<&std::sync::Arc<RecordedStateNode>>) -> u8 {
    node.map_or(0, |node| node.height)
}

fn recorded_state_node(
    selector: ProgramPointSelector,
    state: Option<ExecutionState>,
    left: Option<std::sync::Arc<RecordedStateNode>>,
    right: Option<std::sync::Arc<RecordedStateNode>>,
) -> std::sync::Arc<RecordedStateNode> {
    #[cfg(test)]
    RECORDED_STATE_NODE_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
    let height =
        1 + recorded_state_height(left.as_ref()).max(recorded_state_height(right.as_ref()));
    std::sync::Arc::new(RecordedStateNode {
        selector,
        state,
        left,
        right,
        height,
    })
}

fn recorded_state_balance(
    selector: ProgramPointSelector,
    state: Option<ExecutionState>,
    mut left: Option<std::sync::Arc<RecordedStateNode>>,
    mut right: Option<std::sync::Arc<RecordedStateNode>>,
) -> std::sync::Arc<RecordedStateNode> {
    let balance = i16::from(recorded_state_height(left.as_ref()))
        - i16::from(recorded_state_height(right.as_ref()));
    if balance > 1 {
        let left_root = left.as_ref().expect("left-heavy AVL node has a left child");
        if recorded_state_height(left_root.left.as_ref())
            < recorded_state_height(left_root.right.as_ref())
        {
            let pivot = left_root
                .right
                .as_ref()
                .expect("left-right AVL rotation has a pivot");
            left = Some(recorded_state_node(
                pivot.selector.clone(),
                pivot.state.clone(),
                Some(recorded_state_node(
                    left_root.selector.clone(),
                    left_root.state.clone(),
                    left_root.left.clone(),
                    pivot.left.clone(),
                )),
                pivot.right.clone(),
            ));
        }
        let pivot = left.as_ref().expect("left AVL rotation has a pivot");
        return recorded_state_node(
            pivot.selector.clone(),
            pivot.state.clone(),
            pivot.left.clone(),
            Some(recorded_state_node(
                selector,
                state,
                pivot.right.clone(),
                right,
            )),
        );
    }
    if balance < -1 {
        let right_root = right
            .as_ref()
            .expect("right-heavy AVL node has a right child");
        if recorded_state_height(right_root.right.as_ref())
            < recorded_state_height(right_root.left.as_ref())
        {
            let pivot = right_root
                .left
                .as_ref()
                .expect("right-left AVL rotation has a pivot");
            right = Some(recorded_state_node(
                pivot.selector.clone(),
                pivot.state.clone(),
                pivot.left.clone(),
                Some(recorded_state_node(
                    right_root.selector.clone(),
                    right_root.state.clone(),
                    pivot.right.clone(),
                    right_root.right.clone(),
                )),
            ));
        }
        let pivot = right.as_ref().expect("right AVL rotation has a pivot");
        return recorded_state_node(
            pivot.selector.clone(),
            pivot.state.clone(),
            Some(recorded_state_node(
                selector,
                state,
                left,
                pivot.left.clone(),
            )),
            pivot.right.clone(),
        );
    }
    recorded_state_node(selector, state, left, right)
}

fn recorded_state_insert(
    root: Option<&std::sync::Arc<RecordedStateNode>>,
    selector: ProgramPointSelector,
    state: Option<ExecutionState>,
) -> std::sync::Arc<RecordedStateNode> {
    let Some(root) = root else {
        return recorded_state_node(selector, state, None, None);
    };
    match selector.cmp(&root.selector) {
        std::cmp::Ordering::Less => recorded_state_balance(
            root.selector.clone(),
            root.state.clone(),
            Some(recorded_state_insert(root.left.as_ref(), selector, state)),
            root.right.clone(),
        ),
        std::cmp::Ordering::Greater => recorded_state_balance(
            root.selector.clone(),
            root.state.clone(),
            root.left.clone(),
            Some(recorded_state_insert(root.right.as_ref(), selector, state)),
        ),
        std::cmp::Ordering::Equal => {
            recorded_state_node(selector, state, root.left.clone(), root.right.clone())
        }
    }
}

/// [`RecordedStates::iter_newest_first`].
struct RecordedStatesNewestFirst<'a> {
    pending: Vec<&'a RecordedStateNode>,
}

impl<'a> RecordedStatesNewestFirst<'a> {
    fn push_right_spine(&mut self, mut node: Option<&'a RecordedStateNode>) {
        while let Some(current) = node {
            self.pending.push(current);
            node = current.right.as_deref();
        }
    }
}

impl<'a> Iterator for RecordedStatesNewestFirst<'a> {
    type Item = (&'a ProgramPointSelector, &'a ExecutionState);

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(node) = self.pending.pop() {
            self.push_right_spine(node.left.as_deref());
            if let Some(state) = &node.state {
                return Some((&node.selector, state));
            }
        }
        None
    }
}

fn recorded_state_entries<'a>(
    node: Option<&'a RecordedStateNode>,
    entries: &mut Vec<(&'a ProgramPointSelector, &'a ExecutionState)>,
) {
    let Some(node) = node else {
        return;
    };
    recorded_state_entries(node.left.as_deref(), entries);
    if let Some(state) = &node.state {
        entries.push((&node.selector, state));
    }
    recorded_state_entries(node.right.as_deref(), entries);
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpecArrayRef {
    point: SpecPoint,
    pointer: SpecExpression,
    element_type: ProgramType,
}

/// A lexical name is read at its declared or inferred type. It denotes a
/// variable in the enclosing `let` or match, so the key already names it.
/// A captured expression carries its own type.
#[derive(Clone, Debug, Eq, PartialEq)]
enum SpecBinding {
    Variable(Option<InterfaceType>),
    Expression(SpecExpression),
}

impl From<SpecExpression> for SpecBinding {
    fn from(value: SpecExpression) -> Self {
        Self::Expression(value)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpecElaborationContext {
    values: PersistentBinderMap<SpecBinding>,
    /// The shared index before entering this term's lexical bindings.
    /// A qualified program reference still reads the selected state's name.
    program_values: Option<PersistentBinderMap<SpecBinding>>,
    /// The array references and array states of those same names, set with
    /// `program_values`: a qualified pointer reads where its own array does.
    program_arrays: Option<(
        PersistentBinderMap<SpecArrayRef>,
        PersistentBinderMap<SpecPoint>,
    )>,
    /// The names a specification `let`, match arm or C-valued fold around
    /// this term binds by name when the kernel evaluates it. Such a binder
    /// captures a program variable that is lowered to its bare name.
    captured_names: PersistentBinderMap<()>,
    integer_values: PersistentBinderMap<crate::kernel::SpecIntegerExpression>,
    algebraic_values: PersistentBinderMap<SpecAlgebraicExpression>,
    array_refs: PersistentBinderMap<SpecArrayRef>,
    /// The resource each bound `Resource` name holds: a theorem
    /// application's resource parameters, bound to the resources its
    /// arguments name. A resource value names no state, so it reads the
    /// same in every one.
    resource_values: PersistentBinderMap<crate::kernel::Resource>,
    /// The point a bound array name reads at, when its binding names a state
    /// of its own. A theorem argument that names another state (`old(a)`,
    /// `at(point, a)`) binds the parameter to that state's array reference, and
    /// an array reference is a point as well as a pointer; without this the
    /// clause's indexing would read at the application's current point. Only a
    /// binding that names another state appears here, so an ordinary array
    /// name keeps reading at `current_point` and carries no state.
    array_points: PersistentBinderMap<SpecPoint>,
    /// This is the body of a predicate opened from its recorded arguments,
    /// whose arrays are at different states, or a predicate such a body
    /// applies. Every array parameter then names its
    /// state, and a read through a pointer that starts from none of them is
    /// refused: the state its pointer belongs to is not known.
    arrays_at_different_states: bool,
    current_point: SpecPoint,
    current_loop_entry: Option<usize>,
    function_contract: bool,
    /// The context is the function entry (`old(...)`), so a resource count
    /// is the entry's population, not the current one.
    at_function_entry: bool,
    /// The recorded state a proof state names, when the context is one:
    /// a resource count there is that state's population, which the spec
    /// form cannot name and the elaboration evaluates.
    reference_state: Option<ExecutionState>,
    call_result_point: Option<ProgramPointSelector>,
    /// Bare `result` names the internal contract-return binding here;
    /// explicit C bindings keep their source identifier and value.
    contract_result_in_scope: bool,
    /// This proof is checking an exceptional function exit.
    at_exceptional_exit: bool,
    /// A fixed return value, separate from all lexical bindings.
    contract_result: Option<RetainedProgramValue>,
    /// The type of the exception an exceptional postcondition's
    /// `exception` names, where the context binds it.
    contract_exception_type: Option<ProgramType>,
    /// Preserve native address checks inside the `defined(...)` special form.
    checking_definedness: bool,
    /// The context is closed to the C declarations of the function being
    /// lowered, as an inlined predicate's body is: its names are the
    /// parameters it binds.
    hides_declarations: bool,
    /// The proof locals bound to captured machine values: Click names that
    /// shadow the program's names in every state the context reads.
    proof_local_values: PersistentBinderMap<SpecExpression>,
}

impl Default for SpecElaborationContext {
    fn default() -> Self {
        Self {
            values: PersistentBinderMap::default(),
            program_values: None,
            program_arrays: None,
            captured_names: PersistentBinderMap::default(),
            integer_values: PersistentBinderMap::default(),
            algebraic_values: PersistentBinderMap::default(),
            array_refs: PersistentBinderMap::default(),
            resource_values: PersistentBinderMap::default(),
            array_points: PersistentBinderMap::default(),
            arrays_at_different_states: false,
            current_point: SpecPoint::Current,
            current_loop_entry: None,
            at_function_entry: false,
            function_contract: false,
            reference_state: None,
            call_result_point: None,
            contract_result_in_scope: false,
            at_exceptional_exit: false,
            contract_result: None,
            contract_exception_type: None,
            checking_definedness: false,
            hides_declarations: false,
            proof_local_values: PersistentBinderMap::default(),
        }
    }
}

impl SpecElaborationContext {
    fn under_lexical_binding(&self) -> Self {
        let mut inner = self.clone();
        if inner.program_values.is_none() {
            inner.program_values = Some(self.values.clone());
            inner.program_arrays = Some((self.array_refs.clone(), self.array_points.clone()));
        }
        inner
    }

    /// Bind `name` as a binder the kernel evaluates by name.
    fn bind_by_name(&mut self, name: &SurfaceBinder, ty: Option<InterfaceType>) {
        self.values.insert(name, SpecBinding::Variable(ty));
        self.captured_names.insert(name, ());
    }

    fn with_current_point(current_point: SpecPoint) -> Self {
        Self {
            current_point,
            ..Self::default()
        }
    }

    /// The state this context reads at, with none of its names bound: the
    /// context an unfolded predicate's body lowers in, its parameters bound
    /// after. A resource count in the body then counts the population this
    /// context reads, as the predicate applied here would.
    fn state_only(&self) -> Self {
        Self {
            arrays_at_different_states: self.arrays_at_different_states,
            current_point: self.current_point.clone(),
            current_loop_entry: self.current_loop_entry,
            function_contract: self.function_contract,
            at_function_entry: self.at_function_entry,
            reference_state: self.reference_state.clone(),
            call_result_point: self.call_result_point.clone(),
            at_exceptional_exit: self.at_exceptional_exit,
            checking_definedness: self.checking_definedness,
            hides_declarations: self.hides_declarations,
            ..Self::default()
        }
    }

    /// A loop clause's context. `iterations` is the loop's pass count, which
    /// each loop phase binds where it lowers the invariant; a program binding
    /// of that name is `program::iterations`.
    fn for_loop_invariant(loop_index: usize) -> Self {
        Self {
            current_loop_entry: Some(loop_index),
            integer_values: PersistentBinderMap::default().with_inserted(
                LOOP_ITERATIONS_NAME.to_string(),
                crate::kernel::SpecIntegerExpression::Term(
                    crate::kernel::IntegerTerm::var(crate::kernel::LOOP_ITERATIONS_VARIABLE).into(),
                ),
            ),
            ..Self::default()
        }
    }

    /// Ends every outer meaning of `name`, in every per-name map: call it
    /// before binding `name` inside this context, so that a binder that
    /// reuses a name inherits nothing from it.
    fn shadow(&mut self, name: &binders::SurfaceBinder) {
        let Self {
            values,
            integer_values,
            algebraic_values,
            array_refs,
            resource_values,
            array_points,
            proof_local_values,
            // The program's own names from outside the binders. A qualified
            // reference still reads them, so a binder does not end them.
            program_values: _,
            program_arrays: _,
            // The kernel's own binders, which still enclose the term.
            captured_names: _,
            // Not keyed by name. A new map must be named here to compile.
            arrays_at_different_states: _,
            current_point: _,
            current_loop_entry: _,
            function_contract: _,
            at_function_entry: _,
            reference_state: _,
            call_result_point: _,
            contract_result_in_scope: _,
            at_exceptional_exit: _,
            contract_result: _,
            contract_exception_type: _,
            checking_definedness: _,
            hides_declarations: _,
        } = self;
        values.remove(name);
        integer_values.remove(name);
        algebraic_values.remove(name);
        array_refs.remove(name);
        resource_values.remove(name);
        array_points.remove(name);
        proof_local_values.remove(name);
    }

    fn for_function_contract() -> Self {
        Self {
            function_contract: true,
            ..Self::default()
        }
    }

    fn old_state(
        &self,
        entry_values: &ProgramValueBindings,
        entry: Option<&ExecutionState>,
        current: Option<&ExecutionState>,
    ) -> Result<Self, String> {
        if self.function_contract {
            return Ok(Self {
                values: self.values.clone(),
                program_values: self.program_values.clone(),
                program_arrays: self.program_arrays.as_ref().map(|_| Default::default()),
                captured_names: self.captured_names.clone(),
                integer_values: self.integer_values.clone(),
                algebraic_values: self.algebraic_values.clone(),
                array_refs: PersistentBinderMap::default(),
                resource_values: self.resource_values.clone(),
                array_points: PersistentBinderMap::default(),
                arrays_at_different_states: self.arrays_at_different_states,
                current_point: SpecPoint::FunctionEntry,
                current_loop_entry: None,
                function_contract: true,
                at_function_entry: true,
                reference_state: None,
                call_result_point: None,
                contract_result_in_scope: false,
                at_exceptional_exit: false,
                contract_result: None,
                contract_exception_type: self.contract_exception_type,
                checking_definedness: self.checking_definedness,
                hides_declarations: self.hides_declarations,
                proof_local_values: self.proof_local_values.clone(),
            });
        }
        let entry = entry.ok_or_else(|| "`old(..)` has no entry state here".to_string())?;
        let mut values = entry_values
            .iter_retained()
            .map(|(name, value)| {
                (
                    name.clone(),
                    SpecBinding::from(SpecExpression::value(value.clone())),
                )
            })
            .collect::<BinderMap<_>>();

        // `program::name` reads the entry's own bindings, without the binders
        // around it.
        let program_values = self.program_values.is_some().then(|| {
            values
                .iter()
                .map(|(name, value)| (name, value.clone()))
                .collect()
        });

        // A `let` name the proof holds as an expression reads the same at
        // the entry. A name the entry records is a local, and a parameter's
        // binding in a proof is that local, not its argument: letting it win
        // here read `old(n)` as the current `n` once the body had reassigned
        // it, while the contract's `old(n)` correctly read the argument.
        let mut bound_here = self.values.clone();
        if let Some(current) = current {
            lowering::drop_locals_naming_another_object(&mut bound_here, entry, current);
        }
        for (name, value) in &bound_here {
            if !values.contains_key(&name) {
                values.insert(name.clone(), value.clone());
            }
        }
        // A proof local's captured value is the same in every state.
        for (name, value) in self.proof_local_values.iter() {
            values.insert(name.clone(), value.clone().into());
        }

        Ok(Self {
            values: values
                .iter()
                .map(|(name, value)| (name, value.clone()))
                .collect(),
            program_values,
            program_arrays: self.program_arrays.as_ref().map(|_| Default::default()),
            captured_names: self.captured_names.clone(),
            integer_values: self.integer_values.clone(),
            algebraic_values: self.algebraic_values.clone(),
            array_refs: PersistentBinderMap::default(),
            resource_values: self.resource_values.clone(),
            array_points: PersistentBinderMap::default(),
            arrays_at_different_states: self.arrays_at_different_states,
            current_point: SpecPoint::At(entry.program_point()),
            current_loop_entry: None,
            function_contract: false,
            at_function_entry: true,
            reference_state: None,
            call_result_point: None,
            // The return value is a logical proof binding, like `let`.
            // Historical C reads still use their own entry bindings.
            contract_result_in_scope: self.contract_result_in_scope,
            at_exceptional_exit: false,
            contract_result: self.contract_result.clone(),
            contract_exception_type: self.contract_exception_type,
            checking_definedness: self.checking_definedness,
            hides_declarations: self.hides_declarations,
            proof_local_values: self.proof_local_values.clone(),
        })
    }
}

#[derive(Clone, Debug)]
pub struct ContractSegment {
    state: ContractSegmentState,
    base: ProgramExpression,
    start: ProgramExpression,
    end: ProgramExpression,
    surface: ContractSegmentSurface,
    /// `uninitialized(p[a..b])`: the callee holds these bytes but makes no
    /// claim that they are initialized. The callee's proof starts with them
    /// unwritten; a produced range reaches the caller unwritten.
    uninitialized: bool,
    /// The type of the cells a plain range steps through: the pointee of its
    /// base's type, as the elaborator gives it from the declarations of the
    /// function whose contract the range belongs to. `None` until that
    /// elaboration runs, and for ranges whose cells another surface form
    /// types (a field, a struct range, an object). Derived from the base, so
    /// equality and hashing ignore it.
    element_type: Option<ProgramType>,
}

impl PartialEq for ContractSegment {
    fn eq(&self, other: &Self) -> bool {
        self.state == other.state
            && self.base == other.base
            && self.start == other.start
            && self.end == other.end
            && self.surface == other.surface
            && self.uninitialized == other.uninitialized
    }
}

impl Eq for ContractSegment {}

impl std::hash::Hash for ContractSegment {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.state.hash(state);
        self.base.hash(state);
        self.start.hash(state);
        self.end.hash(state);
        self.surface.hash(state);
        self.uninitialized.hash(state);
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum ContractSegmentSurface {
    Range {
        base: SyntaxTerm,
        start: SyntaxTerm,
        end: SyntaxTerm,
    },
    RecordRange {
        base: SyntaxTerm,
        start: SyntaxTerm,
        end: SyntaxTerm,
        layout: std::sync::Arc<RecordRangeLayout>,
    },
    Field {
        /// How the contract spelled the struct the field belongs to, when the
        /// parse had it. A base reached through a link reads as `old->left`
        /// there, which is what the user wrote; the lowered `ProgramExpression` for
        /// the same place names a typed load at a byte offset.
        base: Option<Box<SyntaxTerm>>,
        name: String,
        /// A field's declared type, before projecting an inline array's
        /// elements. An unresolved field retains its name for elaboration.
        ty: Option<ProgramType>,
    },
    /// A contiguous run of equal-width scalar slots, used only as a
    /// spatial operand. The slots need not have the same value type.
    FieldSpan {
        base: Option<Box<SyntaxTerm>>,
        fields: Vec<(String, ProgramType)>,
    },
    /// One whole struct object, with the layout its struct declares: a
    /// pointer's object is laid out by its pointee's declaration, however
    /// the pointer was reached (a parameter, a field load, a cast).
    Object(std::sync::Arc<RecordRangeLayout>),
    ObjectPlace {
        name: crate::kernel::BindingName,
        layout: std::sync::Arc<RecordRangeLayout>,
    },
}

/// The imported ABI retained by one range of whole records. Hash the
/// nominal name and size without walking every field; equality still checks
/// the complete ABI, so different layouts cannot be conflated.
#[derive(Clone, Debug, Eq, PartialEq)]
struct RecordRangeLayout {
    layout: crate::languages::interface::RecordLayout,
}

impl std::hash::Hash for RecordRangeLayout {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.layout.record_type(), state);
        std::hash::Hash::hash(&self.layout.size(), state);
    }
}

impl ContractSegment {
    pub(crate) fn is_uninitialized(&self) -> bool {
        self.uninitialized
    }

    /// A scalar field's slot runs to the next field, so its trailing bytes
    /// are padding; the value is the field type's width at its start.
    pub(crate) fn scalar_field_value_bytes(&self) -> Option<u32> {
        match &self.surface {
            ContractSegmentSurface::Field { ty: Some(ty), .. }
                if !ty.is_aggregate() && !self.spans_symbolic_object() =>
            {
                Some(ty.byte_width())
            }
            _ => None,
        }
    }

    pub(crate) fn into_uninitialized(mut self) -> Self {
        self.uninitialized = true;
        self
    }

    /// The written base and bounds of a range segment.
    ///
    /// A diagnostic that names the cell a single-cell condition came from
    /// reads them here: the cell is `<base>[<start>]`, which is the spelling
    /// the reader has in front of them.
    pub(crate) fn surface_range(&self) -> Option<(&SyntaxTerm, &SyntaxTerm, &SyntaxTerm)> {
        match &self.surface {
            ContractSegmentSurface::Range { base, start, end }
            | ContractSegmentSurface::RecordRange {
                base, start, end, ..
            } => Some((base, start, end)),
            ContractSegmentSurface::Field { .. }
            | ContractSegmentSurface::FieldSpan { .. }
            | ContractSegmentSurface::Object(_)
            | ContractSegmentSurface::ObjectPlace { .. } => None,
        }
    }

    /// Whether the segment is a whole object of a symbolic layout, its end
    /// that layout's `sizeof`: a range of bytes, whatever its base's type.
    pub(crate) fn spans_symbolic_object(&self) -> bool {
        self.end
            .machine_word(crate::kernel::MachineIntegerType::UInt64)
            .is_some_and(|word| {
                matches!(
                    crate::kernel::SymbolicLayoutName::of_operand(word),
                    Some((_, None))
                ) || crate::kernel::TypeParameterName::of_size_operand(word).is_some()
            })
    }

    /// Whether the segment is the whole object of an abstract type, `*p`.
    /// The parser refuses the range spelling of one: `p[0..sizeof(T)]` counts
    /// `T`s, not bytes, once an instance gives `T` a size.
    pub(crate) fn is_abstract_object(&self) -> bool {
        matches!(self.element_type, Some(ProgramType::Parameter(_))) && self.spans_symbolic_object()
    }

    /// The width of the elements this range steps by, where its surface
    /// form or the elaboration of its base gives one: a field's width, a
    /// struct range's struct size, or the width of the cell type a plain
    /// range's elaborated base points to.
    pub(crate) fn stored_element_width(&self) -> Option<u32> {
        if self.spans_symbolic_object() {
            return Some(1);
        }
        match &self.surface {
            ContractSegmentSurface::Field { .. } => {
                self.field_element_type().map(ProgramType::byte_width)
            }
            ContractSegmentSurface::FieldSpan { fields, .. } => {
                fields.first().map(|(_, ty)| ty.byte_width())
            }
            ContractSegmentSurface::RecordRange { layout, .. } => Some(layout.layout.size_bytes()),
            // A type parameter's size is not the range's to give: the
            // definitions in scope say whether its pointers step.
            ContractSegmentSurface::Range { .. } => self
                .element_type
                .filter(|ty| !matches!(ty, ProgramType::Parameter(parameter) if parameter.has_abstract_size()))
                .map(ProgramType::byte_width),
            ContractSegmentSurface::Object(layout)
            | ContractSegmentSurface::ObjectPlace { layout, .. } => {
                // The parser represents a zero-sized object as 0..0 in bytes.
                Some(layout.layout.size_bytes().max(1))
            }
        }
    }

    /// This range with the cell type elaboration gave its base.
    pub(in crate::surface) fn set_elaborated_element_type(&mut self, element_type: ProgramType) {
        self.element_type = Some(element_type);
    }

    /// The type of the cells this segment covers: a field's declared type,
    /// or the type a plain range's elaborated base points to. The record
    /// layout places the fields of whole objects and struct ranges. A
    /// symbolic layout names its extent in bytes.
    /// `None` for a range elaboration did not type.
    pub(crate) fn cell_type(&self) -> Option<ProgramType> {
        if self.spans_symbolic_object() {
            return Some(ProgramType::UInt8);
        }
        match &self.surface {
            ContractSegmentSurface::Field { .. } => self.field_element_type(),
            ContractSegmentSurface::FieldSpan { .. } => None,
            ContractSegmentSurface::Range { .. } => self.element_type,
            ContractSegmentSurface::RecordRange { layout, .. }
            | ContractSegmentSurface::Object(layout)
            | ContractSegmentSurface::ObjectPlace { layout, .. } => layout
                .layout
                .record_type()
                .map(InterfaceType::to_kernel_type),
        }
    }

    /// The width of the cells this segment steps by
    /// ([`Self::stored_element_width`]). A whole object uses its layout's size.
    pub(crate) fn cell_width(&self) -> Option<u32> {
        self.stored_element_width()
    }

    /// Project the declared field to the cells a memory range covers.
    /// A union is opaque byte storage. Naming its storage permits no
    /// particular member read.
    fn field_storage_type(ty: ProgramType) -> ProgramType {
        match ty {
            ProgramType::Union(_) => ProgramType::UInt8,
            _ => ty.without_array_bounds(),
        }
    }

    pub(crate) fn field_element_type(&self) -> Option<ProgramType> {
        match &self.surface {
            ContractSegmentSurface::Field { ty, .. } => ty.map(Self::field_storage_type),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ContractSegmentState {
    Current,
    Old,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ComparisonOperator {
    Equal,
    NotEqual,
    In,
    LessThan,
    LessEqual,
    GreaterThan,
    GreaterEqual,
}

impl From<crate::kernel::CompareRelation> for ComparisonOperator {
    fn from(relation: crate::kernel::CompareRelation) -> Self {
        use crate::kernel::CompareRelation;
        match relation {
            CompareRelation::Equal => Self::Equal,
            CompareRelation::LessThan => Self::LessThan,
            CompareRelation::LessEqual => Self::LessEqual,
            CompareRelation::GreaterThan => Self::GreaterThan,
            CompareRelation::GreaterEqual => Self::GreaterEqual,
        }
    }
}

impl From<crate::kernel::IntegerComparisonOperator> for ComparisonOperator {
    fn from(operator: crate::kernel::IntegerComparisonOperator) -> Self {
        use crate::kernel::IntegerComparisonOperator as Op;
        match operator {
            Op::Equal => ComparisonOperator::Equal,
            Op::NotEqual => ComparisonOperator::NotEqual,
            Op::LessThan => ComparisonOperator::LessThan,
            Op::LessEqual => ComparisonOperator::LessEqual,
            Op::GreaterThan => ComparisonOperator::GreaterThan,
            Op::GreaterEqual => ComparisonOperator::GreaterEqual,
        }
    }
}

impl ComparisonOperator {
    fn complement(self) -> Option<Self> {
        Some(match self {
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
            Self::LessThan => Self::GreaterEqual,
            Self::LessEqual => Self::GreaterThan,
            Self::GreaterThan => Self::LessEqual,
            Self::GreaterEqual => Self::LessThan,
            Self::In => return None,
        })
    }

    fn symbol(self) -> &'static str {
        match self {
            Self::Equal => "==",
            Self::NotEqual => "!=",
            Self::In => "in",
            Self::LessThan => "<",
            Self::LessEqual => "<=",
            Self::GreaterThan => ">",
            Self::GreaterEqual => ">=",
        }
    }
}

impl fmt::Display for ComparisonOperator {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(self.symbol())
    }
}

/// A `.click` `by` clause proving one theorem.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceProof {
    Default,
    Tactic(SmartTactic),
    Script(Vec<ProofTactic>),
}

#[doc(hidden)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedStatementTransition {
    pub(crate) native_step: std::sync::Arc<crate::kernel::SymbolicExecutionPath>,
    pub(crate) call_result: Option<RetainedProgramValue>,
    /// The call's by-value aggregate parameters as it bound them, recorded
    /// as the call region's parameter point (`R.parameter(name)`).
    pub(crate) theorem: Theorem,
    /// The kernel fact context the theorem was proved under; retained with
    /// the theorem so the proof object checks its premises against exactly that.
    pub(crate) context: PureFactContext,
    pub(crate) outcome: StatementOutcome,
    pub(crate) execution_facts: crate::kernel::ExecutionFacts,
    pub(crate) path_facts: Vec<Proposition>,
    pub(crate) obligations: Vec<ProofObligation>,
    pub(crate) pure_facts: PureFactList,
    /// Facts emitted by this statement transition itself, after applying the
    /// same state transports reflected in `pure_facts`. This is an
    /// output-sized semantic delta; it deliberately excludes inherited
    /// ambient facts without rediscovering them by set difference.
    pub(crate) introduced_facts: Vec<Proposition>,
    /// Exact clause indices retained by the loop producer, with the same
    /// checked transports as the emitted facts. No positional inference.
    pub(crate) loop_invariant_correspondence: Vec<(usize, Proposition)>,
    /// The loop head's pass count the facts state over, recorded so a proof
    /// past the loop spells it `loop(i).iterations`.
    pub(crate) loop_iterations: Option<crate::kernel::KernelTerm>,
    /// The loop head state a loop rule's exit path left from: `loop(i).head`.
    pub(crate) loop_head: Option<crate::kernel::ExecutionState>,
    pub(crate) prerequisite_derivations: Vec<PropositionDerivation>,
    /// Exact entry-state facts consumed while planning this
    /// transition. Kept outside the kernel theorem so collecting certificate
    /// premises cannot perturb execution paths or fresh identities.
    pub(crate) planning_premises: Vec<Proposition>,
    pub(crate) fact_transports: Vec<CertifiedFactTransport>,
    /// Kernel-produced load equation metadata from this exact transition.
    /// This is carried separately from propositions so presentation can use
    /// the producer's state/pointer identity without inferring it from
    /// ambient state.
    pub(crate) generated_load_bindings: Vec<crate::kernel::GeneratedLoadBinding>,
    /// Exact source identities emitted by producer facts in this transition.
    pub(crate) generated_load_source_events: Vec<crate::kernel::GeneratedLoadSourceEvent>,
    /// Checked stable-view call evidence produced by this exact transition.
    /// The loop planner forwards it to the kernel exit candidate instead of
    /// reconstructing it from the post-state.
    pub(crate) borrow_evidence: crate::kernel::CheckedBorrowCallEvidenceSequence,
}

#[doc(hidden)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertifiedFactTransport {
    pub(crate) source: Proposition,
    pub(crate) target: Proposition,
    pub(crate) theorem: Theorem,
    pub(crate) statement_local: bool,
    /// Exact facts the bounded frame check consumed to carry `source`
    /// across the statement effect; check frames the fact from exactly
    /// these.
    pub(crate) frame_premises: Vec<Proposition>,
}

/// A tactic in an explicit `.click` proof script.
///
/// Tactics are classified by [`ProofTactic::class`]. A `SourceProof::Script`
/// certificate is not considered fully expanded while it contains a smart
/// tactic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofTactic {
    CloseInvariantsBy(Vec<ProofTactic>),
    /// `let name = <point>;`: names a program point for later `at(name,
    /// ...)`. The parser reads each such use as the point itself, so this
    /// step changes no state; it keeps the written item.
    PointLet {
        name: String,
        point: ProgramPointRef,
    },
    /// A `step` form followed by proofs of the obligations its fast path
    /// leaves open: `step() by { ... }` or `step() { requires P by ...; }`.
    StepProved {
        step: Box<ProofTactic>,
        proof: StepProof,
    },
    Step,
    StepContract(ContractApplication),
    /// Name the scalar value assigned by this checked statement.
    StepBind(String),
    StepCall(CallBinderTransport),
    /// `name(args, { binder: instance })`: one application of a user-defined
    /// tactic's verified contract, with no C statement.
    UserTactic(CallBinderTransport),
    /// A tactic Click adds to a script, never written in source: the end of
    /// a user-defined tactic's proof steps its procedure's `return` and
    /// closes its claims. It occupies no source position, so the tactics
    /// the author wrote keep their source indices; indexing unwraps it.
    Synthetic(Box<ProofTactic>),
    SmartExecute,
    ExecuteUntil(ExecutionPoint),
    Reveal(SyntaxProposition),
    UnfoldResource(ResourceClause),
    ReleaseView(ResourceClause),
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
    Induct {
        parameter: String,
        hypothesis: String,
    },
    ApplyInduction {
        hypothesis: String,
        arguments: Vec<SyntaxTerm>,
    },
    /// Apply an established implication, proving its antecedents.
    ApplyFact(SyntaxProposition),
    ApplyFactUsing {
        fact: SyntaxProposition,
        premises: Vec<SyntaxProposition>,
    },
    ApplyTheorem(TheoremApplication),
    /// A candidate step embedded in a generated script before checking.
    #[doc(hidden)]
    PlannedStep(std::sync::Arc<proof_certificate::ProofStep>),
    Have(ProofHave),
    Open(ProofOpen),
    If(ProofIf),
    Match(std::sync::Arc<ProofMatch>),
    Cases(ProofCases),
    Both(ProofBoth),
    All(ProofAll),
    Branch(ProofBranch),
    SwitchBranch(std::sync::Arc<ProofSwitchBranch>),
    Finish,
    CallOutcomes(ProofCallOutcomes),
    Loop(StructuralClause),
    ObserveResource(ResourceClause),
    ObserveSubject(ResourceSubject),
    /// Checked operation on iterated guarded ownership.
    Iterated(IteratedTactic),
    Witness(ProofWitness),
    LetSatisfy(ProofLetSatisfy),
    CheckTerminationLocal(String),
    CheckTerminationComponent {
        function: String,
        strict: bool,
    },
    CheckTerminationCallbacks,
    Close,
    /// A checked execution-path refutation carried through certificate rendering.
    /// The parser reads its written `close()` as `Close`.
    CloseUnreachable,
    CloseByFact,
    CheckUintn(Vec<SyntaxProposition>),
    ArithmeticUsing(Vec<SyntaxProposition>),
    /// An internal introduction step used while building a checked scope.
    Intro,
    /// Internal named introductions used by proof plans and their certificates.
    IntroAs(String),
    IntroBinder(SurfaceBinder),
    /// A source introduction and the proof of its opened goal.
    IntroBlock {
        binder: Option<SurfaceBinder>,
        body: Vec<ProofTactic>,
    },
    Enumerate,
    CloseInvariants,
    Rewrite(SyntaxProposition),
    /// Substitute consecutive universal binders, preserving the residual body and guards.
    Instantiate {
        quantified: SyntaxProposition,
        arguments: Vec<SyntaxTerm>,
    },
    Solve,
    /// The driver schedules ordinary `close()` for every remaining claim.
    /// This has no written spelling; explicit `close()` selects one goal.
    ImplicitSolve,
    Deduce(ProofDeduce),

    /// Dev-only proof hole. Closes the enclosing proof unit without checking
    /// anything. Parses only while `verification::with_allow_sorry` is active
    /// (set solely by `click verify --allow-sorry`); every other use is
    /// rejected, and admissions are reported loudly and rejected by
    /// `click audit`, `click expand`, and the gate.
    Sorry,
}

/// Whether these tactics are exactly one complete `sorry` body: a whole
/// contract admitted without checking, like an `extern` declaration.
/// A `sorry` nested inside a script is admitted goal-by-goal by the linear
/// script runner (with a loud warning).
pub fn is_complete_sorry_body(tactics: &[ProofTactic]) -> bool {
    matches!(tactics, [ProofTactic::Sorry])
}

/// Whether `sorry` appears anywhere except as a complete `have` body.
/// Such positions cannot be admitted minimally (a bare `sorry` would cover
/// an unbounded suffix), so they are rejected with a diagnostic. A `sorry`
/// that is a complete `have` body is admitted by the `have` solver.
pub fn sorry_outside_have_bodies(tactics: &[ProofTactic]) -> bool {
    tactics
        .iter()
        .any(|tactic| tactic_sorry_outside_have(tactic, false))
}

fn tactic_sorry_outside_have(tactic: &ProofTactic, in_have: bool) -> bool {
    if matches!(tactic, ProofTactic::Sorry) {
        return !in_have;
    }
    // An obligation proves a fact as a `have` does.
    tactic.children().into_iter().any(|child| match child {
        TacticChild::Continuing(proof) => child_proof_sorry_outside_have(proof, in_have),
        TacticChild::Obligation(proof) => child_proof_sorry_outside_have(proof, true),
    })
}

fn child_proof_sorry_outside_have(proof: ChildProof<'_>, in_have: bool) -> bool {
    match proof {
        ChildProof::Script(tactics) => tactic_sorry_outside_have_in(tactics, in_have),
        ChildProof::Source(proof) => source_proof_sorry_outside_have(proof, in_have),
    }
}

fn tactic_sorry_outside_have_in(tactics: &[ProofTactic], in_have: bool) -> bool {
    tactics
        .iter()
        .any(|tactic| tactic_sorry_outside_have(tactic, in_have))
}

fn source_proof_sorry_outside_have(proof: &SourceProof, in_have: bool) -> bool {
    match proof {
        SourceProof::Script(tactics) => tactic_sorry_outside_have_in(tactics, in_have),
        SourceProof::Default | SourceProof::Tactic(_) => false,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SimpleTactic {
    /// `let name = <point>;`, which names a program point.
    PointLet,
    StatementTransition,
    /// One application of a user-defined tactic's verified contract.
    UserTactic,
    Reveal,
    UnfoldResource,
    ObserveResource,
    Induct,
    ApplyInduction,
    ApplyTheorem,
    Witness,
    LetSatisfy,
    Termination,
    CheckUintn,
    CloseByFact,
    Intro,
    Enumerate,
    Rewrite,
    Instantiate,
    FoldResource,
    CreateResource,
    DestroyResource,
    ReleaseView,
    IteratedOwnership,
}

/// The smart tactics, each one engine
/// (`docs/concepts/smart-and-simple-tactics.md`): `close()` closes one goal
/// and wraps `arithmetic`; `execute` runs C; `step_until` is a variant
/// of `execute`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmartTacticKind {
    Arithmetic,
    Solve,
    Execute,
}

/// What a smart site searches with. Each runs on the smart budget, is
/// refused by a certificate, and is replaced by `click expand`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmartSite {
    /// A smart tactic engine.
    Engine(SmartTacticKind),
    /// Bare `close_invariants()`: a fixed expansion into
    /// `close_invariants() by { ... }` with `close()` on each member.
    CloseInvariants,
    /// What an omitted proof and the end of a script mean: execute the C
    /// that remains and `close()` each open goal.
    Implicit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ControlTactic {
    Intro,
    Match,
    CloseInvariants,
    /// A `step` with proofs of its open obligations.
    StepProofs,
    Both,
    Have,
    Open,
    If,
    Cases,
    Branch,
    Finish,
    CallOutcomes,
    Loop,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TacticClass {
    Simple(SimpleTactic),
    Smart(SmartSite),
    Control(ControlTactic),
    /// Dev-only proof hole; never a real proof step. Anything that would
    /// expand, certify, or audit a tactic must reject this class outright.
    Sorry,
}

impl TacticClass {
    /// The class of a smart tactic itself.
    pub fn smart(kind: SmartTacticKind) -> Self {
        Self::Smart(SmartSite::Engine(kind))
    }
}

/// One user-selectable proof-tactic form exposed by the Surface Click parser.
/// Internal planner-only variants don't appear in this registry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PublicTacticForm {
    /// Reserved name, independent of how the reference illustrates the form.
    /// User-defined calls have no built-in name.
    pub builtin_name: Option<&'static str>,
    pub id: &'static str,
    pub syntax: &'static str,
    pub class: &'static str,
}

/// Canonical public tactic forms used by the reference coverage test.
pub const PUBLIC_TACTIC_FORMS: &[PublicTacticForm] = &[
    PublicTacticForm {
        builtin_name: Some("let"),
        id: "point-let",
        syntax: "let name = <point>;",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step",
        syntax: "step()",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-result",
        syntax: "let { result: name } = step()",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-contract",
        syntax: "step(Contract)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-contract-application",
        syntax: "step(Contract, { handle: instance, ... })",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-call",
        syntax: "step(callee, { binder: instance })",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-contract-map",
        syntax: "step(Contract, { binder: instance })",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-by",
        syntax: "step(...) by { ... }",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("step"),
        id: "step-requires",
        syntax: "step(...) { requires P by ...; }",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: None,
        id: "user-tactic",
        syntax: "name(args, { binder: instance })",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("step_until"),
        id: "step-until",
        syntax: "step_until",
        class: "smart",
    },
    PublicTacticForm {
        builtin_name: Some("reveal"),
        id: "reveal-function",
        syntax: "reveal(f(args))",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("reveal"),
        id: "reveal-predicate",
        syntax: "reveal(P(args))",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("unfold"),
        id: "unfold-resource",
        syntax: "unfold(resource(args))",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("create"),
        id: "create-resource",
        syntax: "create(resource)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("destroy"),
        id: "destroy-resource",
        syntax: "destroy(resource)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("fold"),
        id: "fold-resource",
        syntax: "fold(resource)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("release_view"),
        id: "release-view",
        syntax: "release_view(range)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("unfold"),
        id: "unfold-slot",
        syntax: "unfold(resource(args)[i])",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("fold"),
        id: "fold-slot",
        syntax: "fold(resource(args)[i])",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("fold"),
        id: "fold-iterated-clause",
        syntax: "fold(resource(args)[..])",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("unfold"),
        id: "unfold-iterated-clause",
        syntax: "unfold(resource(args)[..])",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("induct"),
        id: "induct",
        syntax: "let ih = induct(value)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("match"),
        id: "proof-match",
        syntax: "match value [ensuring { ... }] { Type::Variant(fields)",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("apply"),
        id: "apply-induction",
        syntax: "apply(ih(m))",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("apply"),
        id: "apply-fact",
        syntax: "apply(fact)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("apply"),
        id: "apply-theorem",
        syntax: "apply(theorem(args))",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("have"),
        id: "have",
        syntax: "have P by",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("with"),
        id: "with",
        syntax: "with(resource)",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("if"),
        id: "if",
        syntax: "if P",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("cases"),
        id: "cases",
        syntax: "cases {",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("all"),
        id: "all",
        syntax: "all {",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("branch"),
        id: "branch",
        syntax: "branch",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("finish"),
        id: "finish",
        syntax: "finish()",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("outcomes"),
        id: "outcomes",
        syntax: "outcomes { returned => { ... } threw => { ... } }",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("loop"),
        id: "loop",
        syntax: "loop",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("observe"),
        id: "observe-resource",
        syntax: "observe(resource)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("witness"),
        id: "witness",
        syntax: "witness(",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("obtain"),
        id: "obtain",
        syntax: "= obtain(",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("close"),
        id: "close",
        syntax: "close()",
        class: "smart",
    },
    PublicTacticForm {
        builtin_name: Some("intro"),
        id: "intro",
        syntax: "intro() { ... }",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("intro"),
        id: "intro-as",
        syntax: "intro(name) { ... }",
        class: "control",
    },
    PublicTacticForm {
        builtin_name: Some("enumerate"),
        id: "enumerate",
        syntax: "enumerate()",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("rewrite"),
        id: "rewrite",
        syntax: "rewrite(from, to)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("instantiate"),
        id: "instantiate",
        syntax: "instantiate(F, value, ...)",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("check_uintn"),
        id: "check-uintn",
        syntax: "check_uintn(",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("deduce"),
        id: "deduce",
        syntax: "deduce(",
        class: "smart",
    },
    PublicTacticForm {
        builtin_name: Some("check_termination_local"),
        id: "check-termination-local",
        syntax: "check_termination_local(",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("check_termination_component"),
        id: "check-termination-component",
        syntax: "check_termination_component(",
        class: "simple",
    },
    PublicTacticForm {
        builtin_name: Some("check_termination_callbacks"),
        id: "check-termination-callbacks",
        syntax: "check_termination_callbacks()",
        class: "simple",
    },
];

mod proof_certificate;
pub use proof_certificate::*;

/// One child proof of a structured tactic, as [`ProofTactic::children`]
/// yields it.
#[derive(Clone, Copy)]
pub(crate) enum TacticChild<'a> {
    /// A block that continues the tactic's own proof: an `if`, `branch`,
    /// `match`, `cases`, induction or `outcomes` arm, a `with` body, a side
    /// of `both`, a `close_invariants by` body, or a loop's `initialize` or
    /// `maintain` proof.
    Continuing(ChildProof<'a>),
    /// A proof of a separate proposition, as a `have` body is: a `have`, the
    /// close proof of a `with`, or a step's obligation proofs.
    Obligation(ChildProof<'a>),
}

/// The written form of a child proof.
#[derive(Clone, Copy)]
pub(crate) enum ChildProof<'a> {
    Script(&'a [ProofTactic]),
    /// A `have`, step-requirement or loop proof, which may be the default
    /// proof or a smart tactic instead of a script.
    Source(&'a SourceProof),
}

impl<'a> ChildProof<'a> {
    /// The written tactics, when the child is a script.
    pub(crate) fn tactics(self) -> Option<&'a [ProofTactic]> {
        match self {
            Self::Script(tactics) => Some(tactics),
            Self::Source(proof) => proof.tactics(),
        }
    }
}

impl ProofTactic {
    /// Every child proof of this tactic, in source order. This is the one
    /// place that knows where each structured tactic keeps its children: a
    /// traversal matches the tactics it treats specially and recurses
    /// through this for the rest, so a new control tactic is visited
    /// everywhere once it is listed here. A leaf has no children. The step a
    /// `StepProved` proves is a leaf of the tactic, not a child proof.
    pub(crate) fn children(&self) -> Vec<TacticChild<'_>> {
        use ChildProof::{Script, Source};
        use TacticChild::{Continuing, Obligation};
        match self {
            Self::CloseInvariantsBy(body) => vec![Continuing(Script(body))],
            Self::StepProved { proof, .. } => match proof {
                StepProof::By(body) => vec![Obligation(Script(body))],
                StepProof::Requires(entries) => entries
                    .iter()
                    .map(|entry| Obligation(Source(&entry.have.proof)))
                    .collect(),
            },
            Self::Have(have) => vec![Obligation(Source(&have.proof))],
            Self::IntroBlock { body, .. } => vec![Obligation(Script(body))],
            Self::Open(open) => vec![Continuing(Script(&open.tactics))],
            Self::If(proof_if) => vec![
                Continuing(Script(&proof_if.then_tactics)),
                Continuing(Script(&proof_if.else_tactics)),
            ],
            Self::Match(proof_match) => proof_match
                .arms
                .iter()
                .map(|arm| Continuing(Script(&arm.tactics)))
                .collect(),
            Self::Cases(cases) => cases
                .arms
                .iter()
                .map(|arm| Continuing(Script(&arm.tactics)))
                .collect(),
            Self::All(all) => all
                .arms
                .iter()
                .map(|arm| Continuing(Script(&arm.tactics)))
                .collect(),
            Self::Both(both) => vec![
                Continuing(Script(&both.left_tactics)),
                Continuing(Script(&both.right_tactics)),
            ],
            Self::SwitchBranch(branch) => branch
                .arms
                .iter()
                .map(|arm| Continuing(Script(&arm.tactics)))
                .collect(),
            Self::Branch(branch) => vec![
                Continuing(Script(&branch.then_tactics)),
                Continuing(Script(&branch.else_tactics)),
            ],
            Self::CallOutcomes(outcomes) => vec![
                Continuing(Script(&outcomes.returned_tactics)),
                Continuing(Script(&outcomes.threw_tactics)),
            ],
            Self::Loop(clause) => clause
                .initialize_proof()
                .into_iter()
                .chain(clause.preserve_proof())
                .chain(clause.otherwise_proof())
                .map(|proof| Continuing(Source(proof)))
                .collect(),
            _ => Vec::new(),
        }
    }

    /// The proof names this tactic binds for the tactics after it in its
    /// script. A `match` arm's field bindings are scoped to that arm and are
    /// not listed here.
    pub(crate) fn introduced_names(&self) -> Vec<&str> {
        match self {
            Self::StepBind(name) | Self::IntroAs(name) => vec![name],
            Self::IntroBinder(binder) => binder.written().into_iter().collect(),
            Self::StepCall(call) | Self::UserTactic(call) => call
                .result()
                .into_iter()
                .chain(call.produced().iter().map(CallBinderBinding::instance))
                .collect(),
            Self::StepProved { step, .. } => step.introduced_names(),
            Self::UnfoldWitnesses { names, .. } => {
                names.iter().map(|(_, name)| name.as_str()).collect()
            }
            Self::LetSatisfy(binding) => binding
                .bindings
                .iter()
                .map(|(name, _)| name.as_str())
                .collect(),
            Self::Induct {
                parameter,
                hypothesis,
            } => vec![parameter, hypothesis],
            Self::Synthetic(inner) => inner.introduced_names(),
            _ => Vec::new(),
        }
    }
}

impl ProofTactic {
    pub fn class(&self) -> TacticClass {
        match self {
            Self::Synthetic(inner) => inner.class(),
            Self::PointLet { .. } => TacticClass::Simple(SimpleTactic::PointLet),
            Self::Step | Self::StepBind(_) | Self::StepContract(_) | Self::StepCall(_) => {
                TacticClass::Simple(SimpleTactic::StatementTransition)
            }
            Self::UserTactic(_) => TacticClass::Simple(SimpleTactic::UserTactic),
            Self::Reveal(_) => TacticClass::Simple(SimpleTactic::Reveal),
            Self::UnfoldResource(_) | Self::UnfoldWitnesses { .. } => {
                TacticClass::Simple(SimpleTactic::UnfoldResource)
            }
            Self::ObserveResource(_) | Self::ObserveSubject(_) => {
                TacticClass::Simple(SimpleTactic::ObserveResource)
            }
            Self::Iterated(_) => TacticClass::Simple(SimpleTactic::IteratedOwnership),
            Self::Induct { .. } => TacticClass::Simple(SimpleTactic::Induct),
            Self::ApplyInduction { .. } => TacticClass::Simple(SimpleTactic::ApplyInduction),
            Self::ApplyFact(_) | Self::ApplyFactUsing { .. } | Self::ApplyTheorem(_) => {
                TacticClass::Simple(SimpleTactic::ApplyTheorem)
            }
            Self::PlannedStep(step) => proof_certificate::certificate_step_class(step),
            Self::Witness(_) => TacticClass::Simple(SimpleTactic::Witness),
            Self::LetSatisfy(_) => TacticClass::Simple(SimpleTactic::LetSatisfy),
            Self::CheckTerminationLocal(_)
            | Self::CheckTerminationComponent { .. }
            | Self::CheckTerminationCallbacks => TacticClass::Simple(SimpleTactic::Termination),
            Self::CloseByFact | Self::CloseUnreachable => {
                TacticClass::Simple(SimpleTactic::CloseByFact)
            }
            Self::CheckUintn(_) => TacticClass::Simple(SimpleTactic::CheckUintn),
            Self::ArithmeticUsing(_) => TacticClass::smart(SmartTacticKind::Arithmetic),

            Self::Intro | Self::IntroAs(_) | Self::IntroBinder(_) => {
                TacticClass::Simple(SimpleTactic::Intro)
            }
            Self::Enumerate => TacticClass::Simple(SimpleTactic::Enumerate),
            Self::CloseInvariants => TacticClass::Smart(SmartSite::CloseInvariants),
            Self::CloseInvariantsBy(_) => TacticClass::Control(ControlTactic::CloseInvariants),
            Self::StepProved { .. } => TacticClass::Control(ControlTactic::StepProofs),
            Self::Rewrite(_) => TacticClass::Simple(SimpleTactic::Rewrite),
            Self::Instantiate { .. } => TacticClass::Simple(SimpleTactic::Instantiate),
            Self::CreateResource(_) => TacticClass::Simple(SimpleTactic::CreateResource),
            Self::DestroyResource(_) => TacticClass::Simple(SimpleTactic::DestroyResource),
            Self::FoldResource(_) => TacticClass::Simple(SimpleTactic::FoldResource),
            Self::ReleaseView(_) => TacticClass::Simple(SimpleTactic::ReleaseView),
            Self::SmartExecute | Self::ExecuteUntil(_) => {
                TacticClass::smart(SmartTacticKind::Execute)
            }
            Self::Close | Self::Solve | Self::Deduce(_) => {
                TacticClass::smart(SmartTacticKind::Solve)
            }
            Self::ImplicitSolve => TacticClass::Smart(SmartSite::Implicit),
            Self::Have(_) => TacticClass::Control(ControlTactic::Have),
            Self::IntroBlock { .. } => TacticClass::Control(ControlTactic::Intro),
            Self::Open(_) => TacticClass::Control(ControlTactic::Open),
            Self::If(_) => TacticClass::Control(ControlTactic::If),
            Self::Match(_) => TacticClass::Control(ControlTactic::Match),
            Self::Cases(_) => TacticClass::Control(ControlTactic::Cases),
            Self::Both(_) | Self::All(_) => TacticClass::Control(ControlTactic::Both),
            Self::Branch(_) | Self::SwitchBranch(_) => TacticClass::Control(ControlTactic::Branch),
            Self::Finish => TacticClass::Control(ControlTactic::Finish),
            Self::CallOutcomes(_) => TacticClass::Control(ControlTactic::CallOutcomes),
            Self::Loop(_) => TacticClass::Control(ControlTactic::Loop),
            Self::Sorry => TacticClass::Sorry,
        }
    }
}

impl SmartTactic {
    /// Distinguish omitted-proof attribution from a written `close()` site.
    pub fn site(self) -> SmartSite {
        match self {
            Self::ImplicitTail => SmartSite::Implicit,
            Self::Solve => SmartSite::Engine(SmartTacticKind::Solve),
        }
    }
}

/// A step's implicit goal is available only when execution reaches it.
/// The saved expansion environment belongs to the source location, not
/// to the proof syntax compared, printed or recorded in certificates.
#[derive(Clone)]
pub struct StepBody {
    tactics: Vec<ProofTactic>,
    scope: Option<std::sync::Arc<validation::StepScope>>,
}

impl From<Vec<ProofTactic>> for StepBody {
    fn from(tactics: Vec<ProofTactic>) -> Self {
        Self {
            tactics,
            scope: None,
        }
    }
}

impl std::ops::Deref for StepBody {
    type Target = [ProofTactic];

    fn deref(&self) -> &Self::Target {
        &self.tactics
    }
}

impl std::fmt::Debug for StepBody {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.tactics.fmt(f)
    }
}

impl PartialEq for StepBody {
    fn eq(&self, other: &Self) -> bool {
        self.tactics == other.tactics
    }
}

impl Eq for StepBody {}

/// The proofs written on a `step` for the obligations its fast path leaves
/// open (`docs/reference/tactics/index.md`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepProof {
    /// `step() by ...`: the body proves the one remaining obligation.
    By(StepBody),
    /// `step() { requires P by ...; }`: each entry proves the obligation `P`
    /// states.
    Requires(Vec<StepRequirement>),
}

/// One `requires [label:] P by ...` entry of a `step`. Its proposition and
/// proof are checked as a `have` at the step's pre-state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepRequirement {
    pub(crate) label: Option<String>,
    pub(crate) have: ProofHave,
}

/// The checked form of [`StepProof`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepProofCertificate {
    By(Box<ProofCertificate>),
    Requires(Vec<StepRequirementCertificate>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepRequirementCertificate {
    pub(crate) label: Option<String>,
    pub(crate) proposition: SyntaxProposition,
    pub(crate) proof: ProofCertificate,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofHave {
    name: Option<String>,
    proposition: SyntaxProposition,
    proof: SourceProof,
}

impl ProofHave {
    /// Check the short forms as the same single solve step as the block form,
    /// so a failed step retains its diagnostic. Keep the written source proof
    /// unchanged for inventory, capture, and source locations.
    fn checking_proof(&self) -> std::borrow::Cow<'_, SourceProof> {
        match &self.proof {
            SourceProof::Default | SourceProof::Tactic(SmartTactic::Solve) => {
                std::borrow::Cow::Owned(SourceProof::Script(vec![ProofTactic::Solve]))
            }
            _ => std::borrow::Cow::Borrowed(&self.proof),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OpenTarget {
    Composite(ResourceClause),
    Iterated(Box<IteratedTarget>),
}

impl From<ResourceClause> for OpenTarget {
    fn from(resource: ResourceClause) -> Self {
        Self::Composite(resource)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofOpen {
    resource: OpenTarget,
    tactics: Vec<ProofTactic>,
    // The captured tail of a deferred close, merged into the matching scope
    // when the outcome proof is assembled.
    deferred_tail: Option<DeferredOpenTail>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeferredOpenTail {
    Restore,
    AlreadyRestored,
}

impl ProofOpen {
    pub(crate) fn deferred_block_tail(
        resource: OpenTarget,
        tactics: Vec<ProofTactic>,
        tail: DeferredOpenTail,
    ) -> Self {
        Self {
            resource,
            tactics,
            deferred_tail: Some(tail),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofIf {
    condition: SyntaxProposition,
    /// What the rejoined proof keeps when the arms end in different states.
    ensuring: Option<Vec<ProofAssertion>>,
    then_tactics: Vec<ProofTactic>,
    else_tactics: Vec<ProofTactic>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofInductionArm {
    type_name: String,
    variant: String,
    bindings: Vec<String>,
    tactics: Vec<ProofTactic>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateInductionArm {
    leaves_join: bool,
    type_name: String,
    variant: String,
    bindings: Vec<String>,
    proof: Box<ProofCertificate>,
}

/// Prove the exact conjuncts in isolated child scopes of the current goal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofBoth {
    pub left_tactics: Vec<ProofTactic>,
    pub right_tactics: Vec<ProofTactic>,
}

/// Proofs of the conjuncts of the focused goal, in goal order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofAll {
    pub(crate) arms: Vec<ProofAllArm>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ProofAllArm {
    pub(crate) proposition: SyntaxProposition,
    pub(crate) tactics: Vec<ProofTactic>,
}

/// Explicit elimination of a disjunctive fact: proof checking requires the
/// disjunction of the arms' assumptions, grouped left to right as `or`
/// parses, to be an available fact, then checks each arm under exactly its
/// assumption. Every arm is written; nothing is searched.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofCases {
    pub(crate) ensuring: Option<Vec<ProofAssertion>>,
    arms: Vec<ProofCaseArm>,
}

/// One arm of `cases`: the disjunct it assumes and the proof under it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofCaseArm {
    assumption: SyntaxProposition,
    tactics: Vec<ProofTactic>,
}

impl ProofCaseArm {
    pub(crate) fn new(assumption: SyntaxProposition, tactics: Vec<ProofTactic>) -> Self {
        Self {
            assumption,
            tactics,
        }
    }

    pub(crate) fn assumption(&self) -> &SyntaxProposition {
        &self.assumption
    }

    pub(crate) fn tactics(&self) -> &[ProofTactic] {
        &self.tactics
    }
}

impl ProofCases {
    /// At least two arms; a parser or certificate never builds fewer.
    pub(crate) fn new(arms: Vec<ProofCaseArm>) -> Self {
        debug_assert!(arms.len() >= 2, "`cases` has at least two arms");
        Self {
            ensuring: None,
            arms,
        }
    }

    pub(crate) fn with_ensuring(mut self, ensuring: Option<Vec<ProofAssertion>>) -> Self {
        self.ensuring = ensuring;
        self
    }

    pub(crate) fn arms(&self) -> &[ProofCaseArm] {
        &self.arms
    }

    /// The disjunction the arms eliminate.
    pub(crate) fn disjunction(&self) -> SyntaxProposition {
        case_arms_disjunction(&self.arms)
    }

    /// The same arms with each assumption and tactic list rewritten.
    pub(crate) fn try_map<E>(
        &self,
        mut assumption: impl FnMut(&SyntaxProposition) -> Result<SyntaxProposition, E>,
        mut tactics: impl FnMut(&[ProofTactic]) -> Result<Vec<ProofTactic>, E>,
    ) -> Result<Self, E> {
        Ok(Self {
            ensuring: self.ensuring.clone(),
            arms: self
                .arms
                .iter()
                .map(|arm| {
                    Ok(ProofCaseArm {
                        assumption: assumption(&arm.assumption)?,
                        tactics: tactics(&arm.tactics)?,
                    })
                })
                .collect::<Result<_, E>>()?,
        })
    }

    /// The two-armed form the kernel splits on: every arm but the last
    /// against the last, with the leading arms as a nested `cases`.
    pub(crate) fn binary(&self) -> (SyntaxProposition, Vec<ProofTactic>, Vec<ProofTactic>) {
        let (last, leading) = self.arms.split_last().expect("`cases` has arms");
        let left = match leading {
            [only] => only.tactics.clone(),
            _ => vec![ProofTactic::Cases(Self {
                ensuring: self.ensuring.clone(),
                arms: leading.to_vec(),
            })],
        };
        (self.disjunction(), left, last.tactics.clone())
    }

    /// Rebuilds the arms of a two-armed certificate, flattening a left arm
    /// that is itself the `cases` on the left disjunct, as [`Self::binary`]
    /// writes one.
    pub(crate) fn from_binary(
        disjunction: &SyntaxProposition,
        left: Vec<ProofTactic>,
        right: Vec<ProofTactic>,
    ) -> Self {
        Self::from_binary_with_ensuring(disjunction, None, left, right)
    }

    pub(crate) fn from_binary_with_ensuring(
        disjunction: &SyntaxProposition,
        ensuring: Option<Vec<ProofAssertion>>,
        left: Vec<ProofTactic>,
        right: Vec<ProofTactic>,
    ) -> Self {
        let (left_assumption, right_assumption) = split_case_disjunction(disjunction)
            .unwrap_or_else(|| (disjunction.clone(), disjunction.clone()));
        let mut arms = match left.as_slice() {
            [ProofTactic::Cases(inner)]
                if inner.ensuring == ensuring && inner.disjunction() == left_assumption =>
            {
                inner.arms.clone()
            }
            _ => vec![ProofCaseArm {
                assumption: left_assumption,
                tactics: left,
            }],
        };
        arms.push(ProofCaseArm {
            assumption: right_assumption,
            tactics: right,
        });
        Self { ensuring, arms }
    }
}

/// The two disjuncts of a written `cases` disjunction. A disjunction read at
/// a state, `at(s, A or B)`, splits into `at(s, A)` and `at(s, B)`.
fn split_case_disjunction(
    disjunction: &SyntaxProposition,
) -> Option<(SyntaxProposition, SyntaxProposition)> {
    match disjunction {
        SyntaxProposition::Or(left, right) => Some((left.as_ref().clone(), right.as_ref().clone())),
        SyntaxProposition::At {
            selector,
            proposition,
        } => {
            let (left, right) = split_case_disjunction(proposition)?;
            let at = |proposition| SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(proposition),
            };
            Some((at(left), at(right)))
        }
        _ => None,
    }
}

/// The disjunction of the arms' assumptions, grouped left to right.
pub(crate) fn case_arms_disjunction(arms: &[ProofCaseArm]) -> SyntaxProposition {
    let mut arms = arms.iter();
    let first = arms.next().expect("`cases` has arms").assumption.clone();
    arms.fold(first, |disjunction, arm| {
        SyntaxProposition::Or(Box::new(disjunction), Box::new(arm.assumption.clone()))
    })
}

/// Explicit proof-by-constructor-cases, not evaluation of a pure expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofMatch {
    scrutinee: SyntaxTerm,
    /// What the rejoined proof keeps when the arms end in different states.
    ensuring: Option<Vec<ProofAssertion>>,
    arms: Vec<ProofInductionArm>,
}

impl ProofMatch {
    pub(in crate::surface) fn arm_count(&self) -> usize {
        self.arms.len()
    }

    /// The checked `match` step with one proof per written arm, in order.
    pub(in crate::surface) fn certificate_step(
        &self,
        ensuring: Option<Vec<ProofAssertion>>,
        proofs: Vec<ProofCertificate>,
    ) -> ProofStep {
        ProofStep::Match {
            scrutinee: self.scrutinee.clone(),
            ensuring,
            continuation: None,
            arms: self
                .arms
                .iter()
                .zip(proofs)
                .map(|(arm, proof)| CertificateInductionArm {
                    leaves_join: false,
                    type_name: arm.type_name.clone(),
                    variant: arm.variant.clone(),
                    bindings: arm.bindings.clone(),
                    proof: Box::new(proof),
                })
                .collect(),
        }
    }

    /// The C local an execution-generated `match` splits on.
    pub(in crate::surface) fn describe_scrutinee(&self) -> String {
        crate::surface::diagnostics::describe_contract_expression(&self.scrutinee)
    }

    /// The written form with each arm's tactics elided:
    /// `match s { Shape::Circle(s_0) => { ... }, Shape::Empty => { ... } }`.
    pub(in crate::surface) fn outline(&self) -> String {
        let arms = self
            .arms
            .iter()
            .map(|arm| {
                let fields = if arm.bindings.is_empty() {
                    String::new()
                } else {
                    format!("({})", arm.bindings.join(", "))
                };
                format!("{}::{}{fields} => {{ ... }}", arm.type_name, arm.variant)
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!("match {} {{ {arms} }}", self.describe_scrutinee())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofBranch {
    ensuring: Option<Vec<ProofAssertion>>,
    then_tactics: Vec<ProofTactic>,
    else_tactics: Vec<ProofTactic>,
}

/// One proof arm for each integral switch label and the unmatched path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofSwitchBranch {
    ensuring: Option<Vec<ProofAssertion>>,
    arms: Vec<ProofSwitchArm>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofSwitchArm {
    label: Option<i64>,
    tactics: Vec<ProofTactic>,
}

/// Explicit proof arms for the checked edge of one potentially throwing call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofCallOutcomes {
    pub ensuring: Option<Vec<ProofAssertion>>,
    /// Optional proof names for the returned and thrown payloads, in that order.
    pub payload_bindings: [Option<String>; 2],
    pub returned_tactics: Vec<ProofTactic>,
    pub threw_tactics: Vec<ProofTactic>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofDeduce {
    premises: Vec<SyntaxProposition>,
}

/// The checked signed-int32 arithmetic rule family. Surface nodes retain
/// source expressions so explicit certificates round-trip without erasing
/// their source origin before the kernel performs its independent validation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SignedIntervalPlan {
    pub nodes: Vec<SignedArithmeticStep>,
    pub conclusion: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SignedInt32Comparison {
    LessThan,
    LessEqual,
    Equal,
    Disequal,
    /// `ult`: the `uint32` order `<` of the two words.
    UnsignedLessThan,
    /// `ule`: the `uint32` order `<=` of the two words.
    UnsignedLessEqual,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SignedInt32Interval {
    pub lower: i64,
    pub upper: i64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SignedArithmeticStep {
    Premise {
        index: usize,
        proposition: SyntaxProposition,
        result: SyntaxProposition,
    },
    Scale {
        source: usize,
        coefficient: SyntaxTerm,
        result: SyntaxProposition,
    },
    Add {
        left: usize,
        right: usize,
        result: SyntaxProposition,
    },
    EqualityToLessEqual {
        source: usize,
        reverse: bool,
        result: SyntaxProposition,
    },
    EqualityFromBounds {
        lower: usize,
        upper: usize,
        result: SyntaxProposition,
    },
    StrictFromDisequal {
        bound: usize,
        disequal: usize,
        result: SyntaxProposition,
    },
    Trivial {
        result: SyntaxProposition,
    },
    /// One opaque term's int32 range bound, `t <= 2147483647` or
    /// `-2147483648 <= t`.
    Int32Range {
        result: SyntaxProposition,
    },
    IntervalFromAffine {
        source: usize,
        term: SyntaxTerm,
        lower: i64,
        upper: i64,
    },
    IntervalFromAffineDirect {
        source: usize,
        term: SyntaxTerm,
        lower: i64,
        upper: i64,
    },
    IntervalAtom {
        term: SyntaxTerm,
        lower: i64,
        upper: i64,
    },
    IntervalIntersect {
        left: usize,
        right: usize,
        result: SignedInt32Interval,
    },
    DefinedPremise {
        index: usize,
        term: SyntaxTerm,
    },
    IntervalAdd {
        left: usize,
        right: usize,
        defined: usize,
        result: SignedInt32Interval,
    },
    IntervalAddBounded {
        left: usize,
        right: usize,
        result: SignedInt32Interval,
    },
    IntervalSubtract {
        left: usize,
        right: usize,
        defined: usize,
        result: SignedInt32Interval,
    },
    IntervalMultiply {
        left: usize,
        right: usize,
        defined: usize,
        result: SignedInt32Interval,
    },
    /// Remainder after a bounded addition, using a checked interval for the
    /// original remainder. Both the original and resulting dividends are nonnegative.
    IntervalRemainderAdd {
        operand: usize,
        remainder: usize,
        addend: i32,
        divisor: i32,
        result: SignedInt32Interval,
    },
    IntervalRemainder {
        operand: usize,
        divisor: i32,
        defined: usize,
        result: SignedInt32Interval,
    },
    IntervalShiftLeft {
        operand: usize,
        shift: i32,
        defined: usize,
        result: SignedInt32Interval,
    },
    IntervalArithmeticShiftRight {
        operand: usize,
        shift: i32,
        result: SignedInt32Interval,
    },
    IntervalBitwiseAnd {
        operand: usize,
        mask: u32,
        result: SignedInt32Interval,
    },
    /// A C conversion of the operand into a one- or two-byte type, with the
    /// operand's interval inside the destination range.
    IntervalNarrowedCast {
        operand: usize,
        source: crate::kernel::MachineIntegerType,
        destination: crate::kernel::MachineIntegerType,
        result: SignedInt32Interval,
    },
    IntervalCompare {
        left: usize,
        right: usize,
        comparison: SignedInt32Comparison,
        result: SyntaxProposition,
    },
    AffinePremise {
        source: usize,
        left_evidence: usize,
        right_evidence: usize,
        result: SyntaxProposition,
    },
    AffineConclusion {
        source: usize,
        evidence: usize,
        result: SyntaxProposition,
    },
    AffineConclusionWithEvidence {
        source: usize,
        left_evidence: usize,
        right_evidence: usize,
        result: SyntaxProposition,
    },
}

/// Checked pointer and finite-float arithmetic rules. The premise vector is
/// the exact source premise slice consumed by the certificate; node indices
/// refer only to that vector and the flat node list as documented by the
/// parser/printer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SpecializedCompositionPlan {
    pub premises: Vec<SyntaxProposition>,
    pub nodes: Vec<SpecialArithmeticNode>,
    pub conclusion: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SpecialArithmeticNode {
    IntegerPolynomialIdentity {
        bounds: Vec<usize>,
        result: SyntaxProposition,
    },
    IntegerCastIdentity {
        bounds: Vec<usize>,
        result: SyntaxProposition,
    },
    UnsignedSumBound {
        bounds: Vec<usize>,
        result: SyntaxProposition,
    },
    PointerTranslation {
        relation: usize,
        bounds: Vec<usize>,
        result: SyntaxProposition,
    },
    PointerAlignment {
        premise: Option<usize>,
        result: SyntaxProposition,
    },
    PointerWordEquality {
        relation: usize,
        alignments: Vec<usize>,
        result: SyntaxProposition,
    },
    PointerWordFromAlignment {
        alignments: Vec<usize>,
        result: SyntaxProposition,
    },
    FloatBound {
        premise: usize,
        result: SyntaxProposition,
    },
    FloatReflexive {
        finite: usize,
        result: SyntaxProposition,
    },
    /// `defined(left + right)` or `defined(left - right)` over `int32`
    /// (`int32_defined`) or `int64` (`int64_defined`), from the operands'
    /// width ranges and the listed constant bounds.
    SignedDefined {
        width: crate::kernel::SignedDefinedWidth,
        bounds: Vec<usize>,
        result: SyntaxProposition,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProofAssertion {
    Fact(SyntaxProposition),
    Resource(ResourceClause),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TheoremApplication {
    name: String,
    arguments: CallArguments,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClickFunctionApplication {
    name: String,
    arguments: CallArguments,
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum CodeRegionRef {
    Function,
    Loop(usize),
    /// The `N`th region `step()` crosses: one lowered statement, in
    /// executable preorder. Each call a C statement makes is its own region.
    Region(usize),
    Label(String),
    /// A static local assignment occurrence in the executable layout.
    /// Currently accepted by `step_until`, not state expressions.
    Assignment {
        local: String,
        occurrence: usize,
    },
    /// A statement with an explicit scalar memory load, in executable preorder.
    Read(usize),
    /// A region written as a chain of regions, each inside the one before
    /// it, such as `statement(2).statement(0)` or `statement(3).call(f, 1)`;
    /// it names the atomic regions it resolves to through the function's
    /// source layout.
    Path(Vec<SourcePathStep>),
}

/// One link of a chained region. Each counts from zero within the region
/// before it: the function body, a statement, or a loop's statement.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum SourcePathStep {
    /// The `i`th statement: a block item, or a statement an `if` or loop
    /// controls. The arms of an `if` share one count, in source order.
    Statement(usize),
    /// Loop `i` of the function, as `loop(i)` counts it; a chain's start.
    Loop(usize),
    /// The statement's `j`th atomic region of its own, in executable order;
    /// a chain's end.
    Region(usize),
    /// The statement's `j`th call of `f`, in evaluation order; a chain's end.
    Call(String, usize),
    /// The statement's `j`th call of any callee, including one through a
    /// function pointer, in evaluation order: `call(j)`; a chain's end.
    AnyCall(usize),
    /// A callable formed by a written argument or initializer.
    ClosureArgument(usize),
    ClosureInitializer,
    /// The checked transfer at a written call argument or receiver.
    Binding {
        slot: crate::kernel::ReferenceBindingSlot,
        release: bool,
    },
    /// A loop's own test, after the calls its condition makes: `test()`; a
    /// chain's end.
    Test,
    /// The statement's `j`th own region that assigns local `x`, in executable
    /// order; a chain's end.
    Assignment(String, usize),
    /// The statement's `j`th own region with an explicit scalar memory load,
    /// in executable order; a chain's end.
    Read(usize),
    /// One completed volatile read within an atomic region; only `.result`.
    ReadEvent(usize),
    /// The statement's `j`th `&&`, `||` or ternary operator whose operands
    /// run as steps, in executable order: `and(j)`, `or(j)` or `ternary(j)`;
    /// a chain's end. Its `.result` is the operator's value.
    Operator(crate::kernel::OperatorKind, usize),
}

impl CodeRegionRef {
    /// The C code region this written region names, through the one binding
    /// of each loop label: the structural clause that declared it. Assignment and
    /// read selectors are resolved by the execution layout.
    pub(in crate::surface) fn resolve(
        &self,
        structural_clauses: &StructuralClauses,
    ) -> Result<CodeRegion, CodeRegionResolutionError> {
        match self {
            CodeRegionRef::Function => Ok(CodeRegion::Function),
            CodeRegionRef::Loop(index) => Ok(CodeRegion::Loop(*index)),
            CodeRegionRef::Region(index) => Ok(CodeRegion::Statement(*index)),
            CodeRegionRef::Label(label) => structural_clauses
                .labelled_region(label)
                .copied()
                .ok_or_else(|| CodeRegionResolutionError::UnknownLabel(label.clone())),
            CodeRegionRef::Path(_) => Err(CodeRegionResolutionError::StatementRegionTarget),
            CodeRegionRef::Assignment { .. } | CodeRegionRef::Read(_) => Err(
                CodeRegionResolutionError::ExecutionTargetOnly("assignment and read regions are"),
            ),
        }
    }
}

/// Why a written code region names no C code region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) enum CodeRegionResolutionError {
    /// A region only `step_until` accepts; the text names which.
    ExecutionTargetOnly(&'static str),
    /// No loop on this execution path was given this label.
    UnknownLabel(String),
    /// A statement region, which resolves through the function's source
    /// layout rather than the structural clauses.
    StatementRegionTarget,
}

impl std::fmt::Display for CodeRegionResolutionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ExecutionTargetOnly(regions) => {
                write!(formatter, "{regions} supported only by `step_until`")
            }
            Self::UnknownLabel(label) => write!(formatter, "unknown code region label `{label}`"),
            Self::StatementRegionTarget => write!(
                formatter,
                "a `statement(i)` region resolves only through the source layout of a function being executed"
            ),
        }
    }
}

/// The surface program point selected by `at(point, expression)`.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ProgramPointSelector {
    ProgramPoint(ProgramPointRef),
}

#[cfg(test)]
impl ProgramPointSelector {
    pub(crate) fn test_entry(label: String) -> Self {
        Self::ProgramPoint(ProgramPointRef {
            region: CodeRegionRef::Label(label),
            kind: ProgramPointKind::Entry,
        })
    }
}

impl From<ProgramPointRef> for ProgramPointSelector {
    fn from(point: ProgramPointRef) -> Self {
        Self::ProgramPoint(point)
    }
}

/// Whether a state can name the contract `result`. `result` is the return
/// value, which exists only once the function returns, so `old(...)` (`None`)
/// and every program point but `function.exit` precede it.
pub(crate) fn program_point_can_name_result(selector: Option<&ProgramPointSelector>) -> bool {
    match selector {
        None => false,
        Some(ProgramPointSelector::ProgramPoint(point)) => {
            point.region == CodeRegionRef::Function && point.kind == ProgramPointKind::Exit
        }
    }
}

/// The names a proposition reads outside any nested state: not under
/// `old(...)` or `at(...)`.
pub(crate) fn proposition_current_names(proposition: &SyntaxProposition) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    collect_current_proposition_variables(proposition, &mut names);
    names
}

/// Whether `result` occurs in a proposition outside any nested state.
pub(crate) fn proposition_names_result(proposition: &SyntaxProposition) -> bool {
    let mut names = BTreeSet::new();
    collect_current_proposition_variables(proposition, &mut names);
    names.contains("result")
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct ProgramPointRef {
    region: CodeRegionRef,
    kind: ProgramPointKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ProgramPointKind {
    Entry,
    Exit,
    /// A contract call's state after its value effects, before the effects
    /// on initialization, liveness and allocation that reach its exit:
    /// `call(f, j).effect`. A migration measure: reads are named at it until
    /// they are named by the write that made their value.
    Effect,
    /// The head of an arbitrary pass of a loop proved by its rule: the state
    /// its invariants describe, before its test: `loop(i).head`.
    Head,
}

/// A destination for forward execution. A loop back edge selects the
/// boundary of the current iteration, with an optional check of its loop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExecutionPoint {
    ProgramPoint(ProgramPointRef),
    BackEdge(Option<usize>),
}

impl ExecutionPoint {
    pub const FUNCTION_EXIT: Self = Self::ProgramPoint(ProgramPointRef {
        region: CodeRegionRef::Function,
        kind: ProgramPointKind::Exit,
    });
}

/// `witness(value, ...)`: instantiate the outermost existential binders
/// with the supplied values, in order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofWitness {
    values: Vec<SyntaxTerm>,
}

impl ProofWitness {
    pub(crate) fn single(value: SyntaxTerm) -> Self {
        Self {
            values: vec![value],
        }
    }

    pub(crate) fn new(values: Vec<SyntaxTerm>) -> Self {
        Self { values }
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &SyntaxTerm> {
        self.values.iter()
    }

    /// One single-binder witness per value, in order.
    pub(crate) fn singles(&self) -> impl Iterator<Item = Self> + '_ {
        self.values.iter().cloned().map(Self::single)
    }

    pub(crate) fn is_single(&self) -> bool {
        self.values.len() == 1
    }

    pub(crate) fn value(&self) -> &SyntaxTerm {
        debug_assert!(
            self.is_single(),
            "a multi-binder witness is applied value by value"
        );
        &self.values[0]
    }

    pub(crate) fn try_map_values<E>(
        &self,
        map: impl FnMut(&SyntaxTerm) -> Result<SyntaxTerm, E>,
    ) -> Result<Self, E> {
        Ok(Self {
            values: self.values.iter().map(map).collect::<Result<_, E>>()?,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofLetSatisfy {
    // Range existentials infer a machine-integer type during lowering.
    bindings: Vec<(String, Option<ClickType>)>,
    proposition: SyntaxProposition,
}

/// A `.click` tactic that may search for a proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SmartTactic {
    /// Omitted proof: run the remaining C, then solve each outstanding goal.
    ImplicitTail,
    Solve,
}

/// The fixed state a proposition is evaluated in: the entry state, the
/// current state, the function's result if it has returned, and the states
/// recorded at named states.
#[derive(Clone, Copy)]
pub(in crate::surface) struct FixedStateFrame<'a> {
    pub(in crate::surface) pre_state: &'a ExecutionState,
    pub(in crate::surface) state: &'a ExecutionState,
    pub(in crate::surface) result: Option<FixedStateResult<'a>>,
    pub(in crate::surface) at_exceptional_exit: bool,
    pub(in crate::surface) recorded_states: &'a RecordedStates,
}

impl<'a> FixedStateFrame<'a> {
    pub(in crate::surface) fn new(
        pre_state: &'a ExecutionState,
        state: &'a ExecutionState,
        result: Option<&'a ProgramValue>,
        recorded_states: &'a RecordedStates,
    ) -> Self {
        Self::from_result(
            pre_state,
            state,
            result.map(FixedStateResult::Native),
            recorded_states,
        )
    }

    pub(in crate::surface) fn from_result(
        pre_state: &'a ExecutionState,
        state: &'a ExecutionState,
        result: Option<FixedStateResult<'a>>,
        recorded_states: &'a RecordedStates,
    ) -> Self {
        Self {
            pre_state,
            state,
            result,
            at_exceptional_exit: false,
            recorded_states,
        }
    }
    pub(in crate::surface) fn with_retained_result(
        mut self,
        result: &'a crate::kernel::StoredExecutionValue,
    ) -> Self {
        self.result = Some(FixedStateResult::Retained(result));
        self
    }
}

/// Borrow the published carrier; only a selected native consumer materializes it.
#[derive(Clone, Copy)]
pub(in crate::surface) enum FixedStateResult<'a> {
    Native(&'a ProgramValue),
    Retained(&'a crate::kernel::StoredExecutionValue),
}

impl<'a> FixedStateResult<'a> {
    fn pointer(self) -> Option<&'a crate::kernel::Pointer> {
        match self {
            Self::Retained(value) => value.pointer(),
            Self::Native(ProgramValue::Pointer(pointer)) => Some(pointer),
            Self::Native(_) => None,
        }
    }

    fn to_stored(self) -> crate::kernel::StoredExecutionValue {
        match self {
            Self::Native(value) => value.clone().into(),
            Self::Retained(value) => value.clone(),
        }
    }
}

/// A C function's parameters and the argument expressions bound to them,
/// position by position.
#[derive(Clone, Copy, Default)]
pub(crate) struct ParameterBinding<'a> {
    pub(crate) parameters: &'a [crate::languages::interface::ImportedParameter],
    pub(crate) arguments: &'a [ProgramExpression],
    /// Each parameter's position by name, when the caller built one: a
    /// lowering that reads a few parameters then looks up only those
    /// instead of building a map over every parameter.
    pub(crate) index: Option<&'a ParameterIndex>,
    /// Shared copies of these parameters and arguments, when the caller
    /// built them: a diagnostic captured on every refused attempt keeps a
    /// handle to them instead of copying both lists.
    pub(crate) naming: Option<&'a std::sync::Arc<ParameterNaming>>,
    /// The global and static objects the function declares, when the
    /// binding is the function's own: its requirements are elaborated from
    /// its declarations, as its contract is.
    pub(crate) globals: Option<&'a crate::languages::interface::GlobalDeclarations>,
    /// The mints of the path whose terms a diagnostic describes, when the
    /// caller holds its state: a model-field variable that path minted is
    /// spelled by its origin there (`c.rank`).
    pub(crate) mints: Option<&'a crate::kernel::MintLog>,
}

impl<'a> ParameterBinding<'a> {
    pub(crate) fn new(
        parameters: &'a [crate::languages::interface::ImportedParameter],
        arguments: &'a [ProgramExpression],
    ) -> Self {
        Self {
            parameters,
            arguments,
            index: None,
            naming: None,
            globals: None,
            mints: None,
        }
    }

    /// This binding describing the terms of `state`'s path.
    #[cfg(test)]
    pub(crate) fn with_mints_of(self, state: &'a ExecutionState) -> Self {
        Self {
            mints: Some(state.mint_log()),
            ..self
        }
    }

    /// This binding with the function's global declarations.
    pub(crate) fn with_globals(
        self,
        globals: &'a crate::languages::interface::GlobalDeclarations,
    ) -> Self {
        Self {
            globals: Some(globals),
            ..self
        }
    }

    /// This binding with `index`, which must index its parameters.
    pub(crate) fn with_index(self, index: &'a ParameterIndex) -> Self {
        debug_assert_eq!(index.len(), self.parameters.len());
        Self {
            index: Some(index),
            ..self
        }
    }

    /// This binding with `naming`, which must copy its parameters and
    /// arguments.
    pub(crate) fn with_naming(self, naming: &'a std::sync::Arc<ParameterNaming>) -> Self {
        debug_assert_eq!(naming.parameters.len(), self.parameters.len());
        debug_assert_eq!(naming.arguments.len(), self.arguments.len());
        Self {
            naming: Some(naming),
            ..self
        }
    }
}

fn first_recorded_call<K: Ord + Clone>(
    calls: &crate::persistent::PersistentMap<(K, usize), ()>,
    key: K,
    matches: impl Fn(usize) -> bool,
) -> Option<CodeRegionRef> {
    let first = (key, 0);
    let mut entry = calls
        .get_key_value(&first)
        .or_else(|| calls.get_greater_than(&first));
    while let Some((candidate @ (held, index), _)) = entry {
        if held != &first.0 {
            break;
        }
        if matches(*index) {
            return Some(CodeRegionRef::Region(*index));
        }
        entry = calls.get_greater_than(candidate);
    }
    None
}

fn recorded_scalar_names(
    held: &RetainedProgramValue,
    word: crate::kernel::MachineOperandView<'_>,
) -> bool {
    let word = word.written_input_view();
    if word.written_read_parts().is_none() && word.integer_address_parts().is_none() {
        return true;
    }
    if let Some(root) = held.producer_root() {
        return word.same_written_cell(
            crate::kernel::MachineOperandView::Shared(&root).written_input_view(),
        );
    }
    held.value()
        .written_machine()
        .is_some_and(|(_, input)| word.same_written_cell(input.written_input_view()))
}

/// Recorded expressions that already carry a producer must recover that producer.
fn same_recorded_machine_value(
    left: &RetainedProgramValue,
    right: &RetainedProgramValue,
) -> Option<bool> {
    if let (Some(left), Some(right)) = (left.value().float(), right.value().float()) {
        let left = recorded_float_read(left);
        let right = recorded_float_read(right);
        if left.is_some() || right.is_some() {
            return Some(left == right);
        }
        return None;
    }
    crate::kernel::MachineIntegerType::from_program_type(left.program_type())?;
    if left.program_type() != right.program_type() {
        return Some(false);
    }
    let roots = (left.producer_root(), right.producer_root());
    if let (Some(a), Some(b)) = &roots {
        return Some(a == b);
    }
    let left = match &roots.0 {
        Some(root) => crate::kernel::MachineOperandView::Shared(root),
        None => left.value().written_machine()?.1,
    };
    let right = match &roots.1 {
        Some(root) => crate::kernel::MachineOperandView::Shared(root),
        None => right.value().written_machine()?.1,
    };
    Some(same_named_machine_operand(
        left.written_input_view(),
        right.written_input_view(),
    ))
}

fn recorded_float_read(
    operand: crate::kernel::FloatOperandView<'_>,
) -> Option<(
    crate::kernel::KernelFloatType,
    crate::kernel::KernelMemoryRead,
)> {
    let format = operand.format();
    let (read, kind) = operand.written_cell()?;
    (kind == format.load_kind()).then_some((format, read))
}

fn same_named_machine_operand(
    written: crate::kernel::MachineOperandView<'_>,
    candidate: crate::kernel::MachineOperandView<'_>,
) -> bool {
    if written.written_read_parts().is_some() || written.integer_address_parts().is_some() {
        written.same_written_cell(candidate)
    } else {
        written.same_predicate_operand(candidate)
    }
}

/// One copy of a proof's parameter declarations and argument expressions,
/// shared by every diagnostic the proof captures.
pub(crate) struct ParameterNaming {
    pub(crate) parameters: std::sync::Arc<[crate::languages::interface::ImportedParameter]>,
    pub(crate) arguments: std::sync::Arc<[ProgramExpression]>,
    pointer_sources: BTreeMap<Address, usize>,
    /// Pointer arguments at an external-argument base by the variable of
    /// their `int32` element coordinate: the term a C pointer difference
    /// subtracts.
    pointer_coordinates: BTreeMap<Variable, usize>,
    /// Pointer arguments by block and sorted symbolic offset summands, in
    /// parameter order: the arguments a pointer can be a constant distance
    /// from.
    pointer_roots: BTreeMap<(AddressBase, Vec<AddressOffset>), Vec<usize>>,
    slice_data_sources: BTreeMap<AddressBase, Vec<usize>>,
    machine_sources: BTreeMap<(ProgramType, ScalarStorageKey), Vec<usize>>,
    machine_producers: BTreeMap<(ProgramType, u64), usize>,
    /// Machine-word arguments by their written operand's scalar key, in
    /// parameter order, admitted by the guard the parameter naming of a
    /// word applies.
    predicate_sources: BTreeMap<ScalarStorageKey, Vec<usize>>,
    float_sources: BTreeMap<(ProgramType, Variable), usize>,
}

impl ParameterNaming {
    pub(crate) fn new(
        parameters: &[crate::languages::interface::ImportedParameter],
        arguments: &[ProgramExpression],
    ) -> Self {
        crate::instrumentation::record_deterministic_work(parameters.len() + arguments.len());
        let mut pointer_sources = BTreeMap::new();
        let mut pointer_coordinates = BTreeMap::new();
        let mut pointer_roots = BTreeMap::<_, Vec<_>>::new();
        let mut predicate_sources = BTreeMap::<_, Vec<_>>::new();
        for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
            if let ProgramExpression::Value(value) = argument
                && value.program_type() == parameter.interface_type().to_kernel_type()
                && let Some(format) =
                    crate::kernel::MachineIntegerType::from_program_type(value.program_type())
                && format.bits() <= 64
                && let Some((_, word)) = value.retained().numeric_value().value().written_machine()
            {
                predicate_sources
                    .entry(word.written_input_view().written_scalar_key())
                    .or_default()
                    .push(index);
            }
        }
        let mut slice_data_sources = BTreeMap::<_, Vec<_>>::new();
        let mut machine_sources = BTreeMap::<_, Vec<_>>::new();
        let mut machine_producers = BTreeMap::new();
        let mut float_sources = BTreeMap::new();
        for (index, argument) in arguments.iter().enumerate() {
            match argument {
                ProgramExpression::Value(value)
                    if let Some((format, word)) = value.value().written_machine()
                        && format.bits() <= 64
                        && parameters.get(index).is_some_and(|parameter| {
                            parameter.interface_type().to_kernel_type() == format.program_type()
                        }) =>
                {
                    let ty = format.program_type();
                    machine_sources
                        .entry((ty, word.written_input_view().written_scalar_key()))
                        .or_default()
                        .push(index);
                    if let Some(root) = value.root() {
                        machine_producers.entry((ty, root.id())).or_insert(index);
                    }
                }
                ProgramExpression::Value(literal_value)
                    if let Some(pointer) = literal_value.value().pointer() =>
                {
                    pointer_sources
                        .entry(pointer.address().clone())
                        .or_insert(index);
                    if pointer.address().base == AddressBase::ExternalArgument
                        && let crate::kernel::OffsetView::Int32Scaled {
                            index: coordinate, ..
                        } = crate::kernel::OffsetTree::view(&pointer.address().offset)
                        && let Some(variable) = coordinate.operand_view().variable()
                    {
                        pointer_coordinates.entry(*variable).or_insert(index);
                    }
                    if let Some(summands) = pointer.address().symbolic_offset_summands() {
                        pointer_roots
                            .entry((pointer.address().base.clone(), summands))
                            .or_default()
                            .push(index);
                    }
                    if pointer.is_wide()
                        && parameters.get(index).is_some_and(|parameter| {
                            matches!(
                                parameter.interface_type(),
                                InterfaceType::Pointer(interned!(
                                    InterfaceType::Slice(_) | InterfaceType::Str
                                ))
                            )
                        })
                    {
                        slice_data_sources
                            .entry(pointer.address().base.clone())
                            .or_default()
                            .push(index);
                    }
                }
                ProgramExpression::Value(value)
                    if let Some(variable) =
                        value.value().float().and_then(|word| word.variable()) =>
                {
                    float_sources
                        .entry((value.program_type(), variable))
                        .or_insert(index);
                }
                _ => {}
            }
        }
        Self {
            parameters: parameters.into(),
            arguments: arguments.into(),
            pointer_sources,
            pointer_coordinates,
            pointer_roots,
            slice_data_sources,
            machine_sources,
            machine_producers,
            predicate_sources,
            float_sources,
        }
    }

    fn machine_source(
        &self,
        format: crate::kernel::MachineIntegerType,
        word: crate::kernel::MachineOperandView<'_>,
    ) -> Option<&str> {
        let ty = format.program_type();
        let producer = match word {
            crate::kernel::MachineOperandView::Shared(root) => {
                self.machine_producers.get(&(ty, root.id()))
            }
        };
        let written = word.written_input_view();
        let index = producer.or_else(|| {
            let candidates = self
                .machine_sources
                .get(&(ty, written.written_scalar_key()))?;
            if written.written_read_parts().is_none() && written.integer_address_parts().is_none() {
                return candidates.first();
            }
            candidates.iter().find(|&&index| {
                let ProgramExpression::Value(value) = &self.arguments[index] else {
                    return false;
                };
                value
                    .machine_word(format)
                    .is_some_and(|candidate| written.same_written_cell(candidate))
            })
        })?;
        Some(self.parameters[*index].name())
    }

    /// Machine-word arguments whose written operand has `word`'s scalar key,
    /// in parameter order. Equal operands have equal keys, so these are the
    /// only arguments a same-operand test can accept.
    pub(crate) fn predicate_sources(
        &self,
        word: crate::kernel::MachineOperandView<'_>,
    ) -> impl Iterator<
        Item = (
            &crate::languages::interface::ImportedParameter,
            &ProgramExpression,
        ),
    > {
        crate::instrumentation::record_deterministic_work(1);
        self.predicate_sources
            .get(&word.written_scalar_key())
            .into_iter()
            .flatten()
            .map(|&index| (&self.parameters[index], &self.arguments[index]))
    }

    pub(crate) fn float_source(
        &self,
        ty: ProgramType,
        variable: Variable,
    ) -> Option<(
        &crate::languages::interface::ImportedParameter,
        &ProgramExpression,
    )> {
        crate::instrumentation::record_deterministic_work(1);
        let index = *self.float_sources.get(&(ty, variable))?;
        Some((self.parameters.get(index)?, self.arguments.get(index)?))
    }

    /// Wide slice arguments at this exact base, in parameter order.
    pub(crate) fn slice_data_sources(
        &self,
        base: &AddressBase,
    ) -> impl Iterator<
        Item = (
            &crate::languages::interface::ImportedParameter,
            &ProgramExpression,
        ),
    > {
        crate::instrumentation::record_deterministic_work(1);
        self.slice_data_sources
            .get(base)
            .into_iter()
            .flatten()
            .map(|&index| (&self.parameters[index], &self.arguments[index]))
    }

    /// Pointer arguments in `pointer`'s block with its symbolic offset
    /// summands, in parameter order: the only arguments `pointer` can be a
    /// constant number of elements from.
    pub(crate) fn pointer_roots(
        &self,
        pointer: &Address,
    ) -> impl Iterator<
        Item = (
            &crate::languages::interface::ImportedParameter,
            &ProgramExpression,
        ),
    > {
        crate::instrumentation::record_deterministic_work(1);
        pointer
            .symbolic_offset_summands()
            .and_then(|summands| self.pointer_roots.get(&(pointer.base.clone(), summands)))
            .into_iter()
            .flatten()
            .map(|&index| (&self.parameters[index], &self.arguments[index]))
    }

    pub(crate) fn pointer_source(
        &self,
        pointer: &Address,
    ) -> Option<(
        &crate::languages::interface::ImportedParameter,
        &ProgramExpression,
    )> {
        crate::instrumentation::record_deterministic_work(1);
        let index = *self.pointer_sources.get(pointer)?;
        Some((self.parameters.get(index)?, self.arguments.get(index)?))
    }

    /// The pointer argument whose `int32` element coordinate is `variable`.
    pub(crate) fn pointer_with_coordinate(&self, variable: Variable) -> Option<&Address> {
        crate::instrumentation::record_deterministic_work(1);
        let index = *self.pointer_coordinates.get(&variable)?;
        Some(self.arguments.get(index)?.pointer_literal()?.address())
    }
}

/// A function's parameter positions, built once for its entry.
pub(crate) struct ParameterIndex {
    positions: BTreeMap<String, usize>,
    len: usize,
}

impl ParameterIndex {
    pub(crate) fn new(parameters: &[crate::languages::interface::ImportedParameter]) -> Self {
        crate::instrumentation::record_deterministic_work(parameters.len());
        let positions = parameters
            .iter()
            .enumerate()
            .map(|(position, parameter)| (parameter.name().to_owned(), position))
            .collect();
        Self {
            positions,
            len: parameters.len(),
        }
    }

    pub(crate) fn position(&self, name: &str) -> Option<usize> {
        crate::instrumentation::record_deterministic_work(1);
        self.positions.get(name).copied()
    }

    fn len(&self) -> usize {
        self.len
    }
}

/// A C local, parameter or static steps by its declared pointee, even
/// when its current value came from an integer cast. A Click binder or
/// instantiated value instead carries its own type. Keep the whole pointer
/// here so a bound `void *` remains distinct from an unbound name.
fn binding_pointer_type(
    name: &crate::kernel::BindingName,
    declared_type: impl FnOnce() -> Option<ProgramType>,
    value_type: impl FnOnce() -> Option<ProgramType>,
) -> Option<ProgramType> {
    if name.local_id().is_none() && name.static_id().is_none() {
        return value_type();
    }
    name.program_type()
        .or_else(declared_type)
        .filter(|ty| ty.is_thin_pointer())
}

/// The pure definitions a specification is lowered against: its predicates,
/// its Click functions, and the sizes of the C structs its pointers step over.
#[derive(Clone, Copy)]
struct SpecDefinitions<'a> {
    /// Proof being checked, including for selected verification.
    proving: Option<&'a str>,
    /// Lexical type parameters in the proof currently checked at rigid types.
    /// These bounds do not participate in type identity.
    type_bounds: &'a TypeBounds,
    /// The type parameters whose pointers step by the stand-in width: those a
    /// generic theorem being checked has a `T*` parameter for. The theorem's
    /// uses at another width of these are restricted
    /// ([`proof::element_size_use`]), so a pointer to any other type
    /// parameter, such as one a datatype holds, has no stride.
    stand_in_elements: &'a BTreeSet<String>,
    resources: Option<&'a ResourceEnvironment>,
    record_sizes: &'a BTreeMap<ProgramType, u32>,
    termination_scope: Option<&'a std::sync::Arc<crate::kernel::OrdinaryTerminationScope>>,
    termination_tactics: Option<&'a BTreeSet<String>>,
    termination_source_names: Option<&'a proof::program_termination::TerminationSourceNames>,
    predicates: &'a PredicateEnvironment,
    functions: &'a ClickFunctionEnvironment,
}

/// The struct sizes of a context that declares no C structs.
static NO_RECORD_SIZES: BTreeMap<ProgramType, u32> = BTreeMap::new();
static NO_TYPE_BOUNDS: TypeBounds = TypeBounds::new();
static NO_STAND_IN_ELEMENTS: BTreeSet<String> = BTreeSet::new();

impl<'a> SpecDefinitions<'a> {
    /// See [`validation::predicates_reading_whole_state`].
    fn predicates_reading_whole_state(self) -> &'a BTreeSet<String> {
        self.predicates.whole_state.get_or_init(|| {
            validation::predicates_reading_whole_state(&self.predicates.definitions, self.functions)
        })
    }

    /// Whether the body of this predicate reads memory that no parameter
    /// carries, so that its application stands at the whole state.
    fn predicate_reads_whole_state(self, name: &str) -> bool {
        self.predicates_reading_whole_state()
            .contains(generic_instance_source_name(name))
    }

    /// Whether this predicate reads memory while no parameter of it can
    /// carry a state. Its applications before and after a store would be
    /// one fact, so each is inlined and reads where it is written.
    fn predicate_reads_no_carried_state(self, definition: &PredicateDefinition) -> bool {
        !definition
            .parameters()
            .iter()
            .any(parameter_carries_click_memory_state)
            && self.predicate_reads_whole_state(definition.name())
    }

    /// Check the domain before instantiating an explicit or inferred call.
    fn check_type_arguments(
        self,
        bounds: &TypeBounds,
        substitution: &generics::TypeSubstitution,
    ) -> Result<(), String> {
        if bounds.is_empty() {
            return Ok(());
        }
        generics::check_bounds(
            bounds,
            substitution,
            self.functions.datatypes()?,
            &self.functions.bounds,
            self.type_bounds,
        )
    }

    /// Definitions for a file whose C structs have `record_sizes`. Every
    /// construction names its layouts, so a pointer to a struct always steps
    /// by its struct's size; derive narrower definitions from these ones
    /// ([`Self::without_termination`]) rather than rebuilding them.
    fn of_file(
        predicates: &'a PredicateEnvironment,
        functions: &'a ClickFunctionEnvironment,
        record_sizes: &'a BTreeMap<ProgramType, u32>,
    ) -> Self {
        Self {
            proving: None,
            type_bounds: &NO_TYPE_BOUNDS,
            stand_in_elements: &NO_STAND_IN_ELEMENTS,
            predicates,
            functions,
            record_sizes,
            resources: None,
            termination_scope: None,
            termination_tactics: None,
            termination_source_names: None,
        }
    }

    /// Definitions for a context with no C structs: the standard library
    /// and pure Click checks.
    fn without_structs(
        predicates: &'a PredicateEnvironment,
        functions: &'a ClickFunctionEnvironment,
    ) -> Self {
        Self::of_file(predicates, functions, &NO_RECORD_SIZES)
    }

    #[cfg(test)]
    fn new(predicates: &'a PredicateEnvironment, functions: &'a ClickFunctionEnvironment) -> Self {
        Self {
            proving: None,
            type_bounds: &NO_TYPE_BOUNDS,
            stand_in_elements: &NO_STAND_IN_ELEMENTS,
            predicates,
            functions,
            record_sizes: &NO_RECORD_SIZES,
            resources: None,
            termination_scope: None,
            termination_tactics: None,
            termination_source_names: None,
        }
    }

    fn with_resources(mut self, resources: &'a ResourceEnvironment) -> Self {
        self.resources = Some(resources);
        self
    }

    fn with_termination_scope(
        mut self,
        scope: &'a std::sync::Arc<crate::kernel::OrdinaryTerminationScope>,
        tactics: &'a BTreeSet<String>,
        source_names: &'a proof::program_termination::TerminationSourceNames,
    ) -> Self {
        self.termination_scope = Some(scope);
        self.termination_tactics = Some(tactics);
        self.termination_source_names = Some(source_names);
        self
    }

    fn termination_function_key<'s>(&'s self, written: &'s str) -> Result<&'s str, String> {
        self.termination_source_names
            .map_or(Ok(written), |names| names.resolve(written))
    }

    /// These definitions without the termination scope, for lowering that
    /// checks no calls. Struct layouts stay: C pointer arithmetic steps a
    /// struct pointer by its struct's size wherever it lowers.
    fn without_termination(self) -> Self {
        Self {
            termination_scope: None,
            termination_tactics: None,
            termination_source_names: None,
            ..self
        }
    }

    fn pointer_element_width(&self, pointer: &crate::kernel::Pointer) -> Result<u32, String> {
        let ty = pointer
            .program_type()
            .pointee_type()
            .ok_or("expected a sized pointer element")?;
        self.element_width(ty)
    }

    /// The width of the element a pointer steps by.
    fn element_width(&self, mut ty: ProgramType) -> Result<u32, String> {
        let mut count = 1u32;
        while let ProgramType::Array(inner, n) = ty {
            count = count.checked_mul(n).ok_or("array size overflows")?;
            ty = inner.get();
        }
        let width = match ty {
            ProgramType::Struct(tag) | ProgramType::Union(tag) => {
                self.record_sizes.get(&ty).copied().ok_or_else(|| {
                    format!(
                        "{} `{}` has no known layout",
                        if ty.struct_name().is_some() {
                            "struct"
                        } else {
                            "union"
                        },
                        tag.name()
                    )
                })?
            }
            ProgramType::Parameter(parameter)
                if !(parameter.has_abstract_size()
                    && self.stand_in_elements.contains(parameter.name())) =>
            {
                let name = parameter.name();
                return Err(if parameter.is_type_parameter() {
                    format!(
                        "a pointer to the type parameter `{name}` has no known step: the size of `{name}` differs between its instances"
                    )
                } else {
                    format!(
                        "a pointer to `{name}` has no known step: Click does not know the size of `{name}`"
                    )
                });
            }
            _ => ty.byte_width(),
        };
        width
            .checked_mul(count)
            .filter(|width| *width != 0)
            .ok_or_else(|| "expected a sized pointer element".to_string())
    }

    fn element_width_if_pointer(
        &self,
        element: Option<ProgramType>,
    ) -> Result<Option<u32>, String> {
        element.map(|ty| self.element_width(ty)).transpose()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PredicateEnvironment {
    program_function_names: std::sync::Arc<BTreeMap<String, String>>,
    definitions: BTreeMap<String, PredicateDefinition>,
    contract_signatures: BTreeMap<String, InterfaceType>,
    contract_definitions: BTreeMap<String, ContractDefinition>,
    contract_value_parameters: Option<std::sync::Arc<ContractValueParameters>>,
    /// See [`validation::predicates_reading_whole_state`]. Computed once,
    /// from the definitions alone.
    whole_state: std::sync::OnceLock<BTreeSet<String>>,
}

// Named argument maps print in the same declaration order used by lowering.
type ContractValueParameters = BTreeMap<String, Vec<String>>;

fn contract_value_parameter_names(
    definitions: &[ContractDefinition],
) -> Option<std::sync::Arc<ContractValueParameters>> {
    let names = definitions
        .iter()
        .filter(|definition| !definition.value_parameters().is_empty())
        .map(|definition| {
            (
                definition.name().to_string(),
                definition.value_parameters().to_vec(),
            )
        })
        .collect::<ContractValueParameters>();
    (!names.is_empty()).then(|| std::sync::Arc::new(names))
}

impl PredicateEnvironment {
    fn new(definitions: &[PredicateDefinition]) -> Self {
        Self {
            definitions: definitions
                .iter()
                .map(|definition| (definition.name().to_string(), definition.clone()))
                .collect(),
            program_function_names: Default::default(),
            contract_signatures: BTreeMap::new(),
            contract_definitions: BTreeMap::new(),
            contract_value_parameters: None,
            whole_state: std::sync::OnceLock::new(),
        }
    }

    fn with_contracts(
        mut self,
        definitions: &[ContractDefinition],
        names: &std::sync::Arc<BTreeMap<String, String>>,
    ) -> Self {
        self.program_function_names = names.clone();
        self.contract_signatures = definitions
            .iter()
            .map(|definition| {
                (
                    definition.name().to_string(),
                    definition.function_pointer_type(),
                )
            })
            .collect();
        self.contract_definitions = definitions
            .iter()
            .map(|definition| (definition.name().to_string(), definition.clone()))
            .collect();
        self.contract_value_parameters = contract_value_parameter_names(definitions);
        self
    }

    fn get(&self, name: &str) -> Option<&PredicateDefinition> {
        self.definitions.get(name)
    }

    fn function_execution_name<'a>(&'a self, source: &'a str) -> &'a str {
        self.program_function_names
            .get(source)
            .map_or(source, String::as_str)
    }

    fn contract_signature(&self, name: &str) -> Option<InterfaceType> {
        self.contract_signatures.get(name).copied()
    }

    fn contract_definition(&self, name: &str) -> Option<&ContractDefinition> {
        self.contract_definitions.get(name)
    }
}

/// Only a value call has a kernel signature. A generic definition must
/// first acquire its type arguments. A higher-order or proposition-valued
/// call specializes its body instead.
#[derive(Clone, Debug, Eq, PartialEq)]
enum FunctionEntry {
    Template(Box<ClickFunctionDefinition>),
    Value(std::sync::Arc<SurfaceFunction>),
}

/// The selected source carries pointer classes and written parameter
/// information. Keep a formation error until the call is lowered so that
/// the caller supplies its source location.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct SurfaceFunction {
    source: ClickFunctionDefinition,
    signature: Result<crate::kernel::PureFunctionSignature, String>,
}

impl FunctionEntry {
    fn new(
        source: ClickFunctionDefinition,
        datatypes: &Result<crate::kernel::DatatypeDeclarations, String>,
    ) -> Self {
        if !source.type_parameters().is_empty() || lambdas::requires_specialization(&source) {
            return Self::Template(Box::new(source));
        }
        let signature = lowering::click_function_signature(&source, datatypes);
        Self::Value(std::sync::Arc::new(SurfaceFunction { source, signature }))
    }

    fn source(&self) -> &ClickFunctionDefinition {
        match self {
            Self::Template(source) => source,
            Self::Value(function) => &function.source,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ClickFunctionEnvironment {
    bounds: std::sync::Arc<bounds::Catalog>,
    datatypes: std::sync::Arc<Result<crate::kernel::DatatypeDeclarations, String>>,
    definitions: std::sync::Arc<BTreeMap<String, FunctionEntry>>,
    algebraic_type_definitions: std::sync::Arc<BTreeMap<String, AlgebraicTypeDefinition>>,
    /// Functions whose value provably cannot depend on C memory contents.
    /// See [`memory_independent_click_functions`].
    memory_independent: std::sync::Arc<BTreeSet<String>>,
    pointer_results:
        std::sync::Arc<BTreeMap<String, Option<std::sync::Arc<crate::kernel::PurePointerResult>>>>,
    theorem_callbacks: BTreeMap<String, FunctionEntry>,
}

impl ClickFunctionEnvironment {
    fn with_bounds(mut self, file: &ClickFile) -> Self {
        self.bounds = file.bounds.clone();
        self
    }

    fn datatypes(&self) -> Result<&crate::kernel::DatatypeDeclarations, String> {
        self.datatypes.as_ref().as_ref().map_err(Clone::clone)
    }

    fn new(definitions: &[ClickFunctionDefinition]) -> Self {
        Self::with_algebraic_types(definitions, &[])
    }

    fn with_algebraic_types(
        definitions: &[ClickFunctionDefinition],
        algebraic_type_definitions: &[AlgebraicTypeDefinition],
    ) -> Self {
        // Reconstructing an environment for use needs the results alone.
        // The defining module checked the bodies before publishing them.
        Self::from_declarations(definitions, algebraic_type_definitions, std::iter::empty()).0
    }

    fn from_declarations<'a>(
        definitions: &[ClickFunctionDefinition],
        algebraic_type_definitions: &[AlgebraicTypeDefinition],
        check_bodies: impl Iterator<Item = &'a ClickFunctionDefinition>,
    ) -> (Self, Option<(String, String)>) {
        let (pointer_results, pointer_type_error) = pointer_result_types::analyze_pointer_results(
            definitions,
            algebraic_type_definitions,
            check_bodies,
        );
        let datatypes =
            std::sync::Arc::new(datatype_declarations::compile(algebraic_type_definitions));
        let environment = Self {
            definitions: definitions
                .iter()
                .map(|definition| {
                    (
                        definition.name().to_string(),
                        FunctionEntry::new(definition.clone(), &datatypes),
                    )
                })
                .collect::<BTreeMap<_, _>>()
                .into(),
            datatypes,
            algebraic_type_definitions: algebraic_type_definitions
                .iter()
                .map(|definition| (definition.name().to_string(), definition.clone()))
                .collect::<BTreeMap<_, _>>()
                .into(),
            memory_independent: memory_independent_click_functions(
                definitions,
                MemoryScan::Conservative,
            )
            .into(),
            bounds: Default::default(),
            theorem_callbacks: BTreeMap::new(),
            pointer_results: pointer_results.into(),
        };
        (environment, pointer_type_error)
    }

    fn get(&self, name: &str) -> Option<&ClickFunctionDefinition> {
        self.entry(name).map(FunctionEntry::source)
    }

    fn global_definitions(&self) -> impl Iterator<Item = &ClickFunctionDefinition> {
        self.definitions.values().map(FunctionEntry::source)
    }

    fn entry(&self, name: &str) -> Option<&FunctionEntry> {
        self.theorem_callbacks
            .get(name)
            .or_else(|| self.definitions.get(name))
    }

    /// Whether this function's result is a function of its argument *values*
    /// alone. A pointer argument of such a function carries a memory state
    /// only as dead weight, and that state would otherwise make the same
    /// proposition a different term before and after any C write — which is
    /// what stops a body fact such as `rb_parent_is(left_model, p) == 1` from
    /// being discharged at a `fold` that follows one (gap 42).
    fn is_memory_independent(&self, name: &str) -> bool {
        self.theorem_callbacks.contains_key(name)
            || self
                .memory_independent
                .contains(generic_instance_source_name(name))
    }
}

/// The declared name a possibly generic instance name came from. Generic
/// instantiation mangles `f` into `f::<T>` without changing the body, so the
/// body-derived classifications are looked up under the source name.
fn generic_instance_source_name(name: &str) -> &str {
    match name.find("::<") {
        Some(index) => &name[..index],
        None => name,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemoryScan {
    /// Preserve state arguments unless independence is established.
    Conservative,
    /// Check for actual reads before admitting a function with no state argument.
    Reads,
}

struct MemoryCalls {
    mode: MemoryScan,
    names: Vec<String>,
}

/// Click functions whose bodies, transitively, read no C memory.
///
/// The classification is deliberately conservative and syntactic: any field
/// place, index, qualified global, program point selector, resource field or count,
/// predicate call, or C fragment beyond a bare name or literal makes a
/// function memory-dependent, and so does calling a memory-dependent or
/// undeclared function. It is computed once per environment from the declared
/// bodies, never on a verifier hot path.
fn memory_independent_click_functions(
    definitions: &[ClickFunctionDefinition],
    mode: MemoryScan,
) -> BTreeSet<String> {
    let mut callers: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut dependent: Vec<&str> = Vec::new();
    let mut candidates: BTreeSet<String> = BTreeSet::new();
    let declared = definitions
        .iter()
        .map(|definition| definition.name())
        .collect::<BTreeSet<_>>();
    for definition in definitions {
        // An opaque operation may observe any array passed to it.
        // With no body, there is no way to prove those inputs unused,
        // unless lowering reads the call as the kernel's slice operation,
        // which computes with the slice's data pointer and length alone.
        let Some(body) = definition.body() else {
            if !lowering::AnnotationLowerer::is_slice_operation(definition.name())
                && definition
                    .parameters()
                    .iter()
                    .any(parameter_carries_click_memory_state)
            {
                dependent.push(definition.name());
            } else if mode == MemoryScan::Reads {
                candidates.insert(definition.name().to_string());
            }
            continue;
        };
        if mode == MemoryScan::Conservative && lambdas::has_function_parameters(definition) {
            dependent.push(definition.name());
            continue;
        }
        let mut callees = MemoryCalls {
            mode,
            names: Vec::new(),
        };
        let reads = contract_expression_reads_memory(body, &mut callees);
        let unknown_callee = mode == MemoryScan::Conservative
            && callees
                .names
                .iter()
                .any(|callee| !declared.contains(generic_instance_source_name(callee)));
        if reads || unknown_callee {
            dependent.push(definition.name());
            continue;
        }
        candidates.insert(definition.name().to_string());
        for callee in &callees.names {
            let callee = generic_instance_source_name(callee);
            let Some(declared_callee) = declared.get(callee) else {
                continue;
            };
            callers
                .entry(*declared_callee)
                .or_default()
                .push(definition.name());
        }
    }
    // Propagate memory dependence backwards along the call graph, visiting
    // each edge at most once.
    while let Some(name) = dependent.pop() {
        for caller in callers.get(name).map(Vec::as_slice).unwrap_or_default() {
            if candidates.remove(*caller) {
                dependent.push(caller);
            }
        }
    }
    candidates
}

fn contract_expression_reads_memory(expression: &SyntaxTerm, callees: &mut MemoryCalls) -> bool {
    match expression {
        SyntaxTerm::Resource(_)
        | SyntaxTerm::ProgramExpression(
            ProgramExpression::Variable(crate::kernel::BindingName::Named(_))
            | ProgramExpression::Value(_),
        ) => return false,
        // `address(p)` of a name is that pointer value's integer
        // representation: it reads nothing its operand does not.
        // An operand with no C form is read where it is evaluated.
        SyntaxTerm::CUnary {
            operand,
            op:
                CUnaryOp::Cast(CastShape {
                    target_type: ProgramType::UInt64,
                    ..
                }),
        } if contract_expression_as_program_expression(operand).is_none_or(|expression| {
            matches!(
                expression,
                ProgramExpression::Variable(crate::kernel::BindingName::Named(_))
                    | ProgramExpression::Value(_)
            )
        }) =>
        {
            return contract_expression_reads_memory(operand, callees);
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
            expression,
            target_type: ProgramType::UInt64,
            ..
        }) if matches!(
            expression.as_ref(),
            ProgramExpression::Variable(crate::kernel::BindingName::Named(_))
                | ProgramExpression::Value(_)
        ) =>
        {
            return false;
        }
        // Arithmetic casts and address computations are not themselves
        // loads. Inspect their operands even when the conservative scan
        // would have stopped at the outer operation.
        SyntaxTerm::CUnary { operand, op } if callees.mode == MemoryScan::Reads => {
            return matches!(op, CUnaryOp::Load | CUnaryOp::TypedLoad(_))
                || contract_expression_reads_memory(operand, callees);
        }
        SyntaxTerm::ProgramExpression(value) if callees.mode == MemoryScan::Reads => {
            return !validation::program_expression_reads_no_memory(value);
        }
        // A memory read, a program point selector, a resource observation, or any
        // C fragment richer than a name is conservatively memory-dependent.
        SyntaxTerm::QualifiedC { .. }
        | SyntaxTerm::ResourceField(_)
        | SyntaxTerm::ResourceCount(_)
        | SyntaxTerm::ResourceWildcard
        | SyntaxTerm::ProgramExpression(_)
        | SyntaxTerm::CUnary { .. }
        | SyntaxTerm::MemoryLoad { .. }
        | SyntaxTerm::Field { .. }
        | SyntaxTerm::Index(_, _)
        | SyntaxTerm::ArrayIndex { .. }
        | SyntaxTerm::Old(_)
        | SyntaxTerm::Exact(_)
        | SyntaxTerm::At { .. } => return true,
        SyntaxTerm::Call { name, .. }
            // Numeric conversions and exact integer operations are pure;
            // any memory read remains visible in their explicit arguments.
            if !integer_conversions::is_integer_conversion(name)
                && !integer_truncation::is_integer_truncation(name)
                && name != "to_nat"
            => {
                callees.names.push(name.clone());
            }
        _ => {}
    }
    input_reads_memory(validation::AnalysisInput::Term(expression), callees)
}

fn click_proposition_reads_memory(
    proposition: &SyntaxProposition,
    callees: &mut MemoryCalls,
) -> bool {
    match proposition {
        SyntaxProposition::PredicateCall { name, .. } if name != "ieee_eq" => true,
        // Resource separation, containment, loadability, states, and
        // predicates all observe the C state.
        SyntaxProposition::Separate { .. }
        | SyntaxProposition::ResourceViewable { .. }
        | SyntaxProposition::Contains { .. }
        | SyntaxProposition::Loadable { .. }
        | SyntaxProposition::At { .. } => true,
        _ => input_reads_memory(validation::AnalysisInput::Proposition(proposition), callees),
    }
}

fn input_reads_memory(input: validation::AnalysisInput<'_>, callees: &mut MemoryCalls) -> bool {
    use validation::AnalysisInput;
    input.any_child(|child| match child {
        AnalysisInput::Term(term) => contract_expression_reads_memory(term, callees),
        AnalysisInput::Proposition(prop) => click_proposition_reads_memory(prop, callees),
        AnalysisInput::Resource(_) => false,
    })
}

#[derive(Clone, Debug)]
pub(super) struct ResourceEnvironment {
    definitions: BTreeMap<String, ResourceDefinition>,
    iterated_projections:
        std::sync::Arc<BTreeMap<String, std::sync::Arc<crate::kernel::IteratedProjection>>>,
    fold_sources: std::sync::Arc<std::sync::OnceLock<BTreeMap<String, ResourceFoldSource>>>,
    /// Each composite definition compiled once against its own
    /// parameters, as the kernel instantiates it at a held fact.
    compiled_definitions:
        std::sync::Arc<std::sync::OnceLock<Vec<crate::kernel::CompositeResourceDefinition>>>,
    /// The same definitions prepared once for every function of the file.
    prepared_definitions:
        std::sync::Arc<std::sync::OnceLock<crate::kernel::PreparedCompositeResourceDefinitions>>,
    /// The defined resources whose bodies name memory, worked out once.
    naming_memory: std::sync::Arc<std::sync::OnceLock<BTreeSet<String>>>,
    /// C layouts are file-local, but resource bodies are shared by every
    /// function in that file. Retain them so struct-pointer arithmetic in a
    /// composite body keeps its physical element width.
    struct_layouts: BTreeMap<String, crate::languages::interface::RecordLayout>,
}

#[derive(Debug)]
struct ResourceFoldSource {
    body: CompositeResourceBody,
    arms: BTreeMap<String, (Vec<(String, ClickType)>, CompositeResourceBody)>,
}

impl PartialEq for ResourceEnvironment {
    fn eq(&self, other: &Self) -> bool {
        self.definitions == other.definitions && self.struct_layouts == other.struct_layouts
    }
}
impl Eq for ResourceEnvironment {}

impl ResourceEnvironment {
    fn new(definitions: &[ResourceDefinition]) -> Self {
        Self::with_struct_layouts(definitions, &BTreeMap::new())
    }

    fn with_struct_layouts(
        definitions: &[ResourceDefinition],
        struct_layouts: &BTreeMap<String, crate::languages::interface::RecordLayout>,
    ) -> Self {
        Self {
            fold_sources: Default::default(),
            compiled_definitions: Default::default(),
            prepared_definitions: Default::default(),
            naming_memory: Default::default(),
            iterated_projections: std::sync::Arc::new(
                definitions
                    .iter()
                    .filter_map(|definition| {
                        let body = definition.composite_body()?;
                        let clause = body.contains().iter().find_map(|clause| match clause {
                            ResourceClause::Iterated(clause) => Some(clause),
                            _ => None,
                        })?;
                        let spec = lowering::iterated_clause_to_spec(clause).ok()?;
                        let parameters = definition
                            .parameters()
                            .iter()
                            .map(FunctionParameter::binding_name)
                            .collect();
                        Some((
                            definition.name().to_string(),
                            std::sync::Arc::new(crate::kernel::IteratedProjection {
                                spec,
                                parameters,
                            }),
                        ))
                    })
                    .collect(),
            ),
            definitions: definitions
                .iter()
                .map(|definition| (definition.name().to_string(), definition.clone()))
                .collect(),
            struct_layouts: struct_layouts.clone(),
        }
    }

    fn get(&self, name: &str) -> Option<&ResourceDefinition> {
        self.definitions.get(name)
    }

    /// Whether the resource `name` has a body that names no memory in any
    /// case, itself or through a resource it holds. Read from the
    /// declarations, so it is known while the bodies are lowered.
    fn names_no_memory(&self, name: &str) -> bool {
        self.definitions.contains_key(name)
            && !self
                .naming_memory
                .get_or_init(|| resources_naming_memory(&self.definitions))
                .contains(name)
    }

    fn fold_source(&self, name: &str) -> Result<&ResourceFoldSource, ClickError> {
        self.fold_sources
            .get()
            .and_then(|sources| sources.get(name))
            .ok_or_else(|| ClickError::new("resource fold source metadata was not prepared"))
    }

    fn struct_layouts(&self) -> &BTreeMap<String, crate::languages::interface::RecordLayout> {
        &self.struct_layouts
    }
}

/// The resources whose bodies name memory, directly or through a resource they
/// hold. One that `definitions` lacks may name some; an abstract one names
/// none. Linear in the bodies.
fn resources_naming_memory(definitions: &BTreeMap<String, ResourceDefinition>) -> BTreeSet<String> {
    let mut naming = BTreeSet::new();
    let mut pending = Vec::new();
    let mut holders: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for definition in definitions.values() {
        let mut bodies: Vec<_> = definition.composite_body().into_iter().collect();
        let mut names_memory = false;
        while let Some(body) = bodies.pop() {
            bodies.extend(
                body.matched
                    .iter()
                    .flat_map(|body| &body.arms)
                    .map(|arm| &arm.body),
            );
            let mut held: Vec<&str> = body.children.iter().map(|c| c.resource.as_str()).collect();
            for mut clause in &body.contains {
                while let ResourceClause::Conditional { resource, .. }
                | ResourceClause::Named { resource, .. }
                | ResourceClause::Quantified { resource, .. } = clause
                {
                    clause = resource;
                }
                match clause {
                    ResourceClause::Declared {
                        kind: ResourceKind::Token,
                        ..
                    } => {}
                    ResourceClause::Declared { name, .. } => held.push(name),
                    _ => names_memory = true,
                }
            }
            for name in held {
                crate::instrumentation::record_deterministic_work(1);
                names_memory |= !definitions.contains_key(name);
                holders.entry(name).or_default().push(definition.name());
            }
        }
        if names_memory {
            naming.insert(definition.name().to_owned());
            pending.push(definition.name());
        }
    }
    while let Some(name) = pending.pop() {
        for holder in holders.get(name).into_iter().flatten() {
            crate::instrumentation::record_deterministic_work(1);
            if naming.insert((*holder).to_owned()) {
                pending.push(holder);
            }
        }
    }
    naming
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct TheoremEnvironment {
    /// A declaration-order prefix of the standard library's theorems, shared
    /// with every other environment in the process rather than copied: a
    /// verification pays for the library theorems it looks up, not for the
    /// whole library.
    standard_library: &'static [TheoremDefinition],
    /// The name index of the library selection `standard_library` is a
    /// prefix of.
    standard_library_index: &'static BTreeMap<String, usize>,
    standard_library_conclusions: &'static planning::theorems::TheoremConclusionIndex,
    discovery_library_end: usize,
    definition_conclusions: planning::theorems::TheoremConclusionIndex,
    /// Theorems declared after `standard_library`, by identity. The parser
    /// resolved every citation to one: a library theorem's is qualified, so
    /// no file theorem shares it, and a file refuses a duplicate theorem.
    definitions: BTreeMap<String, TheoremDefinition>,
}

impl TheoremEnvironment {
    fn new<'a>(definitions: impl IntoIterator<Item = &'a TheoremDefinition>) -> Self {
        static NO_LIBRARY: BTreeMap<String, usize> = BTreeMap::new();
        static NO_CONCLUSIONS: std::sync::LazyLock<planning::theorems::TheoremConclusionIndex> =
            std::sync::LazyLock::new(Default::default);
        Self::with_library_prefix(&[], &NO_LIBRARY, &NO_CONCLUSIONS, definitions)
    }

    /// The whole Click library followed by `definitions`. Built-in tactics
    /// apply library theorems by name whatever a file imports.
    fn with_standard_library<'a>(
        definitions: impl IntoIterator<Item = &'a TheoremDefinition>,
    ) -> Result<Self, ClickError> {
        let library = validation::full_library()?;
        Ok(Self::with_library_prefix(
            library.theorem_definitions(),
            library.theorem_index(),
            library.theorem_conclusions(),
            definitions,
        ))
    }

    /// Discovery selects laws visible in the source, so expansion can cite
    /// them without adding library imports.
    fn with_discovery_library(mut self, file: &ClickFile) -> Result<Self, ClickError> {
        let library = validation::file_library(file)?;
        self.standard_library_conclusions = library.theorem_conclusions();
        self.discovery_library_end = library.theorem_definitions().partition_point(|theorem| {
            self.standard_library_index
                .get(theorem.name())
                .is_some_and(|ordinal| *ordinal < self.standard_library.len())
        });
        Ok(self)
    }

    /// The theorems of the whole Click library before position `end`,
    /// followed by `definitions`.
    fn with_full_library_prefix<'a>(
        end: usize,
        definitions: impl IntoIterator<Item = &'a TheoremDefinition>,
    ) -> Result<Self, ClickError> {
        let library = validation::full_library()?;
        Ok(Self::with_library_prefix(
            &library.theorem_definitions()[..end],
            library.theorem_index(),
            library.theorem_conclusions(),
            definitions,
        ))
    }

    /// `standard_library` must be a prefix of the library selection that
    /// `standard_library_index` indexes.
    fn with_library_prefix<'a>(
        standard_library: &'static [TheoremDefinition],
        standard_library_index: &'static BTreeMap<String, usize>,
        standard_library_conclusions: &'static planning::theorems::TheoremConclusionIndex,
        definitions: impl IntoIterator<Item = &'a TheoremDefinition>,
    ) -> Self {
        let mut environment = Self {
            standard_library,
            standard_library_index,
            standard_library_conclusions,
            discovery_library_end: standard_library.len(),
            definition_conclusions: Default::default(),
            definitions: BTreeMap::new(),
        };
        for definition in definitions {
            environment.insert(definition.clone());
        }
        environment
    }

    fn get(&self, name: &str) -> Option<&TheoremDefinition> {
        self.definitions.get(name).or_else(|| {
            self.standard_library_index
                .get(name)
                .and_then(|index| self.standard_library.get(*index))
        })
    }

    fn conclusion_candidates<'a>(
        &'a self,
        goal: &SyntaxProposition,
    ) -> impl Iterator<Item = &'a planning::theorems::TheoremCandidate> {
        self.definition_conclusions
            .candidates(goal, usize::MAX)
            .chain(
                self.standard_library_conclusions
                    .candidates(goal, self.discovery_library_end),
            )
    }

    fn insert(&mut self, definition: TheoremDefinition) {
        if !definition.is_bound_law() {
            self.definition_conclusions
                .insert(&definition, self.definitions.len());
        }
        self.definitions
            .insert(definition.name().to_string(), definition);
    }
}

#[derive(Clone, Eq, PartialEq)]
pub struct VerifiedProgramTheorem {
    pub source_path: String,
    /// Fixed-size identity of all selected compiler imports on which this
    /// theorem depends, when verification used the prepared-import route.
    pub import_identity: Option<String>,
    /// Fixed-size identity of the C inputs, Click proof source, target/profile,
    /// and resource semantics under which this theorem was checked. `None`
    /// denotes a theorem assembled by a legacy internal path that has not yet
    /// crossed the shared verification boundary.
    pub artifact_identity: Option<verification::ProofArtifactIdentity>,
    /// The C implementation target this theorem was checked under. Set when
    /// the artifact crosses the shared verification boundary; a legacy
    /// internal path leaves the default target in place.
    pub target: crate::languages::c::target::CTarget,
    /// The CLI proof boundary under which this artifact was produced.
    pub selection: Option<ProofSelection>,
    /// Shared by every theorem one proof issued, like `proof_tactics`: the
    /// block carries the whole grouped proof, and a proof issues a theorem
    /// per path and claim.
    pub function_block: std::sync::Arc<FunctionBlock>,
    pub claim: VerifiedClaim,
    pub proof_kind: ProofKind,
    /// The source proof text, shared by every theorem one proof issued.
    pub proof_tactics: Option<std::sync::Arc<[ProofTactic]>>,
    pub expanded_proof: Option<ProofCertificate>,
    pub expansion_blocker: Option<String>,
    pub specification: FunctionSpecification,
    pub theorem: Theorem,
    pub concrete_loop_execution: bool,
    /// Shared by every theorem one proof issued: a grouped proof issues one
    /// theorem per path and claim over the same checked execution, so the
    /// `Arc` both avoids a per-theorem copy of every path and gives
    /// finalization an exact identity to visit that execution once.
    pub(crate) checked_execution: std::sync::Arc<CheckedFunctionExecution>,
    /// Exact proposition authority issued by the completed kernel proof and
    /// bound to this theorem's function path. Resource and effect claims keep
    /// their dedicated finalization checks instead.
    pub(crate) checked_proposition: Option<CheckedFunctionProposition>,
    pub(crate) frontier_loop_clauses: std::sync::Arc<[StructuralClause]>,
    pub(crate) frontier_loop_rules: std::sync::Arc<[VerifiedLoopRule]>,
    /// The entry the proof that issued this theorem was built from, shared
    /// by every theorem of that proof.
    pub(in crate::surface) entry_context: Option<std::sync::Arc<proof::ProofEntryContext>>,
    /// The checked function's source layout, which spells the certificate's
    /// step results when it is rendered after checking.
    pub(in crate::surface) source_layout: TheoremSourceLayout,
}

/// The source layout a verified theorem's certificate is spelled by. It is
/// presentation, not what the theorem states, so it never makes two
/// theorems unequal.
#[derive(Clone, Default)]
pub(in crate::surface) struct TheoremSourceLayout(
    pub(in crate::surface) Option<lowering::SourceExecutionLayout>,
);

impl PartialEq for TheoremSourceLayout {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for TheoremSourceLayout {}

// Retained executions and proof states share large graphs. Formatting a
// verification result (notably unwrap_err's unexpected-success panic) must
// identify the artifact without recursively dumping those graphs.
impl fmt::Debug for VerifiedProgramTheorem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let claim = match &self.claim {
            VerifiedClaim::Ensure { index, .. } => ("ensures", *index),
            VerifiedClaim::ExceptionalEnsure { index, .. } => ("exceptional ensures", *index),
        };
        f.debug_struct("VerifiedProgramTheorem")
            .field("source_path", &self.source_path)
            .field("function", &self.function_block.signature().name())
            .field("claim", &claim)
            .field("proof_kind", &self.proof_kind)
            .field("target", &self.target)
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofSelection {
    pub entry_module: Option<String>,
    pub selected_proofs: Vec<String>,
    pub assumed_theorems: Vec<String>,
    pub assumed_functions: Vec<String>,
    /// Explicit runtime specifications on which this conditional artifact depends.
    pub runtime_assumptions: Vec<String>,
    /// Checked origin, canonical types, and specification identity for
    /// the selected modeled pthread projection, when present.
    pub modeled_pthread_binding: Option<crate::languages::c::thread_runtime::ModeledPthreadBinding>,
}

#[derive(Clone, Debug)]
pub struct VerifiedPureTheorem {
    pub theorem_definition: TheoremDefinition,
    pub ensure_index: usize,
    pub ensure_clause: EnsureClause,
    pub proof_kind: ProofKind,
    pub proof: Option<ProofCertificate>,
    contract_value_parameters: Option<std::sync::Arc<ContractValueParameters>>,
    pub requires: Vec<Proposition>,
    pub conclusion: Proposition,
    pub(crate) kernel_authority: Option<KernelVerifiedPureTheorem>,
    /// Retained source-proof evidence. Kernel axioms and execution/refinement
    /// rules retain their authority through their dedicated checker instead.
    pub(crate) checked_completion: Option<TheoremProofCompletion>,
}

#[derive(Clone)]
pub(crate) enum TheoremProofCompletion {
    Proposition(crate::kernel::proof::CheckedProposition),
}

impl std::fmt::Debug for TheoremProofCompletion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Proposition(completion) => f
                .debug_struct("PropositionCompletion")
                .field("closed_without_assumptions", &completion.is_closed())
                .finish(),
        }
    }
}

// Public theorem equality compares the declaration and its checked
// presentation, as before. Opaque retained proof handles are evidence,
// not a new structural equality or cache key for the verifier.
impl PartialEq for VerifiedPureTheorem {
    fn eq(&self, other: &Self) -> bool {
        self.theorem_definition == other.theorem_definition
            && self.ensure_index == other.ensure_index
            && self.ensure_clause == other.ensure_clause
            && self.proof_kind == other.proof_kind
            && self.proof == other.proof
            && self.requires == other.requires
            && self.conclusion == other.conclusion
            && self.kernel_authority == other.kernel_authority
    }
}
impl Eq for VerifiedPureTheorem {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VerifiedClaim {
    Ensure { index: usize, clause: EnsureClause },
    ExceptionalEnsure { index: usize, clause: EnsureClause },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofKind {
    Axiom,
    Pure,
    Solve,
    TacticScript,
    LoopVerification,
}

/// The captured names a report is rendered with, entered until it drops.
struct ReportScope {
    _model_accessors: Option<diagnostics::ModelAccessorScope>,
    _c_library_pointers: Option<proof_diagnostics::render::CLibraryPointerNames>,
    _contract_value_parameters: Option<printing::ContractValueParameterScope>,
    _context: Option<ReportRenderContextScope>,
}

/// What an error's lazily rendered report reads from its thread beyond the
/// error itself: the kernel tables of its session, and the naming of the
/// function that was checked. Taken once, where the error leaves a
/// verification entry point, and installed as the only such state while the
/// report renders, so the report is the same on any thread and after any
/// later verification.
#[derive(Clone)]
pub(crate) struct ReportRenderContext {
    kernel: crate::kernel::ReportSessionTables,
    naming: proof_diagnostics::render::CapturedAmbientNaming,
    objects: diagnostics::CapturedObjectFields,
    rust: diagnostics::CapturedRustSpelling,
    struct_values: struct_values::CapturedStructValues,
}

impl ReportRenderContext {
    fn capture() -> Self {
        Self {
            kernel: crate::kernel::ReportSessionTables::capture(),
            naming: proof_diagnostics::render::CapturedAmbientNaming::capture(),
            objects: diagnostics::CapturedObjectFields::capture(),
            rust: diagnostics::CapturedRustSpelling::capture(),
            struct_values: struct_values::CapturedStructValues::capture(),
        }
    }

    /// Makes this the context in force and returns the one it replaced.
    fn install(self) -> Self {
        Self {
            kernel: self.kernel.install(),
            naming: self.naming.install(),
            objects: self.objects.install(),
            rust: self.rust.install(),
            struct_values: self.struct_values.install(),
        }
    }
}

impl std::fmt::Debug for ReportRenderContext {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ReportRenderContext")
    }
}

/// Restores the context a report's own replaced.
struct ReportRenderContextScope(Option<ReportRenderContext>);

impl Drop for ReportRenderContextScope {
    fn drop(&mut self) {
        if let Some(previous) = self.0.take() {
            previous.install();
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct ReportDetail {
    /// The prepared program's accessor spellings, retained for lazy reports.
    model_accessors: Option<diagnostics::CapturedModelAccessors>,
    /// The library values' names, such as `stdout`, retained for lazy reports.
    c_library_pointers: Option<proof_diagnostics::render::CapturedCLibraryPointers>,
    /// The named contracts' value parameters, retained for lazy reports.
    contract_value_parameters: Option<std::sync::Arc<ContractValueParameters>>,
    implicit_step: Option<&'static str>,
    missing_tactic_requirement: Option<String>,
    /// Instantiated declared theorem prerequisite, for discovery diagnostics only.
    missing_theorem_requirement: Option<String>,
    /// The Click declaration (a function block, named contract or theorem)
    /// this failure is about, when no C statement has run and no tactic has
    /// been checked: a contract that could not be set up at entry, or an
    /// `executes` theorem refused before its proof.
    declaration: Option<String>,
    /// The written tactic being checked when a failure with no proof-step
    /// site of its own arose: its claim and source occurrence.
    source_tactic: Option<(String, Vec<usize>)>,
    /// The resource fact a refused C operation needed and the state did not
    /// hold. Planning input, like an unresolved requirement: execution search opens the
    /// one folded resource whose body holds it (design/proof-reuse.md R4).
    missing_resource: Option<crate::kernel::ResourceFact>,
    /// The proposition a refused C operation needed, for the report's
    /// `goal:` line when no unresolved requirement carries it. Diagnostics
    /// only: no planner reads it.
    goal: Option<Proposition>,
    /// What the source can write instead, for the report's last `help:` line.
    help: Option<&'static str>,
    /// A written goal whose lowering had not completed when search stopped.
    written_goal: Option<String>,
    /// Whether a write and a live view concretely overlap, when reporting a write prerequisite.
    live_view_write_overlap: Option<bool>,
    /// The step a proof search planned that the checker refused, as
    /// `click expand` writes it.
    planned_step: Option<proof::PlannedStep>,
    /// The refused operation has several checked successors. A linear step
    /// reports the split so a planner can route the proof at this frontier.
    path_case_split: Option<PathCaseSplit>,
    timing_tactic: Option<TimingTacticContext>,
    /// A selected source location names no proof: a mistake in the
    /// command, not a verifier failure.
    location_selection: bool,
}

impl ReportDetail {
    fn capture() -> Option<std::sync::Arc<Self>> {
        let model_accessors = diagnostics::CapturedModelAccessors::capture();
        let c_library_pointers = proof_diagnostics::render::CapturedCLibraryPointers::capture();
        let contract_value_parameters = printing::contract_value_parameters_in_scope();
        let implicit_step = proof_trace::implicit_step();
        let timing_tactic = current_timing_tactic();
        (model_accessors.is_some()
            || c_library_pointers.is_some()
            || contract_value_parameters.is_some()
            || implicit_step.is_some()
            || timing_tactic.is_some())
        .then(|| {
            std::sync::Arc::new(Self {
                model_accessors,
                c_library_pointers,
                contract_value_parameters,
                implicit_step,
                timing_tactic,
                ..Self::default()
            })
        })
    }
}

/// What the verifier is working on, for locating a failure that carries no
/// site of its own. This is diagnostics only: nothing reads it to decide a
/// proof.
#[derive(Default)]
struct AmbientProofSource {
    declaration: Option<String>,
    tactic: Option<(String, usize)>,
}

thread_local! {
    static AMBIENT_PROOF_SOURCE: std::cell::RefCell<AmbientProofSource> =
        std::cell::RefCell::new(AmbientProofSource::default());
}

/// Starts verifying the Click declaration `name`; no tactic of it has been
/// addressed yet.
/// The declaration whose proof is being checked, if any.
pub(in crate::surface) fn ambient_declaration() -> Option<String> {
    AMBIENT_PROOF_SOURCE.with(|ambient| ambient.borrow().declaration.clone())
}

pub(crate) fn enter_ambient_declaration(name: &str) {
    proof_diagnostics::render::clear_ambient_naming();
    diagnostics::enter_rust_spelling(None);
    AMBIENT_PROOF_SOURCE.with(|ambient| {
        *ambient.borrow_mut() = AmbientProofSource {
            declaration: Some(name.to_owned()),
            tactic: None,
        };
    });
}

/// Records that `claim_label`'s source tactic `source_index` is being
/// checked.
pub(crate) fn note_ambient_source_tactic(claim_label: &str, source_index: usize) {
    AMBIENT_PROOF_SOURCE.with(|ambient| {
        let mut ambient = ambient.borrow_mut();
        if ambient
            .tactic
            .as_ref()
            .is_none_or(|(claim, index)| claim != claim_label || *index != source_index)
        {
            ambient.tactic = Some((claim_label.to_owned(), source_index));
        }
    });
}

/// Records that a generated step with no written tactic, such as the
/// implicit tail, is being checked: a failure there must not name the
/// written tactic checked before it, which may lie on another path.
pub(crate) fn clear_ambient_source_tactic() {
    AMBIENT_PROOF_SOURCE.with(|ambient| ambient.borrow_mut().tactic = None);
}

pub(crate) fn clear_ambient_proof_source() {
    proof_diagnostics::render::clear_ambient_naming();
    AMBIENT_PROOF_SOURCE.with(|ambient| *ambient.borrow_mut() = AmbientProofSource::default());
}

#[derive(Debug)]
pub struct ClickError {
    message: String,
    rendered: std::sync::OnceLock<Box<str>>,
    kind: ClickErrorKind,
    failed_tactic: Option<&'static str>,
    proof_refusal: Option<ProofRefusal>,
    verification_stop: Option<instrumentation::VerificationStop>,
    diagnostic: Option<std::sync::Arc<proof_diagnostics::ProofFailureDiagnostic>>,
    search_failures: Option<std::sync::Arc<Vec<proof_diagnostics::ProofSearchFailure>>>,
    unresolved_requirement: Option<std::sync::Arc<UnresolvedRequirement>>,
    /// Report detail few errors carry, shared behind one pointer so the
    /// error stays small enough to return by value.
    report_detail: Option<std::sync::Arc<ReportDetail>>,
    /// The thread state this error's lazily rendered report reads, taken
    /// where the error leaves a verification entry point.
    report_context: Option<std::sync::Arc<ReportRenderContext>>,
}

const _: () = assert!(std::mem::size_of::<ClickError>() < 128);

/// How to split the checked successors of an operation that refused a linear step.
#[derive(Clone, Debug, Eq, PartialEq)]
enum PathCaseSplit {
    /// No split has a Click spelling.
    Unspelled,
    /// A proof `if` on this source condition, first.
    Condition(SyntaxProposition),
    /// A proof `match` on an enum value, one arm per variant, as a Rust
    /// `match` of a value whose variant is not yet known needs.
    Match(ProofMatch),
    /// The checked next call has one returned and one threw successor.
    CallOutcomes,
}

/// The cause of a refused input or checked proof operation. `Proof` means
/// evidence was unavailable to this check; it is not a claim that C is unsafe.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClickErrorKind {
    Syntax,
    WorkLimitReached,
    TimedOut,
    Type,
    Proof,
    Unsupported,
    Internal,
}

/// The reason a proof operation was refused, when the verifier can classify it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofRefusal {
    Tactic,
    UnsuccessfulSearch,
    ImplicitStatementSearch,
    IncompleteProof,
    Contract,
}

/// A concrete failure outcome reported by verification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VerificationOutcome {
    SyntaxError,
    TypeError,
    TacticError,
    UnsuccessfulSearch,
    IncompleteProof,
    ContractError,
    Unsupported,
    InternalError,
    WorkLimitReached,
    TimedOut,
}

impl VerificationOutcome {
    pub const ALL: [Self; 10] = [
        Self::SyntaxError,
        Self::TypeError,
        Self::TacticError,
        Self::UnsuccessfulSearch,
        Self::IncompleteProof,
        Self::ContractError,
        Self::Unsupported,
        Self::InternalError,
        Self::WorkLimitReached,
        Self::TimedOut,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Self::SyntaxError => "syntax error",
            Self::TypeError => "type error",
            Self::TacticError => "tactic error",
            Self::UnsuccessfulSearch => "unsuccessful search",
            Self::IncompleteProof => "incomplete proof",
            Self::ContractError => "contract error",
            Self::Unsupported => "unsupported",
            Self::InternalError => "internal error",
            Self::WorkLimitReached => "work limit reached",
            Self::TimedOut => "timed out",
        }
    }
}

/// A diagnostic classified before terminal rendering starts.
pub struct VerificationDiagnostic<'a> {
    error: &'a ClickError,
    outcome: VerificationOutcome,
    missing_classification: bool,
}

impl<'a> VerificationDiagnostic<'a> {
    pub fn error(&self) -> &'a ClickError {
        self.error
    }

    pub fn outcome(&self) -> VerificationOutcome {
        self.outcome
    }

    pub fn concise_report_parts(&self) -> (String, Vec<String>) {
        self.error
            .render_concise_parts(self.outcome, self.missing_classification)
    }
}

/// The authored requirement and argument bindings behind a prepared theorem premise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct TheoremRequirementSource {
    index: usize,
    clause: SyntaxProposition,
    bindings: std::sync::Arc<[(String, SyntaxTerm)]>,
}

/// A required kernel verification condition that a checked execution step
/// could not discharge through its exact routes.
///
/// This is planning input, not proof evidence.  It stays attached to the
/// ordinary error while that error gains diagnostic context, so a smart
/// caller can construct an explicit proof at the exact refused frontier.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct UnresolvedRequirement {
    pub(in crate::surface) proposition: Proposition,
    pub(in crate::surface) context: Option<String>,
    pub(in crate::surface) introductions: crate::kernel::LoweringIntroductions,
    pub(in crate::surface) call_site: Option<std::sync::Arc<crate::kernel::CallRequirementSource>>,
    /// For the truthiness obligation an `assert` leaves on its false path
    /// (`0 == 1`, which holds only where that path is unreachable), the
    /// asserted condition: what a proof at the step's pre-state shows.
    pub(in crate::surface) assertion_condition: Option<crate::kernel::ProgramExpression>,
    pub(in crate::surface) theorem_source: Option<std::sync::Arc<TheoremRequirementSource>>,
    /// The defined successor of a C operation supplied this safety goal.
    pub(in crate::surface) statement_safety: bool,
    /// The Surface spelling the tactic that owes this requirement gave it
    /// where it created it, such as a `fold` body fact with the resource's
    /// arguments substituted. Proofs state the requirement this way.
    pub(in crate::surface) surface: Option<SyntaxProposition>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct TimingTacticContext {
    source_tactic_path: Option<Vec<usize>>,
    claim_label: String,
    tactic_index: usize,
    tactic_name: String,
    tactic_class: String,
    statement_index: usize,
    source_index: usize,
}

thread_local! {
    static ACTIVE_TIMING_TACTICS: std::cell::RefCell<Vec<TimingTacticContext>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

fn push_timing_tactic(context: TimingTacticContext) {
    ACTIVE_TIMING_TACTICS.with(|active| active.borrow_mut().push(context));
}

fn pop_timing_tactic(context: &TimingTacticContext) {
    ACTIVE_TIMING_TACTICS.with(|active| {
        let mut active = active.borrow_mut();
        if let Some(index) = active.iter().rposition(|candidate| candidate == context) {
            active.remove(index);
        }
    });
}

fn current_timing_tactic() -> Option<TimingTacticContext> {
    ACTIVE_TIMING_TACTICS.with(|active| active.borrow().last().cloned())
}

#[derive(Clone)]
pub struct ProgramVerificationSession {
    c_sources: Vec<(String, String)>,
    click_project: Option<ClickProject>,
    pub(crate) prepared_imports: Option<Vec<crate::languages::c::compiler_import::PreparedCImport>>,
    pub(crate) prepared_program_import: Option<crate::languages::PreparedProgram>,
    baseline_file: ClickFile,
    verified_function_environment: ExecutionEnvironment,
    environment_identity: verification::ProofArtifactIdentity,
    /// The kernel generation `verified_function_environment` was built
    /// under. Its states live in this thread's kernel tables, which the
    /// next fresh verification on the thread replaces.
    kernel_generation: u64,
    /// The kernel tables as they stood once that environment was built. Each
    /// check restores them first, so a check starts from exactly the
    /// environment's own state and leaves nothing behind for the next: a
    /// session's memory is bounded by its largest check, not their sum.
    kernel_state: crate::kernel::VerificationSessionState,
}

impl ClickFile {
    pub fn imports(&self) -> &[ImportDeclaration] {
        &self.imports
    }

    /// The `library/` identities of modules imported explicitly or implied
    /// by this file's paths and declarations. The verifier adds the implicit
    /// modules and transitive dependencies when determining visibility.
    pub fn library_imports(&self) -> &[String] {
        &self.library_imports
    }

    /// Where the parser read the entry module's declarations and proofs.
    pub(in crate::surface) fn source_spans(&self) -> &std::sync::Arc<parser::SourceSpans> {
        &self.source_spans
    }

    pub(crate) fn entry_module(&self) -> Option<&str> {
        self.entry_module.as_deref()
    }

    pub fn verifying_sources(&self) -> &[String] {
        &self.verifying_sources
    }

    /// The language of this file's `verifying` sources.
    pub fn source_language(&self) -> crate::languages::SourceLanguage {
        crate::languages::SourceLanguage::of_sources(
            self.verifying_sources.iter().map(String::as_str),
        )
    }

    /// The declared C implementation target, if this file selects one.
    pub fn declared_c_target(&self) -> Option<crate::languages::c::target::CTarget> {
        self.c_target
    }

    /// The C implementation target this file's sources are preprocessed and
    /// verified under, defaulting to the supported kernel target.
    pub fn selected_c_target(&self) -> crate::languages::c::target::CTarget {
        self.c_target
            .unwrap_or(crate::languages::c::target::CTarget::SUPPORTED)
    }

    pub fn selected_thread_runtime(&self) -> crate::languages::c::thread_runtime::CThreadRuntime {
        self.thread_runtime
    }

    pub fn algebraic_type_definitions(&self) -> &[AlgebraicTypeDefinition] {
        &self.algebraic_type_definitions
    }

    pub fn predicate_definitions(&self) -> &[PredicateDefinition] {
        &self.predicate_definitions
    }

    pub fn click_function_definitions(&self) -> &[ClickFunctionDefinition] {
        &self.click_function_definitions
    }

    pub fn resource_definitions(&self) -> &[ResourceDefinition] {
        &self.resource_definitions
    }

    pub fn theorem_definitions(&self) -> &[TheoremDefinition] {
        &self.theorem_definitions
    }

    pub fn contract_definitions(&self) -> &[ContractDefinition] {
        &self.contract_definitions
    }

    pub fn function_blocks(&self) -> &[FunctionBlock] {
        &self.function_blocks
    }

    pub fn tactic_definitions(&self) -> &[TacticDefinition] {
        &self.tactic_definitions
    }

    fn declaration_owner(&self, identity: &DeclarationIdentity) -> Option<&str> {
        self.declaration_owners.get(identity).map(String::as_str)
    }

    fn interface_owner(&self, name: &str) -> Option<&str> {
        self.declaration_owner(&DeclarationIdentity::ProgramFunction(name.to_owned()))
            .filter(|owner| owner.ends_with(".interface.click"))
    }

    fn function_is_selected(&self, name: &str) -> bool {
        self.verify_interfaces.contains(name)
            || self.entry_module.as_ref().is_none_or(|entry| {
                self.declaration_owner(&DeclarationIdentity::ProgramFunction(name.to_string()))
                    .or_else(|| {
                        self.declaration_owner(&DeclarationIdentity::Tactic(name.to_string()))
                    })
                    == Some(entry.as_str())
            })
    }

    fn theorem_is_selected(&self, theorem: &TheoremDefinition) -> bool {
        if theorem.is_interface_export() || theorem.is_bound_law() {
            return false;
        }
        match &self.entry_module {
            None => true,
            Some(entry) => {
                self.declaration_owner(&DeclarationIdentity::Theorem(theorem.name().to_owned()))
                    == Some(entry.as_str())
            }
        }
    }
}

impl AlgebraicTypeDefinition {
    /// Only a Click datatype binds a parameter in a field declarator.
    /// An imported record's field already has its instantiated program
    /// type, including any rigid parameter of the enclosing template.
    pub(in crate::surface) fn field_parameter(&self, ty: InterfaceType) -> Option<&'static str> {
        if self.struct_value.is_some() {
            return None;
        }
        Some(ty.element_parameter()?.name())
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn type_parameters(&self) -> &[String] {
        &self.type_parameters
    }

    pub fn variants(&self) -> &[AlgebraicVariantDefinition] {
        &self.variants
    }

    pub fn is_primitive(&self) -> bool {
        self.primitive
    }

    /// The field names of a struct's value type, when this is one.
    pub(in crate::surface) fn struct_value(&self) -> Option<&struct_values::StructValue> {
        self.struct_value.as_ref()
    }
}

impl AlgebraicVariantDefinition {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn fields(&self) -> &[AlgebraicFieldType] {
        &self.fields
    }
}

impl PredicateDefinition {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn parameters(&self) -> &[FunctionParameter] {
        &self.parameters
    }

    pub fn type_parameters(&self) -> &[String] {
        &self.type_parameters
    }

    pub fn body(&self) -> &SyntaxProposition {
        &self.body
    }
}

impl ClickFunctionDefinition {
    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn parameters(&self) -> &[FunctionParameter] {
        &self.parameters
    }

    pub fn type_parameters(&self) -> &[String] {
        &self.type_parameters
    }

    pub fn return_type(&self) -> &ClickType {
        &self.return_type
    }

    pub fn return_object_class(&self) -> Option<&crate::kernel::effective_type::CAccessClass> {
        self.return_object_class.as_ref()
    }

    pub fn decreases(&self) -> Option<&SyntaxTerm> {
        self.decreases.as_ref()
    }

    /// The definition, or `None` for a library primitive operation, which
    /// nothing unfolds or evaluates.
    pub fn body(&self) -> Option<&SyntaxTerm> {
        self.body.as_ref()
    }
}

impl ResourceDefinition {
    /// Whether this is a field-bearing `abstract resource`, which no proof
    /// may fold, unfold, or observe.
    pub fn is_sealed(&self) -> bool {
        self.sealed
    }

    pub fn fields(&self) -> &[ResourceFieldDefinition] {
        self.composite_body
            .as_ref()
            .map_or(&[], |body| &body.fields)
    }

    pub fn field_schema(&self) -> Option<&crate::kernel::ResourceFieldSchema> {
        self.field_schema.as_ref()
    }

    pub fn is_fieldless(&self) -> bool {
        self.fields().is_empty()
    }

    pub(crate) fn supports_named_instances(&self) -> bool {
        !self.is_fieldless()
            || self
                .composite_body()
                .is_some_and(|body| !body.witnesses().is_empty())
    }

    pub fn is_authorized(&self) -> bool {
        self.authorized
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn parameters(&self) -> &[FunctionParameter] {
        &self.parameters
    }

    pub fn resource_parameters(&self) -> &[ResourceClause] {
        &self.resource_parameters
    }

    pub fn composite_body(&self) -> Option<&CompositeResourceBody> {
        self.composite_body.as_ref()
    }
}

impl CompositeResourceBody {
    fn names_plain_scalar_body_at_entry(&self) -> bool {
        self.fields.is_empty()
            && self.facts().is_empty()
            && self.condition().is_none()
            && self.matched.is_none()
            && matches!(self.contains(), [ResourceClause::OwnMemory(_)])
    }

    /// The named child slots of this body, its unmatched part and every
    /// match arm, each with the resource it owns, or `None` when two arms
    /// give one slot name different resources. A child may name another
    /// declared resource, so a slot's resource is a property of the
    /// definition, which the parser and declaration expansion both read.
    /// For a body that matches on a field, that field and, for each arm's
    /// variant, the child slots the arm holds with the resource each owns,
    /// the unmatched part's included. A proof `match` on the field selects
    /// one arm, so a slot whose resource differs between arms has one there.
    pub(in crate::surface) fn arm_child_slot_resources(
        &self,
    ) -> Option<(String, BTreeMap<String, BTreeMap<String, String>>)> {
        let matched = self.matched.as_ref()?;
        let named = |body: &CompositeResourceBody| {
            body.contains
                .iter()
                .filter_map(|clause| match clause {
                    ResourceClause::Named { binding, resource } => match resource.as_ref() {
                        ResourceClause::Declared { name, .. } => {
                            Some((binding.name.clone(), name.clone()))
                        }
                        _ => None,
                    },
                    _ => None,
                })
                .collect::<Vec<_>>()
        };
        let unmatched = named(self);
        let arms = matched
            .arms
            .iter()
            .map(|arm| {
                let mut slots = unmatched.iter().cloned().collect::<BTreeMap<_, _>>();
                slots.extend(named(&arm.body));
                (arm.variant.clone(), slots)
            })
            .collect();
        Some((matched.field.clone(), arms))
    }

    pub(in crate::surface) fn child_slot_resources(&self) -> BTreeMap<String, Option<String>> {
        let mut slots: BTreeMap<String, Option<String>> = BTreeMap::new();
        let bodies = std::iter::once(self).chain(
            self.matched
                .iter()
                .flat_map(|matched| &matched.arms)
                .map(|arm| &arm.body),
        );
        for body in bodies {
            for clause in &body.contains {
                let ResourceClause::Named { binding, resource } = clause else {
                    continue;
                };
                let ResourceClause::Declared { name, .. } = resource.as_ref() else {
                    continue;
                };
                slots
                    .entry(binding.name.clone())
                    .and_modify(|existing| {
                        if existing.as_deref() != Some(name.as_str()) {
                            *existing = None;
                        }
                    })
                    .or_insert_with(|| Some(name.clone()));
            }
        }
        slots
    }

    pub fn condition(&self) -> Option<&SyntaxProposition> {
        self.condition.as_ref()
    }

    pub fn contains(&self) -> &[ResourceClause] {
        &self.contains
    }

    pub fn facts(&self) -> &[SyntaxProposition] {
        &self.facts
    }

    pub fn witnesses(&self) -> &[ResourceWitness] {
        &self.witnesses
    }
}

impl TheoremDefinition {
    /// Whether this is a Click library `axiom`, trusted without proof.
    pub fn is_axiom(&self) -> bool {
        self.kind == TheoremKind::Axiom
    }

    /// Whether this statement is assumed through a library interface.
    pub fn is_interface_export(&self) -> bool {
        self.kind == TheoremKind::InterfaceExport
    }

    pub fn is_bound_law(&self) -> bool {
        self.kind == TheoremKind::BoundLaw
    }

    /// Where the parser read this theorem's clauses.
    pub(in crate::surface) fn parsed_body(&self) -> &parser::DeclarationBody {
        &self.body
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn parameters(&self) -> &[FunctionParameter] {
        &self.parameters
    }

    pub fn type_parameters(&self) -> &[String] {
        &self.type_parameters
    }

    pub fn requires(&self) -> &[Requirement] {
        &self.requires
    }

    pub fn ensures(&self) -> &[EnsureClause] {
        &self.ensures
    }

    /// The claim of ensure `index`: the keyword of the clause it was
    /// written as. Members of a flattened aggregate clause share it.
    pub fn ensure_claim_label(&self, index: usize) -> ClaimId {
        let clause = self
            .ensure_source_clauses
            .get(index)
            .copied()
            .unwrap_or(index);
        ClaimId::at_named(
            &self.name,
            self.ensures.get(index).and_then(EnsureClause::name),
            self.body.clauses.get(clause).and_then(Option::as_ref),
        )
    }

    /// The ensure `label` names, by [`Self::ensure_claim_label`]. A
    /// flattened aggregate clause's members share a label; this is the
    /// first of them.
    pub fn ensure_index_by_label(&self, label: &str) -> Option<usize> {
        (0..self.ensures.len()).find(|index| self.ensure_claim_label(*index).as_str() == label)
    }
}

impl TheoremExecution {
    /// The conclusion's `as` map, in the target contract's parameter order.
    pub fn target_instances(&self) -> &[(String, String)] {
        &self.target_instances
    }
}

impl ContractDefinition {
    /// Reads each ensured `p and q` as the two clauses `p` and `q`, which a
    /// refinement check decides one at a time.
    fn split_ensured_conjunctions(&mut self) {
        let block = &mut self.function_block;
        let mut sources = Vec::with_capacity(block.ensures.len());
        let mut ensures = Vec::with_capacity(block.ensures.len());
        for (index, clause) in std::mem::take(&mut block.ensures).into_iter().enumerate() {
            let source = block.ensure_source_clauses.get(index).copied();
            let mut pending = vec![clause];
            while let Some(mut clause) = pending.pop() {
                match clause.ensure {
                    Ensure::Proposition(SyntaxProposition::And(left, right))
                        if clause.condition.is_none() =>
                    {
                        clause.proof_goal = None;
                        clause.ensure = Ensure::Proposition(*right);
                        pending.push(clause.clone());
                        clause.ensure = Ensure::Proposition(*left);
                        pending.push(clause);
                    }
                    ensure => {
                        clause.ensure = ensure;
                        sources.push(source.unwrap_or(index));
                        ensures.push(clause);
                    }
                }
            }
        }
        block.ensures = ensures;
        block.ensure_source_clauses = sources;
    }

    fn from_block(function_block: FunctionBlock, value_parameters: Vec<String>) -> Self {
        // A named `owns` or `consumes` clause declares one of the contract's
        // resource handles. In declaration order they are the contract's
        // proof parameters, which an application binds by name. Named produced
        // slots also need typed identities in an execution-certificate proof;
        // call output patterns introduce their actual returned instances.
        let proof_parameters = function_block
            .requires()
            .iter()
            .filter_map(|requirement| match requirement {
                Requirement::Resource(parameter @ ResourceClause::Named { .. }) => {
                    Some(parameter.clone())
                }
                _ => None,
            })
            .chain(
                function_block
                    .ensures()
                    .iter()
                    .filter_map(|clause| match clause.ensure() {
                        Ensure::Resource(parameter @ ResourceClause::Named { .. })
                            if !clause.borrowed() =>
                        {
                            Some(parameter.clone())
                        }
                        _ => None,
                    }),
            )
            .collect::<Vec<_>>();
        Self {
            proof_parameters: (!proof_parameters.is_empty()).then_some(proof_parameters),
            value_parameters,
            function_block,
        }
    }

    pub fn proof_parameters(&self) -> Option<&[ResourceClause]> {
        self.proof_parameters.as_deref()
    }
    pub fn name(&self) -> &str {
        self.function_block.signature().name()
    }

    pub fn function_block(&self) -> &FunctionBlock {
        &self.function_block
    }

    pub(in crate::surface) fn function_block_mut(&mut self) -> &mut FunctionBlock {
        &mut self.function_block
    }

    /// The value parameters, `let amount: int32;`, in declaration order.
    pub fn value_parameters(&self) -> &[String] {
        &self.value_parameters
    }

    /// The parameters of the function type the contract applies to: the
    /// signature's, without the trailing value parameters.
    pub fn call_parameters(&self) -> &[FunctionParameter] {
        let parameters = self.function_block.signature().parameters();
        &parameters[..parameters.len() - self.value_parameters.len()]
    }

    pub fn function_pointer_type(&self) -> InterfaceType {
        use crate::languages::interface::{CallbackInterface, CallbackParameter};
        let signature = self.function_block.signature();
        CallbackInterface::new(
            signature.return_type(),
            self.call_parameters()
                .iter()
                .map(|p| CallbackParameter::new(p.interface_type(), p.pointee_is_constant()))
                .collect(),
            signature.return_pointee_is_constant(),
        )
        .pointer_type()
    }
}

impl FunctionBlock {
    /// Whether the block states `allocates(result, n)`.
    pub(in crate::surface) fn allocates_result(&self) -> bool {
        self.allocates_result
    }

    /// Where the parser read this block's clauses.
    pub(in crate::surface) fn parsed_body(&self) -> &parser::DeclarationBody {
        &self.body
    }

    pub fn signature(&self) -> &FunctionSignature {
        &self.signature
    }

    /// The number of trailing signature parameters that are contract value
    /// parameters rather than C parameters.
    pub(in crate::surface) fn witness_count(&self) -> usize {
        self.witness_count
    }

    /// Adds a crate trait method's interface to this implementation's
    /// contract: its `ensures`, which the implementation's proof establishes
    /// with its own, retaining the interface each came from, and its `requires`
    /// when the implementation writes none. A clause the implementation
    /// already states is not repeated. The interface's clauses are read with
    /// the implementation's names for its parameters.
    pub(in crate::surface) fn inherit_interface(
        &mut self,
        interface: &FunctionBlock,
        source: &str,
    ) -> Result<(), String> {
        let names = |block: &FunctionBlock| {
            block
                .signature
                .parameters()
                .iter()
                .map(|parameter| parameter.name().to_string())
                .collect::<Vec<_>>()
        };
        let (own, theirs) = (names(self), names(interface));
        if own.len() != theirs.len() {
            return Err(format!(
                "an implementation takes the parameters {source} does, ({})",
                theirs.join(", ")
            ));
        }
        let renames = theirs
            .iter()
            .zip(&own)
            .filter(|(from, to)| from != to)
            .map(|(from, to)| {
                (
                    from.clone(),
                    SyntaxTerm::ProgramExpression(crate::kernel::program_expression::variable(
                        to.clone(),
                    )),
                )
            })
            .collect::<BTreeMap<_, _>>();
        let renamed;
        let interface = if renames.is_empty() {
            interface
        } else {
            renamed = interface.renamed(&renames).map_err(|message| {
                format!(
                    "{source}'s clauses cannot be read with the implementation's parameter \
                     names: {message}"
                )
            })?;
            &renamed
        };
        if self.requires.is_empty() {
            self.requires = interface.requires.clone();
            self.requirement_source_clauses = interface.requirement_source_clauses.clone();
        }
        let written = self.ensures.len();
        for (index, clause) in interface.ensures.iter().enumerate() {
            if self.ensures[..written]
                .iter()
                .any(|own| own.ensure() == clause.ensure() && own.condition() == clause.condition())
            {
                continue;
            }
            let mut inherited = clause.clone();
            if inherited.refinement.is_none() {
                inherited.refinement =
                    Some(std::sync::Arc::new(RefinementClaimOrigin::Interface {
                        method: interface.signature.name().to_owned(),
                        name: inherited.name.take(),
                        position: interface
                            .body
                            .clauses
                            .get(interface.ensure_source_clause(index))
                            .cloned()
                            .flatten(),
                    }));
            }
            inherited.proof = SourceProof::Default;
            self.ensures.push(inherited);
        }
        Ok(())
    }

    fn on_override_receiver(
        &self,
        implementation: &Self,
        receiver: &str,
    ) -> Option<ContractDefinition> {
        let base = self.signature.parameters.first()?;
        let derived = implementation.signature.parameters.first()?;
        if base.name() != receiver
            || derived.name() != receiver
            || base.click_type == derived.click_type
        {
            return None;
        }
        let target = derived.click_type.interface_type()?;
        let base_type = base.click_type.interface_type()?.pointee()?;
        // A Rust trait's `&self` is opaque until the importer identifies its
        // implementation. Only that receiver may acquire the implementing
        // struct type. The interface still supplies the reference qualifiers.
        if receiver != "self" || base_type != InterfaceType::Opaque {
            base_type.struct_name()?;
        }
        target.pointee()?.struct_name()?;
        let mut contract = self.external_contract_as(implementation.signature.name());
        contract.signature.parameters[0].click_type = ClickType::Program(target);
        Some(ContractDefinition::from_block(contract, Vec::new()))
    }

    /// This interface, without its proof, as an external contract of `name`.
    pub(in crate::surface) fn external_contract_as(&self, name: &str) -> FunctionBlock {
        let mut alias = self.clone();
        alias.signature.name = name.to_string();
        alias.signature.c_source = None;
        alias.external = true;
        alias.grouped_proof = None;
        alias
    }

    /// This generic function's contract as its instance `name`, at the
    /// instance's parameter and result types: the clauses unchanged, since
    /// a clause of a generic contract reads its abstract values only by
    /// `==` and `!=`, which mean the same at every type. The instance is
    /// an external declaration: the generic function is verified once.
    pub(in crate::surface) fn generic_instance_alias(
        &self,
        name: &str,
        parameter_types: &[InterfaceType],
        return_type: InterfaceType,
    ) -> Result<FunctionBlock, String> {
        if parameter_types.len() != self.signature.parameters.len() {
            return Err(format!(
                "the instance `{name}` has {} parameters and its generic function {}",
                parameter_types.len(),
                self.signature.parameters.len()
            ));
        }
        let mut alias = self.external_contract_as(name);
        for (parameter, interface_type) in
            alias.signature.parameters.iter_mut().zip(parameter_types)
        {
            if matches!(
                parameter.click_type,
                ClickType::Program(InterfaceType::Parameter(_))
            ) {
                parameter.click_type = ClickType::Program(*interface_type);
            }
        }
        if matches!(alias.signature.return_type, InterfaceType::Parameter(_)) {
            alias.signature.return_type = return_type;
        }
        Ok(alias)
    }

    /// This contract's clauses with each parameter in `renames` read as the
    /// expression it maps to.
    fn renamed(&self, renames: &BTreeMap<String, SyntaxTerm>) -> Result<Self, String> {
        let mut renamed = self.clone();
        renamed.requires = self
            .requires
            .iter()
            .map(|requirement| {
                Ok(match requirement {
                    Requirement::Proposition(proposition) => Requirement::Proposition(
                        lowering::substitute_click_proposition(proposition, renames)?,
                    ),
                    Requirement::Resource(resource) => Requirement::Resource(
                        verification::substitute_resource_clause_for_summary(resource, renames)?,
                    ),
                    Requirement::LoadableSegment { segment } => Requirement::LoadableSegment {
                        segment: verification::substitute_contract_segment(
                            segment,
                            &renames.into(),
                        )?,
                    },
                })
            })
            .collect::<Result<_, String>>()?;
        for clause in &mut renamed.ensures {
            clause.ensure = match &clause.ensure {
                Ensure::Proposition(proposition) => Ensure::Proposition(
                    lowering::substitute_click_proposition(proposition, renames)?,
                ),
                Ensure::Resource(resource) => Ensure::Resource(
                    verification::substitute_resource_clause_for_summary(resource, renames)?,
                ),
            };
            if let Some(condition) = &clause.condition {
                clause.condition =
                    Some(lowering::substitute_click_proposition(condition, renames)?);
            }
        }
        Ok(renamed)
    }

    pub fn parameter_struct_casts(&self) -> &BTreeMap<String, String> {
        &self.parameter_struct_casts
    }

    pub(in crate::surface) fn parameter_field_places(
        &self,
    ) -> &BTreeMap<crate::kernel::BindingName, Vec<FieldPlace>> {
        &self.parameter_field_places
    }

    pub(in crate::surface) fn pointee_field_places(&self) -> &BTreeMap<String, Vec<FieldPlace>> {
        &self.pointee_field_places
    }

    pub fn is_external(&self) -> bool {
        self.external
    }

    pub(in crate::surface) fn named_string_literals(
        &self,
    ) -> &BTreeSet<crate::kernel::StringLiteralId> {
        &self.named_string_literals
    }

    pub fn requires(&self) -> &[Requirement] {
        &self.requires
    }

    /// The source position of each resource requirement, in order: the
    /// 1-based-ready index of the clause the author wrote among the resource
    /// clauses they wrote, and how many of those there are. A flattened
    /// aggregate's members share one position, so the kernel evaluator and
    /// the surface loadability check name the clause as it was written.
    pub fn resource_requirement_positions(&self) -> Vec<(usize, usize)> {
        source_positions(
            self.requires
                .iter()
                .enumerate()
                .filter(|(_, requirement)| matches!(requirement, Requirement::Resource(_)))
                .map(|(index, _)| self.requirement_source_clauses.get(index).copied()),
        )
    }

    /// Where requirement `index` was written: the first token of its clause.
    /// Members of a flattened aggregate clause share it.
    pub(in crate::surface) fn requirement_position(
        &self,
        index: usize,
    ) -> Option<&crate::source::SourcePosition> {
        let clause = self
            .requirement_source_clauses
            .get(index)
            .copied()
            .unwrap_or(index);
        self.body.requirement_clauses.get(clause)?.as_ref()
    }

    /// The written clause, counted among the function's `ensures`, `owns`
    /// and `produces` clauses, that ensure `index` came from. An aggregate
    /// resource clause is flattened into one ensure per member, so several
    /// ensures share the clause the author wrote and its one proof.
    pub fn ensure_source_clause(&self, index: usize) -> usize {
        self.ensure_source_clauses
            .get(index)
            .copied()
            .unwrap_or(index)
    }

    /// The claim of ensure `index`: the keyword of the clause it was
    /// written as, which members of a flattened aggregate clause share. A
    /// refinement clause is proved by the contract's grouped proof. An
    /// index past the ensures is the implicit body-safety claim of a
    /// contract without any.
    pub fn ensure_claim_label(&self, index: usize) -> ClaimId {
        let Some(clause) = self.ensures.get(index) else {
            return self.body_safety_claim_label();
        };
        if clause.refinement.is_some() {
            return self.contract_claim_label();
        }
        ClaimId::at_named(
            self.signature.name(),
            clause.name(),
            self.body
                .clauses
                .get(self.ensure_source_clause(index))
                .and_then(Option::as_ref),
        )
    }

    /// The claim of exceptional ensure `index`: its `exceptional` keyword.
    pub fn exceptional_ensure_claim_label(&self, index: usize) -> ClaimId {
        ClaimId::at_named(
            self.signature.name(),
            self.exceptional_ensures
                .get(index)
                .and_then(EnsureClause::name),
            self.body
                .exceptional_clauses
                .get(index)
                .and_then(Option::as_ref),
        )
    }

    /// The claim of the block's grouped proof: its `by`, or the brace that
    /// closes the clauses when refinement clauses are proved without one.
    pub fn contract_claim_label(&self) -> ClaimId {
        ClaimId::at(
            self.signature.name(),
            self.body
                .grouped_proof
                .as_ref()
                .or(self.body.close.as_ref()),
        )
    }

    /// The claim that the body is safe, proved when the contract states no
    /// claim: the function's name.
    pub fn body_safety_claim_label(&self) -> ClaimId {
        ClaimId::at(self.signature.name(), self.body.name.as_ref())
    }

    /// The label of `claim`.
    pub(in crate::surface) fn claim_label(&self, claim: expansion::ContractProofClaim) -> ClaimId {
        match claim {
            expansion::ContractProofClaim::Ensure(index) => self.ensure_claim_label(index),
            expansion::ContractProofClaim::ExceptionalEnsure(index) => {
                self.exceptional_ensure_claim_label(index)
            }
            expansion::ContractProofClaim::Grouped => self.contract_claim_label(),
        }
    }

    /// The claim `label` names, by [`Self::claim_label`]: the grouped proof
    /// when the block has one, then the first ensure or exceptional ensure
    /// with that label. A flattened aggregate clause's members share their
    /// clause's label; this selects the first, whose source proof they share.
    pub(in crate::surface) fn claim_by_label(
        &self,
        label: &str,
    ) -> Option<expansion::ContractProofClaim> {
        if label == self.contract_claim_label().as_str() && self.covering_proof().is_some() {
            return Some(expansion::ContractProofClaim::Grouped);
        }
        (0..self.ensures.len())
            .find(|index| self.ensure_claim_label(*index).as_str() == label)
            .map(expansion::ContractProofClaim::Ensure)
            .or_else(|| {
                (0..self.exceptional_ensures.len())
                    .find(|index| self.exceptional_ensure_claim_label(*index).as_str() == label)
                    .map(expansion::ContractProofClaim::ExceptionalEnsure)
            })
    }

    /// As [`Self::resource_requirement_positions`], for the resource
    /// `ensures` clauses.
    pub fn resource_ensure_positions(&self) -> Vec<(usize, usize)> {
        source_positions(
            self.ensures
                .iter()
                .enumerate()
                .filter(|(_, ensure)| matches!(ensure.ensure(), Ensure::Resource(_)))
                .map(|(index, _)| self.ensure_source_clauses.get(index).copied()),
        )
    }

    pub fn decreases(&self) -> Option<&FunctionDecrease> {
        self.decreases.as_ref()
    }

    pub fn recursion_peers(&self) -> &[String] {
        &self.recursion_peers
    }

    pub fn structural_clauses(&self) -> &StructuralClauses {
        &self.structural_clauses
    }

    pub fn constructs(&self) -> &[ResourceClause] {
        &self.constructs
    }

    pub fn ensures(&self) -> &[EnsureClause] {
        &self.ensures
    }

    pub fn exceptional_ensures(&self) -> &[EnsureClause] {
        &self.exceptional_ensures
    }

    /// Whether this block is a user-defined tactic's contract.
    pub(in crate::surface) fn is_tactic_procedure(&self) -> bool {
        self.tactic_procedure
    }

    /// The written grouped proof after the contract block, if any.
    pub fn grouped_proof(&self) -> Option<&SourceProof> {
        self.grouped_proof.as_deref()
    }

    /// The one proof of every claim without its own `by`: the written
    /// grouped proof, or the implicit tail when two or more claims omit theirs. Each
    /// claim with its own `by` keeps that proof. A single claim without one
    /// keeps its per-claim default, which is the same proof over the same
    /// single execution.
    pub fn covering_proof(&self) -> Option<&SourceProof> {
        static IMPLICIT_SOLVE: SourceProof = SourceProof::Tactic(SmartTactic::ImplicitTail);
        if let Some(proof) = &self.grouped_proof {
            return Some(proof);
        }
        (!self.external && !self.tactic_procedure && self.claims_need_covering_proof())
            .then_some(&IMPLICIT_SOLVE)
    }

    /// Whether `claim_proof`, a claim's own `by` clause, leaves that claim to
    /// the covering proof.
    pub fn covers_claim_proof(&self, claim_proof: &SourceProof) -> bool {
        matches!(claim_proof, SourceProof::Default) && self.covering_proof().is_some()
    }

    fn claims_need_covering_proof(&self) -> bool {
        let mut has_omitted_proof = false;
        for clause in self.ensures.iter().chain(&self.exceptional_ensures) {
            if clause.refinement.is_some() {
                return true;
            }
            if matches!(clause.proof, SourceProof::Default) {
                if has_omitted_proof {
                    return true;
                }
                has_omitted_proof = true;
            }
        }
        false
    }

    fn with_frontier_loop_clause(&self, clause: &StructuralClause, loop_index: usize) -> Self {
        self.with_bound_frontier_loop_clauses(&[clause.bound_to_loop(loop_index)])
    }

    /// Install the current complete clause for each C loop identity. An outer
    /// proof can register nested clauses before execution reaches their own
    /// frontiers; binding them there replaces that earlier view, including its
    /// proof-local scope. Repeated invariant spellings inside a clause remain
    /// separate declarations.
    fn with_bound_frontier_loop_clauses(&self, clauses: &[StructuralClause]) -> Self {
        let mut function = self.clone();
        for clause in clauses {
            function.structural_clauses.bind(clause.clone());
        }
        function
    }

    /// Check this block's structural clauses with `check` against
    /// `loop_count`, skipping those an earlier check of this list already
    /// passed ([`StructuralClauses::validate`]).
    pub(in crate::surface) fn validate_structural_clauses<E>(
        &mut self,
        loop_count: usize,
        check: impl FnMut(&StructuralClause) -> Result<(), E>,
    ) -> Result<(), E> {
        self.structural_clauses.validate(loop_count, check)
    }

    /// This block with every structural clause resolved through its own
    /// scope, for lowering. A block whose clauses carry no scope is borrowed
    /// as it is.
    pub(in crate::surface) fn with_resolved_structural_clauses(
        &self,
    ) -> Result<std::borrow::Cow<'_, Self>, String> {
        if !self.structural_clauses.any_scoped() {
            return Ok(std::borrow::Cow::Borrowed(self));
        }
        let mut function = self.clone();
        function.structural_clauses = self
            .structural_clauses
            .iter()
            .map(StructuralClause::resolved)
            .collect::<Result<Vec<_>, String>>()?
            .into();
        Ok(std::borrow::Cow::Owned(function))
    }
}

impl FunctionSignature {
    fn matches_c_definition(
        &self,
        source_path: &str,
        function: &crate::languages::interface::ImportedFunction,
    ) -> bool {
        let name = if let Some(source) = &self.c_source {
            if source != source_path {
                return false;
            }
            self.name
                .rsplit_once("::")
                .map_or(self.name.as_str(), |(_, name)| name)
        } else {
            &self.name
        };
        name == function.source_name()
    }

    pub(crate) fn uses_rust_syntax(&self) -> bool {
        self.rust_spelling.rust
    }

    /// The iterator each loop of this Rust function advances, by loop index.
    pub(crate) fn rust_loop_iterators(
        &self,
    ) -> &std::sync::Arc<[Option<crate::languages::interface::RustLoopIterator>]> {
        &self.rust_spelling.loop_iterators
    }

    /// An allocating contract for a Rust type owning its cell returns
    /// an object of the cell type. The source type carries this guarantee
    /// even when its direct part is represented by a pointer.
    pub(in crate::surface) fn allocated_object_class(
        &self,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        self.rust_declared_values()
            .get("result")?
            .owns_its_cell()
            .then(|| self.return_type().pointer_object_class())
            .flatten()
    }

    /// The Rust type a signature written in Rust syntax declares for each
    /// parameter and `result`.
    pub(in crate::surface) fn rust_declared_values(
        &self,
    ) -> &std::sync::Arc<BTreeMap<String, parser::DeclaredRustType>> {
        &self.rust_spelling.declared_values
    }

    pub(crate) fn with_rust_loop_iterators(
        mut self,
        iterators: &[Option<crate::languages::interface::RustLoopIterator>],
    ) -> Self {
        self.rust_spelling.loop_iterators = std::sync::Arc::from(iterators);
        self
    }

    pub fn returns_reference(&self) -> bool {
        self.return_reference
    }

    pub fn return_pointee_is_constant(&self) -> bool {
        self.return_pointee_constant
    }

    pub fn return_type(&self) -> InterfaceType {
        self.return_type
    }

    pub(crate) fn return_click_type(&self) -> ClickType {
        ClickType::Program(self.return_type)
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn parameters(&self) -> &[FunctionParameter] {
        &self.parameters
    }

    pub fn exceptional_type(&self) -> Option<InterfaceType> {
        self.exceptional_type
    }

    /// Whether the signature declares `diverges`.
    pub fn diverges(&self) -> bool {
        self.diverges
    }

    /// Whether a parameter or the result is a value of an abstract type.
    /// Whether the signature mentions an abstract type parameter, `T` or
    /// `Option<T>`. An enum's carrier, `Option<u32>`'s, is concrete.
    pub fn has_abstract_types(&self) -> bool {
        fn abstract_type(name: crate::kernel::TypeParameterName) -> bool {
            let ty = name.algebraic_type();
            ty.is_rigid() || ty.arguments().iter().any(abstract_value_type)
        }
        fn abstract_value_type(ty: &crate::kernel::AlgebraicValueType) -> bool {
            use crate::kernel::AlgebraicValueType as V;
            match ty {
                V::Parameter(_) => true,
                V::Program(crate::kernel::ProgramType::Parameter(name)) => abstract_type(*name),
                V::Application(app) => app.arguments().iter().any(abstract_value_type),
                _ => false,
            }
        }
        let is_abstract =
            |ty: InterfaceType| matches!(ty, InterfaceType::Parameter(name) if abstract_type(name));
        is_abstract(self.return_type)
            || self
                .parameters
                .iter()
                .any(|parameter| is_abstract(parameter.interface_type()))
    }
}

impl FunctionParameter {
    /// A Rust `fn`'s slice parameter, `bytes: &[u8]`: one value of the
    /// slice type `slice_type` (`design/rust-slice-values.md`, step 3b).
    fn rust_slice(name: String, slice_type: InterfaceType, pointee_constant: bool) -> Self {
        Self {
            click_type: ClickType::Program(slice_type),
            name,
            constant: false,
            pointee_constant,
            reference: false,
        }
    }

    pub fn binding_name(&self) -> crate::kernel::BindingName {
        if self.reference {
            crate::kernel::BindingName::reference_carrier(self.name.as_str())
        } else {
            self.name.clone().into()
        }
    }

    pub fn interface_type(&self) -> InterfaceType {
        match &self.click_type {
            ClickType::Resource => panic!("a Resource parameter has no C type"),
            ClickType::Parameter(_) => {
                panic!("a generic Click parameter has no concrete C type")
            }
            ClickType::Program(interface_type) => *interface_type,
            ClickType::Integer => panic!("a mathematical Integer parameter has no C type"),
            ClickType::Proposition | ClickType::Function { .. } => {
                panic!("a specification function has no C type")
            }
            ClickType::Algebraic(_) => {
                panic!("an algebraic Click parameter has no C type")
            }
        }
    }

    pub fn click_type(&self) -> &ClickType {
        &self.click_type
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn struct_name(&self) -> Option<&str> {
        self.click_type
            .interface_type()
            .and_then(|ty| ty.base_type().struct_name())
    }

    pub fn function_pointer_signature(
        &self,
    ) -> Option<&crate::languages::interface::CallbackInterface> {
        self.click_type.interface_type()?.callback()
    }

    pub fn is_constant(&self) -> bool {
        self.constant
    }

    pub fn pointee_is_constant(&self) -> bool {
        self.pointee_constant
    }

    pub fn is_reference(&self) -> bool {
        self.reference
    }
}

impl Requirement {
    fn proposition(&self) -> Option<&SyntaxProposition> {
        match self {
            Self::Proposition(proposition) => Some(proposition),
            _ => None,
        }
    }

    /// The proposition a pure theorem's `requires` clause states.
    ///
    /// A theorem has no resource context: nothing is lent to it, nothing is
    /// consumed, and applying it separates nothing. What a range clause can
    /// still say there is the one thing a range says without an owner —
    /// that reads of it are defined — so `views v[lo..hi];` in a theorem is a
    /// hypothesis, and it is the same hypothesis `loadable(v[lo..hi])` states.
    /// Both spellings lower through this one normalization, so a theorem
    /// cannot mean two things by the same range, and the bare `loadable`
    /// requirement form works in a theorem for the same reason.
    ///
    /// `owns`, `consumes` and `produces` have no reading here at all, and
    /// stay refused where this returns `None`.
    pub(crate) fn theorem_proposition(&self) -> Option<SyntaxProposition> {
        match self {
            Self::Proposition(proposition) => {
                Some(clone_click_proposition_iteratively(proposition))
            }
            Self::LoadableSegment { segment } => Some(SyntaxProposition::Loadable {
                segment: segment.clone(),
            }),
            Self::Resource(resource) => theorem_resource_proposition(resource),
        }
    }
}

/// The readability hypothesis a theorem's resource clause states, if it states
/// one. Only a viewed memory range does: a view grants no write authority and
/// no separation, so the whole of what it claims in a pure scope is that its
/// bytes are loadable. An aggregate `views` clause names several ranges at
/// once and claims that of each of them.
fn theorem_resource_proposition(resource: &ResourceClause) -> Option<SyntaxProposition> {
    match resource {
        ResourceClause::ViewMemory(segment) => Some(SyntaxProposition::Loadable {
            segment: segment.clone(),
        }),
        ResourceClause::MemoryAggregate {
            access: ResourceAccessMode::View,
            segments,
        } => segments
            .iter()
            .map(|segment| SyntaxProposition::Loadable {
                segment: segment.clone(),
            })
            .reduce(|left, right| SyntaxProposition::And(Box::new(left), Box::new(right))),
        _ => None,
    }
}

fn requirement_contains_resource(requirement: &Requirement) -> bool {
    matches!(requirement, Requirement::Resource(_))
}

fn parameter_is_click_array_ref(parameter: &FunctionParameter) -> bool {
    parameter
        .click_type()
        .interface_type()
        .is_some_and(|interface_type| interface_type.subscript_type().is_some())
}

fn parameter_carries_click_memory_state(parameter: &FunctionParameter) -> bool {
    parameter_is_click_array_ref(parameter)
        || parameter
            .click_type()
            .interface_type()
            .is_some_and(InterfaceType::is_slice_pointer)
}

impl EnsureClause {
    pub fn name(&self) -> Option<&str> {
        self.name.as_deref()
    }

    /// Whether this resource ensure returns a borrowed resource, evaluated at
    /// the function's entry state rather than its exit.
    pub fn borrowed(&self) -> bool {
        self.borrowed
    }

    /// The pre-state guard of a conditional resource ensure, if any.
    pub fn condition(&self) -> Option<&SyntaxProposition> {
        self.condition.as_ref()
    }

    pub fn ensure(&self) -> &Ensure {
        &self.ensure
    }

    /// The proposition its proof reads, with value aliases named
    /// (`EnsureClause::proof_goal`).
    pub fn proof_goal(&self) -> Option<&SyntaxProposition> {
        self.proof_goal.as_ref()
    }

    pub fn proof(&self) -> &SourceProof {
        &self.proof
    }
}

impl StructuralClause {
    pub fn region(&self) -> &CodeRegion {
        &self.region
    }

    pub fn label(&self) -> Option<&str> {
        self.label.as_deref()
    }

    pub fn decreases(&self) -> Option<&TerminationMeasure> {
        self.decreases.as_ref()
    }

    /// Whether the loop head declares `diverges`.
    pub fn diverges(&self) -> bool {
        self.diverges
    }

    pub fn items(&self) -> &[StructuralItem] {
        &self.items
    }

    /// Whether an invariant or the `decreases` measure reads a value at this
    /// loop's own entry.
    fn reads_own_entry(&self) -> bool {
        let own = |selector: &ProgramPointSelector| {
            let ProgramPointSelector::ProgramPoint(point) = selector;
            point.kind == ProgramPointKind::Entry
                && match (&point.region, &self.region) {
                    (CodeRegionRef::Loop(index), CodeRegion::Loop(own)) => index == own,
                    (CodeRegionRef::Label(label), _) => self.label.as_ref() == Some(label),
                    _ => false,
                }
        };
        self.items
            .iter()
            .any(|item| validation::proposition_contains_at_expression_where(&own, &item.claim))
            || self.decreases.as_ref().is_some_and(|measure| {
                measure
                    .components()
                    .iter()
                    .any(|component| validation::contains_at_expression_where(&own, component))
            })
    }

    /// The region's declared resource clauses, in source order.
    pub fn resources(&self) -> &[ResourceClause] {
        &self.resources
    }

    pub fn initialize_proof(&self) -> Option<&SourceProof> {
        self.initialize_proof.as_ref()
    }

    pub fn preserve_proof(&self) -> Option<&SourceProof> {
        self.preserve_proof.as_ref()
    }

    pub fn otherwise_proof(&self) -> Option<&SourceProof> {
        self.otherwise_proof.as_ref()
    }

    pub(in crate::surface) fn bound_to_loop(&self, loop_index: usize) -> Self {
        let mut bound = self.clone();
        bound.region = CodeRegion::Loop(loop_index);
        bound
    }

    /// This clause tagged with the proof locals it was written under.
    pub(in crate::surface) fn with_scope(&self, scope: impl Into<BinderMap<SyntaxTerm>>) -> Self {
        let mut clause = self.clone();
        clause.scope = scope.into();
        clause
    }

    /// This clause with its own scope resolved into its written terms, for
    /// lowering. The result carries no scope.
    pub(in crate::surface) fn resolved(&self) -> Result<Self, String> {
        if self.scope.is_empty() {
            return Ok(self.clone());
        }
        let mut clause = self.with_substituted_bindings(&self.scope)?;
        clause.scope = BinderMap::new();
        Ok(clause)
    }

    /// This clause with the proof locals it names resolved: invariants,
    /// declared-resource arguments, and the `decreases` measure may spell a
    /// proof `match` arm's bindings or a `let { ... } = unfold(...)` name, which are in
    /// scope for a loop written inside that arm exactly as for a `have` goal
    /// there. SymbolicMemory segments are left as written; they name C places.
    pub(in crate::surface) fn with_substituted_bindings(
        &self,
        substitutions: &BinderMap<SyntaxTerm>,
    ) -> Result<Self, String> {
        let mut clause = self.clone();
        clause.items = self
            .items
            .iter()
            .map(|item| {
                let claim = crate::surface::lowering::substitute_click_proposition(
                    &item.claim,
                    substitutions,
                )?;
                Ok(StructuralItem {
                    claim,
                    name: item.name.clone(),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        clause.resources = self
            .resources
            .iter()
            .map(|resource| substitute_resource_clause_bindings(resource, substitutions))
            .collect::<Result<Vec<_>, String>>()?;
        clause.decreases = match &self.decreases {
            Some(measure) => {
                let mut components = Vec::with_capacity(measure.components.len());
                let mut written = Vec::with_capacity(measure.components.len());
                for (index, component) in measure.components.iter().enumerate() {
                    components.push(crate::surface::lowering::substitute_contract_expression(
                        component,
                        substitutions,
                    )?);
                    // Only a component that names a proof local changes
                    // meaning; substitution may otherwise re-spell a C
                    // fragment without changing what it reads.
                    let names_scope =
                        crate::surface::lowering::contract_expression_referenced_names(component)
                            .iter()
                            .any(|name| substitutions.contains_key(name));
                    written.push(
                        measure
                            .written
                            .as_ref()
                            .and_then(|previous| previous[index].clone())
                            .or_else(|| names_scope.then(|| component.clone())),
                    );
                }
                let written = written.iter().any(Option::is_some).then_some(written);
                Some(TerminationMeasure {
                    components,
                    written,
                })
            }
            None => None,
        };
        Ok(clause)
    }
}

/// Resolves proof-local names in the argument positions of a resource
/// clause. Only declared-resource arguments and quantities are written
/// terms; memory segments name C places and are left as written.
fn substitute_resource_clause_bindings(
    resource: &ResourceClause,
    substitutions: &BinderMap<SyntaxTerm>,
) -> Result<ResourceClause, String> {
    Ok(match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => ResourceClause::Conditional {
            condition: crate::surface::lowering::substitute_click_proposition(
                condition,
                substitutions,
            )?,
            resource: Box::new(substitute_resource_clause_bindings(
                resource,
                substitutions,
            )?),
        },
        ResourceClause::Named { binding, resource } => ResourceClause::Named {
            binding: binding.clone(),
            resource: Box::new(substitute_resource_clause_bindings(
                resource,
                substitutions,
            )?),
        },
        ResourceClause::Quantified { quantity, resource } => ResourceClause::Quantified {
            quantity: crate::surface::lowering::substitute_contract_expression(
                quantity,
                substitutions,
            )?,
            resource: Box::new(substitute_resource_clause_bindings(
                resource,
                substitutions,
            )?),
        },
        ResourceClause::Declared {
            type_schema,
            resource_type_arguments,
            resource_arguments,
            access,
            kind,
            name,
            arguments,
            parameter_types,
        } => ResourceClause::Declared {
            type_schema: type_schema.clone(),
            resource_type_arguments: resource_type_arguments
                .iter()
                .map(|resource| substitute_resource_clause_bindings(resource, substitutions))
                .collect::<Result<_, _>>()?,
            resource_arguments: resource_arguments.clone(),
            access: *access,
            kind: *kind,
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| {
                    crate::surface::lowering::substitute_contract_expression(
                        argument,
                        substitutions,
                    )
                })
                .collect::<Result<Vec<_>, String>>()?,
            parameter_types: parameter_types.clone(),
        },
        ResourceClause::ViewMemory(_)
        | ResourceClause::OwnMemory(_)
        | ResourceClause::MemoryAggregate { .. } => resource.clone(),
        ResourceClause::Iterated(clause) => ResourceClause::Iterated(Box::new(
            crate::surface::lowering::substitute_iterated_clause(
                clause,
                &crate::surface::lowering::ContractSubstitutions::from(substitutions),
            )?,
        )),
    })
}

impl StructuralItem {
    /// How a diagnostic names this invariant: by its label when it has one,
    /// by its position in the loop header otherwise.
    pub(crate) fn title(&self, index: usize) -> String {
        match &self.name {
            Some(name) => format!("invariant `{name}`"),
            None => format!("invariant {index}"),
        }
    }

    pub fn proposition(&self) -> &SyntaxProposition {
        &self.claim
    }
}

impl SourceProof {
    pub fn uses_implicit_tail(&self) -> bool {
        matches!(
            self,
            Self::Default | Self::Tactic(SmartTactic::ImplicitTail)
        )
    }

    pub fn tactics(&self) -> Option<&[ProofTactic]> {
        match self {
            Self::Default => None,
            Self::Tactic(_) => None,
            Self::Script(tactics) => Some(tactics),
        }
    }

    pub(crate) fn collect_termination_loop_clauses<'a>(
        &'a self,
        clauses: &mut Vec<&'a StructuralClause>,
    ) {
        let Self::Script(tactics) = self else {
            return;
        };
        for tactic in tactics {
            tactic.collect_termination_loop_clauses(clauses);
        }
    }
}

impl ProofTactic {
    pub(crate) fn collect_termination_loop_clauses<'a>(
        &'a self,
        clauses: &mut Vec<&'a StructuralClause>,
    ) {
        if let Self::Loop(clause) = self {
            clauses.push(clause);
        }
        for child in self.children() {
            let (TacticChild::Continuing(proof) | TacticChild::Obligation(proof)) = child;
            for tactic in proof.tactics().unwrap_or_default() {
                tactic.collect_termination_loop_clauses(clauses);
            }
        }
    }
}

impl VerifiedProgramTheorem {
    /// The concrete C implementation assumptions used by this verifier.
    /// Results are not claims of portability to other target profiles.
    pub fn target(&self) -> crate::languages::c::target::CTarget {
        self.target
    }

    pub fn proof_kind(&self) -> ProofKind {
        self.proof_kind
    }

    pub fn proof_tactics(&self) -> Option<&[ProofTactic]> {
        self.proof_tactics.as_deref()
    }

    pub fn expanded_proof_tactics(&self) -> Option<Vec<ProofTactic>> {
        self.expanded_proof
            .as_ref()
            .map(ProofCertificate::to_proof_tactics)
    }

    pub fn expansion_blocker(&self) -> Option<&str> {
        self.expansion_blocker.as_deref()
    }

    pub fn expanded_proof_certificate(&self) -> Result<ProofCertificate, ClickError> {
        self.expanded_proof.clone().ok_or_else(|| {
            ClickError::new(format!(
                "proof expansion is unavailable for `{}`: {}",
                self.function_block.signature().name(),
                self.expansion_blocker
                    .as_deref()
                    .unwrap_or("verification did not record a surface expansion")
            ))
        })
    }

    /// Spells this theorem's step results by its function's source layout
    /// while alive, as checking did.
    pub(in crate::surface) fn step_result_spelling_scope(
        &self,
    ) -> Option<diagnostics::StepResultSpellingScope> {
        self.source_layout
            .0
            .as_ref()
            .map(diagnostics::StepResultSpellingScope::enter)
    }

    pub fn expanded_proof_source(&self) -> Result<String, ClickError> {
        let _contract_value_parameters = self.contract_value_parameter_scope();
        let _spelling = self.step_result_spelling_scope();
        let _reference_result_source = diagnostics::ReferenceResultSourceScope::enter(
            self.function_block.signature().returns_reference(),
        );
        let _reference_carriers = diagnostics::ParameterPlaceScope::enter(&self.function_block);
        Ok(format_proof_certificate(
            &self.expanded_proof_certificate()?,
        ))
    }

    fn contract_value_parameter_scope(&self) -> Option<printing::ContractValueParameterScope> {
        self.entry_context
            .as_ref()?
            .contract_value_parameters
            .as_ref()
            .map(printing::ContractValueParameterScope::enter)
    }

    pub fn ensure_clause(&self) -> Option<&EnsureClause> {
        match &self.claim {
            VerifiedClaim::Ensure { clause, .. }
            | VerifiedClaim::ExceptionalEnsure { clause, .. } => Some(clause),
        }
    }
}

impl VerifiedPureTheorem {
    pub fn proof_tactics(&self) -> Option<Vec<ProofTactic>> {
        self.proof_certificate()
            .ok()
            .map(|proof| proof.to_proof_tactics())
    }

    pub fn proof_certificate(&self) -> Result<ProofCertificate, ClickError> {
        if let Some(TheoremProofCompletion::Proposition(completion)) = &self.checked_completion
            && completion.proposition() != &self.conclusion
        {
            return Err(ClickError::new(
                "theorem presentation does not match its retained completion",
            ));
        }
        self.proof.clone().ok_or_else(|| {
            ClickError::new(format!(
                "pure theorem `{}` ensure {} has no surface certificate",
                self.theorem_definition.name(),
                self.ensure_index
            ))
        })
    }

    pub fn expanded_proof_source(&self) -> Result<String, ClickError> {
        let _contract_value_parameters = self
            .contract_value_parameters
            .as_ref()
            .map(printing::ContractValueParameterScope::enter);
        Ok(format_proof_certificate(&self.proof_certificate()?))
    }
}

/// The reason with its proof context taken out, and the context lines the
/// command line shows.
///
/// A refusal's whole-context `proof context:` section is dropped with
/// everything after it, as it always was: it lists the entire ambient context
/// in kernel spellings. An unclosed goal's section
/// ([`diagnostics::GOAL_PROOF_CONTEXT_HEADER`]) lists only the path's case
/// and the facts bearing on the goal, so its non-empty lists are shown. What follows the lists is
/// the enclosing failure's own premise and search report, which the full
/// report and `--trace-proof` carry; it is dropped here as before.
fn split_proof_context(reason: &str) -> (&str, Vec<&str>) {
    let whole = reason.find("\nproof context:");
    let goal_header = format!("\n{}", diagnostics::GOAL_PROOF_CONTEXT_HEADER);
    let goal = reason.find(&goal_header);
    match (whole, goal) {
        (Some(whole), goal) if goal.is_none_or(|goal| whole < goal) => {
            (&reason[..whole], Vec::new())
        }
        (_, Some(goal)) => {
            let lists = reason[goal + goal_header.len()..]
                .lines()
                .map(str::trim)
                .skip_while(|line| line.is_empty())
                .take_while(|line| {
                    line.starts_with("case: ")
                        || line.starts_with("pure facts: ")
                        || line.starts_with("resource facts: ")
                })
                .filter(|line| !line.ends_with(": []"))
                .collect();
            (&reason[..goal], lists)
        }
        _ => (reason, Vec::new()),
    }
}

/// The lines of a concise report's reason, each with whether it is nested
/// under the line before it. A `label: detail` line prints its label and its
/// detail on two lines, as the headline's `context: detail` chain does. Two
/// kinds of line are already laid out and stay whole: an entry the reason
/// indents under a list heading (`address: ...; width: ...` fields), and a
/// legend definition (`state#3 = loop effect: may write
/// ...`), whose colon belongs to the definition. Splitting those at every
/// colon scattered one entry over several lines.
fn concise_reason_lines(reason: &str) -> Vec<(bool, &str)> {
    let mut lines = reason.lines();
    let mut result = Vec::new();
    let segments = |line| {
        concise_error_segments(line)
            .into_iter()
            .map(|segment| (false, segment))
            .collect::<Vec<_>>()
    };
    if let Some(headline) = lines.next() {
        result.extend(segments(headline));
    }
    for line in lines {
        let nested = line.starts_with("   ");
        let trimmed = line.trim();
        let definition = trimmed
            .find(" = ")
            .is_some_and(|equals| trimmed.find(": ").is_none_or(|colon| equals < colon));
        if nested || definition {
            result.push((nested, trimmed));
        } else {
            result.extend(segments(trimmed));
        }
    }
    result.retain(|(_, line)| !line.is_empty());
    result
}

/// Split only diagnostic context separators, not colons in Click binders,
/// quoted source, or nested expressions.
fn concise_error_segments(reason: &str) -> Vec<&str> {
    let mut segments = Vec::new();
    let mut start = 0;
    let mut depths = [0_usize; 3];
    let mut quote = None;
    let mut escaped = false;
    for (index, character) in reason.char_indices() {
        if let Some(delimiter) = quote {
            if escaped {
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character == delimiter {
                quote = None;
            }
            continue;
        }
        match character {
            '`' | '"' => quote = Some(character),
            '\'' if !reason[..index]
                .chars()
                .next_back()
                .is_some_and(char::is_alphanumeric) =>
            {
                quote = Some(character);
            }
            '(' => depths[0] += 1,
            ')' => depths[0] = depths[0].saturating_sub(1),
            '[' => depths[1] += 1,
            ']' => depths[1] = depths[1].saturating_sub(1),
            '{' => depths[2] += 1,
            '}' => depths[2] = depths[2].saturating_sub(1),
            ':' if depths == [0; 3] && reason[index + 1..].starts_with(' ') => {
                segments.push(reason[start..index].trim());
                start = index + 2;
            }
            _ => {}
        }
    }
    segments.push(reason[start..].trim());
    segments
}

impl std::fmt::Display for ClickError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.message())
    }
}

impl ClickError {
    fn reported_kind(message: &str) -> ClickErrorKind {
        // A few kernel checker interfaces still return strings. They already
        // mark their own invariant failures explicitly; retain that signal
        // until those interfaces return a typed internal error.
        if message.starts_with("internal error") || message.contains(": internal error") {
            ClickErrorKind::Internal
        } else {
            ClickErrorKind::Proof
        }
    }

    /// A summary is one error's own statement. A rendered diagnostic (the
    /// stage, location, premises and search candidates `message()` appends)
    /// is not part of one: an error built from another error's rendered text
    /// would report that whole block as its summary. Wrap an error with
    /// `with_context`, or quote its `raw_summary()`, instead. A summary that
    /// arrives with a rendered block anyway keeps only the text before it.
    fn summary_without_rendered_diagnostic(mut summary: String) -> String {
        const RENDERED_SECTIONS: [&str; 2] = ["\n  stage: ", "\n  search candidates:"];
        let rendered = RENDERED_SECTIONS
            .iter()
            .filter_map(|section| summary.find(section))
            .min();
        debug_assert!(
            rendered.is_none(),
            "an error summary contains another error's rendered diagnostic: {summary}"
        );
        if let Some(rendered) = rendered {
            summary.truncate(rendered);
        }
        summary
    }

    fn new(message: impl Into<String>) -> Self {
        let message = Self::summary_without_rendered_diagnostic(message.into());
        let stop = instrumentation::exceeded_verification_stop();
        let message = match &stop {
            // Deliberate limit diagnostics already include the active context
            // and often add useful target/premise detail. Preserve those;
            // replace only an unrelated semantic error constructed from a
            // conservative false/none after the limit fired.
            Some((_, context)) if !message.contains(context) => {
                format!("verification budget exhausted inside {context}")
            }
            _ => message,
        };
        let kind = Self::reported_kind(&message);
        Self {
            message: diagnostics::bound_error_message(message),
            rendered: std::sync::OnceLock::new(),
            kind,
            failed_tactic: None,
            proof_refusal: None,
            verification_stop: stop.map(|(kind, _)| kind),
            diagnostic: None,
            search_failures: None,
            unresolved_requirement: None,
            report_detail: ReportDetail::capture(),
            report_context: None,
        }
    }

    pub(crate) fn with_diagnostic(
        summary: impl Into<String>,
        mut diagnostic: proof_diagnostics::ProofFailureDiagnostic,
    ) -> Self {
        let summary = Self::summary_without_rendered_diagnostic(summary.into());
        diagnostic.reason = Self::summary_without_rendered_diagnostic(diagnostic.reason);
        let stop = instrumentation::exceeded_verification_stop();
        let summary = match &stop {
            Some((_, context)) if !summary.contains(context) => {
                format!("verification budget exhausted inside {context}")
            }
            _ => summary,
        };
        let kind = Self::reported_kind(&summary);
        Self {
            message: diagnostics::bound_error_message(summary),
            rendered: std::sync::OnceLock::new(),
            kind,
            failed_tactic: None,
            proof_refusal: None,
            verification_stop: stop.map(|(kind, _)| kind),
            diagnostic: Some(std::sync::Arc::new(diagnostic)),
            search_failures: None,
            unresolved_requirement: None,
            report_detail: ReportDetail::capture(),
            report_context: None,
        }
    }

    pub(crate) fn with_diagnostic_if_missing(
        mut self,
        diagnostic: proof_diagnostics::ProofFailureDiagnostic,
    ) -> Self {
        if self.diagnostic.is_none() {
            self.diagnostic = Some(std::sync::Arc::new(diagnostic));
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    /// Reports a verification stop at the step whose search it left:
    /// `diagnostic` names that step and its held goal. The diagnostic the
    /// stop carried, a search candidate's, is kept as a search failure, and
    /// the candidate's tactic is no longer reported as the failed one.
    pub(crate) fn with_stop_reported_at_step(
        mut self,
        diagnostic: proof_diagnostics::ProofFailureDiagnostic,
    ) -> Self {
        if let Some(candidate) = self.diagnostic.replace(std::sync::Arc::new(diagnostic)) {
            let strategy = match self.failed_tactic {
                Some(tactic) => format!("checked candidate ({tactic})"),
                None => "checked candidate".to_owned(),
            };
            let mut failures = self.search_failures.as_deref().cloned().unwrap_or_default();
            failures.push(proof_diagnostics::ProofSearchFailure {
                strategy,
                reason: candidate.reason.clone(),
                kind: "Stopped".to_owned(),
                diagnostic: Some(candidate),
                premise_excerpt: None,
            });
            self.search_failures = Some(std::sync::Arc::new(failures));
        }
        self.failed_tactic = None;
        self.rendered = std::sync::OnceLock::new();
        self
    }

    pub fn message(&self) -> &str {
        if let Some(diagnostic) = &self.diagnostic {
            self.rendered.get_or_init(|| {
                let _scope = self.report_scope();
                bound_diagnostic_message(proof_diagnostics::render_terminal_message(
                    &self.message,
                    diagnostic,
                    self.search_failures
                        .as_deref()
                        .map_or(&[][..], Vec::as_slice),
                ))
                .into_boxed_str()
            })
        } else if let Some(failures) = &self.search_failures {
            self.rendered.get_or_init(|| {
                let _scope = self.report_scope();
                bound_diagnostic_message(proof_diagnostics::render_search_failures(
                    &self.message,
                    failures,
                ))
                .into_boxed_str()
            })
        } else {
            &self.message
        }
    }

    /// Terminal-facing classification and the checked simple tactic, when one
    /// was attempted. `message()` stays the stable cause text used by tools
    /// that compare or aggregate diagnostics.
    pub fn report(&self) -> String {
        let _scope = self.report_scope();
        // A requested proof trace keeps its typed notation throughout.
        let typed_trace = self
            .diagnostic
            .as_ref()
            .is_some_and(|diagnostic| proof_trace::enabled_for(&diagnostic.claim_label))
            .then(proof_diagnostics::render::TypedNotationScope::enter);
        let mut memory_state_labels = proof_diagnostics::render::MemoryStateLabels::ambient();
        // The prerequisite and the rest of this report share the captured
        // proof's names, in ordinary reports as well as typed traces. A fresh
        // renderer here loses match binders even though the diagnostic state
        // still retains their exact values.
        let rendered_message = self.diagnostic.as_ref().map(|diagnostic| {
            proof_diagnostics::render_terminal_message_labeled(
                &self.message,
                diagnostic,
                self.search_failures
                    .as_deref()
                    .map_or(&[][..], Vec::as_slice),
                &mut memory_state_labels,
            )
        });
        let message = rendered_message
            .as_deref()
            .unwrap_or_else(|| self.message());
        let (summary, context) = message.split_once('\n').unwrap_or((message, ""));
        let mut report = format!("{summary}\n  error kind: {}", self.report_label());
        if let Some(tactic) = self.failed_tactic {
            report.push_str("\n  tactic: ");
            report.push_str(tactic);
        }
        if let Some(requirement) = &self.unresolved_requirement {
            report.push_str("\n  goal: ");
            report.push_str(
                &self.render_requirement_goal(&requirement.proposition, &mut memory_state_labels),
            );
            if let Some(context) = &requirement.context {
                report.push_str("\n  check: ");
                report.push_str(context);
            }
        }
        if !context.is_empty() {
            report.push('\n');
            report.push_str(context);
        }
        if matches!(
            self.kind,
            ClickErrorKind::Proof | ClickErrorKind::Unsupported
        ) && let Some(trace) = self.diagnostic.as_ref().and_then(|diagnostic| {
            diagnostic.state.as_ref()?.proof_trace(
                &diagnostic.claim_label,
                &mut memory_state_labels,
                &|_| None,
                &|_, _| None,
                &|_, _| false,
                None,
                diagnostic.failing_path,
            )
        }) {
            report.push('\n');
            report.push_str(&trace);
        }
        if typed_trace.is_some() {
            report
        } else {
            bound_diagnostic_message(report)
        }
    }

    /// The failure and its supporting context for an ordinary CLI report.
    /// Keeping these separate lets the CLI put source excerpts and trace
    /// instructions in their own readable sections.
    pub fn concise_report_parts(&self) -> (String, Vec<String>) {
        self.verification_diagnostic().concise_report_parts()
    }

    fn render_concise_parts(
        &self,
        outcome: VerificationOutcome,
        missing_classification: bool,
    ) -> (String, Vec<String>) {
        let _scope = self.report_scope();
        let reason = if self.verification_stopped() {
            self.message.as_str()
        } else {
            self.diagnostic
                .as_ref()
                .map_or(self.message.as_str(), |diagnostic| {
                    diagnostic.reason.as_str()
                })
        };
        let (reason, proof_context) = split_proof_context(reason);
        let requirement_reason = self
            .missing_tactic_requirement()
            .filter(|_| !self.verification_stopped())
            .map(|required| format!("requirement `{required}` not satisfied"));
        let reason = requirement_reason.as_deref().unwrap_or(reason);
        let (mut report, reason, _certification_obligation) = if self.kind == ClickErrorKind::Proof
            && let Some(rest) = reason.strip_prefix("could not certify contract for `")
            && let Some((function, detail)) = rest.split_once("`: ")
        {
            let obligation = detail
                .strip_prefix(
                    "exact symbolic execution did not establish every contract claim; execution path ",
                )
                .and_then(|rest| {
                    rest.split_once(
                        " is invalid: the execution path has an unproved verification condition: ",
                    )
                })
                .and_then(|(index, obligation)| {
                    (!index.is_empty() && index.bytes().all(|byte| byte.is_ascii_digit()))
                        .then_some(obligation)
                });
            (
                format!(
                    "{} in `{function}` during contract certification:",
                    outcome.label()
                ),
                obligation.unwrap_or(detail),
                obligation.is_some(),
            )
        } else if (reason.starts_with("could not prove ")
            || reason.starts_with("Click cannot yet verify "))
            && let Some(function) = self.proof_claim().map(ClaimId::owner)
        {
            (
                format!("{} in `{function}`:", outcome.label()),
                reason,
                false,
            )
        } else {
            (format!("{}:", outcome.label()), reason, false)
        };
        if missing_classification {
            report.push_str("\n  Click did not classify this verifier failure.");
        }
        if self.kind == ClickErrorKind::Internal && self.planned_step().is_some() {
            report.push_str(
                "\n  proof search planned a step that Click's own check refused; this is a Click defect, not an error in the proof",
            );
        }
        for (nested, line) in concise_reason_lines(reason) {
            report.push_str(if nested { "\n    " } else { "\n  " });
            report.push_str(line);
        }
        // The facts the refusal was checked against, as the library message
        // lists them: each list is already bounded by the diagnostic item
        // limit, and an empty list says nothing the reader can use.
        if !proof_context.is_empty() {
            report.push_str("\n  proof context");
            for line in proof_context {
                report.push_str("\n  ");
                report.push_str(line);
            }
        }
        let mut context = Vec::new();
        if let Some(step) = self.implicit_tactic_step() {
            context.push(format!("refused by: implicit step ({step})"));
        }
        if let Some(tactic) = self.failed_tactic {
            context.push(format!("tactic: {tactic}"));
        }
        if let Some(step) = self.planned_step() {
            context.push(format!("planned step: {}", step.text()));
        }
        if let Some(required) = self.missing_tactic_requirement() {
            context.push(format!("requires: {required}"));
        }
        // These are failures recorded at the actual view-certificate stages,
        // rather than inferred semantic explanations. Keep their bounded
        // reasons visible in ordinary CLI errors as well as proof traces.
        if let Some(failures) = &self.search_failures {
            for failure in failures
                .iter()
                .filter(|failure| failure.strategy.starts_with("solve view "))
                .take(8)
            {
                context.push(format!(
                    "construction failure: {}: {}",
                    failure.strategy, failure.reason
                ));
            }
        }
        if let Some(diagnostic) = &self.diagnostic
            && let Some(state) = diagnostic.state.as_ref()
        {
            let mut labels = proof_diagnostics::render::MemoryStateLabels::ambient();
            state.register_names(&mut labels);
            if !proof_trace::enabled_for(&diagnostic.claim_label) {
                let requirement =
                    proof_diagnostics::render_failed_requirement(state.as_ref(), &mut labels);
                if !requirement.is_empty() {
                    context.push(requirement);
                }
                if !proof_diagnostics::requirement_is_goal(state.as_ref())
                    && let Some(goal) = diagnostic.render_goal(&mut labels)
                {
                    context.push(format!("goal: {goal}"));
                }
                if diagnostic.checks.is_some() {
                    let recent = state
                        .premises(8)
                        .into_iter()
                        .filter(|premise| !proof_diagnostics::is_internal_premise(premise))
                        .cloned()
                        .collect::<Vec<_>>();
                    let premises = state.kernel_goal().map_or_else(
                        || recent.clone(),
                        |goal| diagnostics::pure_facts_relevant_to(goal, &recent),
                    );
                    if !premises.is_empty() {
                        let mut available = format!(
                            "premises in scope (showing up to 8 relevant facts from {} recorded premises):",
                            state.premise_count(),
                        );
                        for premise in premises.iter().take(8) {
                            available.push_str("\n  ");
                            available.push_str(
                                &proof_diagnostics::render::render_proposition_labeled(
                                    premise,
                                    &mut labels,
                                ),
                            );
                        }
                        context.push(available);
                    }
                }
                if let Some(checks) = &diagnostic.checks
                    && !checks.reads.is_empty()
                {
                    context.push(proof_diagnostics::render_check_observations(
                        checks,
                        &mut labels,
                        false,
                    ));
                }
                let legend = labels.trace_legend();
                if !legend.is_empty() {
                    context.push(legend);
                }
            }
            if self.failed_tactic == Some("close")
                && let Some(Proposition::Exists { .. }) = state.kernel_goal()
            {
                context.push(
                    "help: choose a witness with `witness(<value>);`, then prove its body"
                        .to_string(),
                );
            }
        }
        // A refused step's goal is the requirement it could not establish,
        // read at the statement's pre-state.
        let traced = self
            .diagnostic
            .as_ref()
            .is_some_and(|diagnostic| proof_trace::enabled_for(&diagnostic.claim_label));
        if !traced && !context.iter().any(|line| line.starts_with("goal: ")) {
            // The failed state names the locals that hold the goal's values.
            let mut labels = proof_diagnostics::render::MemoryStateLabels::ambient();
            if let Some(state) = self
                .diagnostic
                .as_ref()
                .and_then(|diagnostic| diagnostic.state.as_ref())
            {
                state.register_names(&mut labels);
            }
            if let Some(goal) = self.unresolved_requirement_goal() {
                context.push(format!(
                    "goal: {}",
                    self.render_requirement_goal(goal, &mut labels)
                ));
                let legend = labels.trace_legend();
                if !legend.is_empty() {
                    context.push(legend.trim().to_owned());
                }
                // A C statement's requirement is a goal at its pre-state.
                if matches!(goal, Proposition::Predicate { name, .. }
                    if name.starts_with(crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX))
                {
                    context.push(
                        "help: establish bounds for this pointer value, for example by preserving the complete pointer across writes; C address equality alone does not establish bounds"
                            .to_owned(),
                    );
                } else if report.contains("\n  C statement at ")
                    && self
                        .report_detail
                        .as_ref()
                        .and_then(|detail| detail.live_view_write_overlap)
                        != Some(true)
                {
                    context.push(
                        "help: to prove the goal explicitly, step to this statement and prove it there with `have <goal> by { ... }`"
                            .to_owned(),
                    );
                }
            } else if let Some(resource) = self.missing_resource() {
                context.push(format!(
                    "goal: {}",
                    proof_diagnostics::render::render_resource_fact_spelled(resource, &mut labels)
                ));
            }
        }
        if !context.iter().any(|line| line.starts_with("goal: "))
            && let Some(goal) = self
                .report_detail
                .as_ref()
                .and_then(|detail| detail.written_goal.as_deref())
        {
            context.push(format!("goal: {goal}"));
        }
        if let Some(help) = self.report_detail.as_ref().and_then(|detail| detail.help) {
            context.push(format!("help: {help}"));
        }
        (report, context)
    }

    /// A source-facing verification failure. The full `report()` retains
    /// bounded kernel premises and search context for `--trace-proof`.
    pub fn concise_report(&self) -> String {
        let (mut report, context) = self.concise_report_parts();
        if !context.is_empty() {
            report.push_str("\n\n");
            report.push_str(&context.join("\n"));
        }
        bound_diagnostic_message(report)
    }

    /// Trace context to append after the same source-facing error header used
    /// by ordinary `click verify`. No repeated error classification or tactic
    /// metadata belongs in this section.
    pub fn trace_context_report(&self) -> Option<String> {
        self.trace_context_report_with_tactic_locations(
            &|_| None,
            &|_, _| None,
            &|_, _| false,
            None,
        )
    }

    /// Render a trace with source labels resolved by the CLI at the terminal
    /// boundary, without making proof checking depend on source lookup.
    pub fn trace_context_report_with_tactic_locations(
        &self,
        tactic_location: &dyn Fn(&[usize]) -> Option<(String, crate::source::SourcePosition)>,
        branch_arm: &dyn Fn(&[usize], &crate::source::SourcePosition) -> Option<usize>,
        have_body_contains: &dyn Fn(&[usize], &crate::source::SourcePosition) -> bool,
        target: Option<&crate::source::SourcePosition>,
    ) -> Option<String> {
        let _scope = self.report_scope();
        let diagnostic = self.diagnostic.as_ref()?;
        if !matches!(
            self.kind,
            ClickErrorKind::Proof | ClickErrorKind::Unsupported | ClickErrorKind::Internal
        ) || !proof_trace::enabled_for(&diagnostic.claim_label)
        {
            return None;
        }
        let _typed = proof_diagnostics::render::TypedNotationScope::enter();
        let mut labels = proof_diagnostics::render::MemoryStateLabels::ambient();
        let context = proof_diagnostics::render_trace_context_with_requirement(
            diagnostic,
            self.search_failures
                .as_deref()
                .map_or(&[][..], Vec::as_slice),
            self.unresolved_requirement_goal(),
            self.missing_resource(),
            &mut labels,
        );
        let trace = diagnostic
            .state
            .as_ref()
            .and_then(|state| {
                state.proof_trace(
                    &diagnostic.claim_label,
                    &mut labels,
                    tactic_location,
                    branch_arm,
                    have_body_contains,
                    target,
                    diagnostic.failing_path,
                )
            })
            .map(|trace| {
                trace
                    .lines()
                    .map(|line| line.strip_prefix("  ").unwrap_or(line))
                    .collect::<Vec<_>>()
                    .join("\n")
            });
        match (context.is_empty(), trace) {
            (true, None) => None,
            (true, Some(trace)) => Some(trace),
            (false, None) => Some(context),
            (false, Some(trace)) => Some(format!("{trace}\n\n{context}")),
        }
    }

    pub fn proof_source_tactic_path(&self) -> Option<&[usize]> {
        self.diagnostic
            .as_ref()?
            .origin
            .source_tactic_path
            .as_deref()
    }

    pub fn kind(&self) -> ClickErrorKind {
        use instrumentation::VerificationStop;
        match self.verification_stop {
            Some(VerificationStop::Search) => ClickErrorKind::Proof,
            Some(VerificationStop::Checking) => ClickErrorKind::Internal,
            Some(VerificationStop::RunWork) => ClickErrorKind::WorkLimitReached,
            Some(VerificationStop::WallClock) => ClickErrorKind::TimedOut,
            None => self.kind,
        }
    }

    /// Whether a selected source location names no proof the verifier can
    /// select. The command line reports it as its own mistake, at the
    /// location as written.
    pub fn is_location_selection(&self) -> bool {
        self.report_detail
            .as_ref()
            .is_some_and(|detail| detail.location_selection)
    }

    pub(crate) fn into_location_selection(mut self) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).location_selection =
            true;
        self
    }

    /// Whether this error came from a budget or crash-containment stop.
    pub fn verification_stopped(&self) -> bool {
        self.verification_stop.is_some()
    }

    /// The implicit proof operation that refused this tactic, if any.
    pub fn implicit_tactic_step(&self) -> Option<&'static str> {
        if self.proof_refusal() == Some(ProofRefusal::Tactic) {
            self.report_detail.as_ref()?.implicit_step
        } else {
            None
        }
    }

    /// The proof refusal the terminal report attributes to this error.
    pub fn proof_refusal(&self) -> Option<ProofRefusal> {
        match self.verification_stop {
            Some(instrumentation::VerificationStop::Search) => {
                return Some(match self.proof_refusal {
                    Some(ProofRefusal::ImplicitStatementSearch) => {
                        ProofRefusal::ImplicitStatementSearch
                    }
                    _ => ProofRefusal::UnsuccessfulSearch,
                });
            }
            Some(_) => return None,
            None => {}
        }
        if self.kind != ClickErrorKind::Proof {
            return None;
        }
        self.proof_refusal.or_else(|| {
            let checked_step = self.diagnostic.as_ref().is_some_and(|diagnostic| {
                diagnostic.origin.stage == proof_diagnostics::ProofDiagnosticStage::CheckedStep
            });
            (self.failed_tactic.is_some()
                || self.proof_source_tactic_path().is_some()
                || checked_step)
                .then_some(ProofRefusal::Tactic)
        })
    }

    pub fn verification_diagnostic(&self) -> VerificationDiagnostic<'_> {
        let kind = self.kind();
        let refusal = self.proof_refusal();
        let outcome = match kind {
            ClickErrorKind::Syntax => VerificationOutcome::SyntaxError,
            ClickErrorKind::Type => VerificationOutcome::TypeError,
            ClickErrorKind::WorkLimitReached => VerificationOutcome::WorkLimitReached,
            ClickErrorKind::TimedOut => VerificationOutcome::TimedOut,
            ClickErrorKind::Unsupported => VerificationOutcome::Unsupported,
            ClickErrorKind::Internal => VerificationOutcome::InternalError,
            ClickErrorKind::Proof => match refusal {
                Some(ProofRefusal::Tactic) => VerificationOutcome::TacticError,
                Some(ProofRefusal::UnsuccessfulSearch | ProofRefusal::ImplicitStatementSearch) => {
                    VerificationOutcome::UnsuccessfulSearch
                }
                Some(ProofRefusal::IncompleteProof) => VerificationOutcome::IncompleteProof,
                Some(ProofRefusal::Contract) => VerificationOutcome::ContractError,
                None => VerificationOutcome::InternalError,
            },
        };
        VerificationDiagnostic {
            error: self,
            outcome,
            missing_classification: kind == ClickErrorKind::Proof && refusal.is_none(),
        }
    }

    fn report_label(&self) -> &'static str {
        self.verification_diagnostic().outcome().label()
    }

    pub(crate) fn with_proof_refusal(mut self, refusal: ProofRefusal) -> Self {
        // Preserve the innermost refusal through wrappers. The implicit closer
        // can replace a checked tactic's refusal after searching for its requirement.
        if self.proof_refusal.is_none()
            || self.proof_refusal == Some(ProofRefusal::Tactic)
                && refusal == ProofRefusal::ImplicitStatementSearch
                && self.unresolved_requirement.is_some()
        {
            self.proof_refusal = Some(refusal);
        }
        self
    }

    /// The claim that supplied this proof failure's checked state, if any.
    fn missing_tactic_requirement(&self) -> Option<&str> {
        self.report_detail
            .as_ref()?
            .missing_tactic_requirement
            .as_deref()
    }

    /// Whether the report's `goal:` line is what the failed step required.
    /// A step that names a different requirement, such as a `rewrite`'s
    /// equality, prints it under its own label, and its `goal:` line is
    /// the enclosing goal.
    pub fn goal_is_failed_requirement(&self) -> bool {
        self.diagnostic
            .as_ref()
            .and_then(|diagnostic| diagnostic.state.as_ref())
            .is_none_or(|state| {
                state.failed_requirement().is_none()
                    || proof_diagnostics::requirement_is_goal(state.as_ref())
            })
    }

    /// The Click declaration this failure is about, when it has no tactic
    /// or C statement to name: the terminal report shows where it is
    /// written.
    pub fn proof_declaration(&self) -> Option<&str> {
        self.report_detail.as_ref()?.declaration.as_deref()
    }

    /// The claim and source tactic path the terminal report excerpts: the
    /// failing step's own site, or else the tactic that was being checked
    /// when a failure with no site arose.
    pub fn proof_source_site(&self) -> Option<(&str, &[usize])> {
        if let (Some(claim), Some(path)) =
            (self.proof_claim_label(), self.proof_source_tactic_path())
        {
            return Some((claim, path));
        }
        let (claim, path) = self.report_detail.as_ref()?.source_tactic.as_ref()?;
        Some((claim, path))
    }

    /// Locates a proof failure that names no source by what the verifier
    /// was working on: the tactic being checked, or else the declaration
    /// being verified. A failure that already has a site keeps it.
    pub(crate) fn located_by_ambient_source(mut self) -> Self {
        if self.kind != ClickErrorKind::Proof
            || self.proof_source_site().is_some()
            || self.proof_declaration().is_some()
        {
            return self;
        }
        let (declaration, tactic) = AMBIENT_PROOF_SOURCE.with(|ambient| {
            let ambient = ambient.borrow();
            (ambient.declaration.clone(), ambient.tactic.clone())
        });
        if declaration.is_none() && tactic.is_none() {
            return self;
        }
        let detail = std::sync::Arc::make_mut(self.report_detail.get_or_insert_default());
        match tactic {
            Some((claim, source_index)) => {
                detail.source_tactic = Some((claim, vec![source_index]));
            }
            None => detail.declaration = declaration,
        }
        self
    }

    /// Shows a failure that names no source the declaration that was being
    /// checked when it arose, whatever kind of failure it is. Declaration
    /// checking has no tactic to name.
    pub(crate) fn located_by_ambient_declaration(mut self) -> Self {
        if self.proof_source_site().is_some() || self.proof_declaration().is_some() {
            return self;
        }
        let declaration = AMBIENT_PROOF_SOURCE.with(|ambient| ambient.borrow().declaration.clone());
        if let Some(declaration) = declaration {
            std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).declaration =
                Some(declaration);
        }
        self
    }

    /// Records the Click declaration this failure is about. A failure
    /// already attributed keeps its declaration.
    pub(crate) fn at_declaration(mut self, name: &str) -> Self {
        let detail = std::sync::Arc::make_mut(self.report_detail.get_or_insert_default());
        if detail.declaration.is_none() {
            detail.declaration = Some(name.to_owned());
        }
        self
    }

    pub fn proof_claim_label(&self) -> Option<&str> {
        self.proof_claim().map(ClaimId::as_str)
    }

    /// The claim this error belongs to, when it came from a proof.
    pub fn proof_claim(&self) -> Option<&ClaimId> {
        self.diagnostic
            .as_ref()
            .map(|diagnostic| &diagnostic.claim_label)
    }

    /// The step a proof search planned that the checker refused, if this
    /// failure is that refusal.
    pub(in crate::surface) fn planned_step(&self) -> Option<&proof::PlannedStep> {
        self.report_detail.as_ref()?.planned_step.as_ref()
    }

    pub(in crate::surface) fn with_planned_step(mut self, step: proof::PlannedStep) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).planned_step =
            Some(step);
        self.rendered = std::sync::OnceLock::new();
        self
    }

    pub(crate) fn with_kind(mut self, kind: ClickErrorKind) -> Self {
        if self.kind != ClickErrorKind::Internal {
            self.kind = kind;
        }
        self.rendered = std::sync::OnceLock::new();
        self
    }

    pub(crate) fn with_failed_tactic(mut self, tactic: &'static str) -> Self {
        if self.failed_tactic.is_none() {
            self.failed_tactic = Some(tactic);
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    pub(in crate::surface) fn missing_resource(&self) -> Option<&crate::kernel::ResourceFact> {
        self.report_detail.as_ref()?.missing_resource.as_ref()
    }

    pub(in crate::surface) fn with_missing_resource(
        mut self,
        resource: &crate::kernel::ResourceFact,
    ) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).missing_resource =
            Some(resource.clone());
        self
    }

    /// Records the resource a refused C operation was missing, when that is
    /// what refused it.
    pub(in crate::surface) fn with_runtime_missing_resource(
        self,
        error: &crate::kernel::RuntimeError,
    ) -> Self {
        match error {
            crate::kernel::RuntimeError::WriteBound { resource, bound } => self
                .with_missing_resource(resource)
                .with_reported_goal(Proposition::condition_is(bound.as_ref().clone(), true)),
            crate::kernel::RuntimeError::MissingResource { resource } => {
                self.with_missing_resource(resource)
            }
            _ => self,
        }
    }

    pub(crate) fn with_missing_tactic_requirement(mut self, required: String) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default())
            .missing_tactic_requirement = Some(required);
        self.rendered = std::sync::OnceLock::new();
        self
    }

    /// Marks a refusal whose statement or condition has path cases that a
    /// case split on their facts would separate.
    pub(crate) fn with_path_case_split(mut self) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).path_case_split =
            Some(PathCaseSplit::Unspelled);
        self
    }

    /// Whether this refusal is a simple tactic declining to split path cases.
    pub(crate) fn is_path_case_split(&self) -> bool {
        self.report_detail
            .as_ref()
            .and_then(|detail| detail.path_case_split.as_ref())
            .is_some()
            && !self.requires_call_outcomes()
    }

    pub(crate) fn with_call_outcomes_split(mut self) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).path_case_split =
            Some(PathCaseSplit::CallOutcomes);
        self
    }

    pub(crate) fn requires_call_outcomes(&self) -> bool {
        matches!(
            self.report_detail
                .as_ref()
                .and_then(|detail| detail.path_case_split.as_ref()),
            Some(PathCaseSplit::CallOutcomes)
        )
    }

    /// Records the condition a proof-level case split separates this
    /// refusal's path cases on first.
    pub(crate) fn with_path_case_condition(mut self, condition: SyntaxProposition) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).path_case_split =
            Some(PathCaseSplit::Condition(condition));
        self
    }

    /// The condition a proof-level case split separates this refusal's path
    /// cases on first, when one has a Click spelling.
    pub(crate) fn path_case_condition(&self) -> Option<&SyntaxProposition> {
        match self
            .report_detail
            .as_ref()
            .and_then(|detail| detail.path_case_split.as_ref())
        {
            Some(PathCaseSplit::Condition(condition)) => Some(condition),
            _ => None,
        }
    }

    /// Records the proof `match` that separates this refusal's path cases:
    /// the variants of an enum value a Rust `match` selects among.
    pub(crate) fn with_path_case_match(mut self, split: ProofMatch) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).path_case_split =
            Some(PathCaseSplit::Match(split));
        self
    }

    /// The proof `match` that separates this refusal's path cases, when they
    /// are an enum value's variants.
    pub(crate) fn path_case_match(&self) -> Option<&ProofMatch> {
        match self
            .report_detail
            .as_ref()
            .and_then(|detail| detail.path_case_split.as_ref())
        {
            Some(PathCaseSplit::Match(split)) => Some(split),
            _ => None,
        }
    }

    /// The bounded cause text, without rendering proof state or premises.
    pub(crate) fn raw_summary(&self) -> &str {
        &self.message
    }

    pub(crate) fn diagnostic(&self) -> Option<&proof_diagnostics::ProofFailureDiagnostic> {
        self.diagnostic.as_deref()
    }

    /// The requirement a refused step could not establish, as the goal an
    /// explicit proof would prove at the step's pre-state.
    fn unresolved_requirement_goal(&self) -> Option<&Proposition> {
        // An assertion's false-path obligation is `0 == 1`; its goal is the
        // asserted condition, recorded for the report.
        if self
            .unresolved_requirement
            .as_ref()
            .is_some_and(|requirement| requirement.assertion_condition.is_some())
            && let Some(goal) = self
                .report_detail
                .as_ref()
                .and_then(|detail| detail.goal.as_ref())
        {
            return Some(goal);
        }
        self.unresolved_requirement
            .as_ref()
            .map(|requirement| &requirement.proposition)
            .or_else(|| self.report_detail.as_ref()?.goal.as_ref())
    }

    /// Records the goal an assertion's refused truthiness obligation stands
    /// for, when the pre-state evaluates its condition to one.
    pub(in crate::surface) fn with_reported_assertion_goal(
        self,
        goal: Option<Proposition>,
    ) -> Self {
        match goal {
            Some(goal) => self.with_reported_goal(goal),
            None => self,
        }
    }

    /// Enters the names the failure captured, for rendering its report.
    fn report_scope(&self) -> ReportScope {
        let detail = self.report_detail.as_deref();
        ReportScope {
            _model_accessors: detail
                .and_then(|detail| detail.model_accessors.as_ref())
                .map(diagnostics::CapturedModelAccessors::enter),
            _c_library_pointers: detail
                .and_then(|detail| detail.c_library_pointers.as_ref())
                .map(proof_diagnostics::render::CapturedCLibraryPointers::enter),
            _contract_value_parameters: detail
                .and_then(|detail| detail.contract_value_parameters.as_ref())
                .map(printing::ContractValueParameterScope::enter),
            _context: self
                .report_context
                .as_deref()
                .map(|context| ReportRenderContextScope(Some(context.clone().install()))),
        }
    }

    /// Keeps the thread state this error's report reads, as the error
    /// leaves a verification entry point. The report renders lazily, possibly
    /// on another thread or after a later verification or a reusable
    /// session's restore, and reads that state from this capture alone.
    pub(crate) fn with_report_context(mut self) -> Self {
        if self.report_context.is_none() {
            self.report_context = Some(std::sync::Arc::new(ReportRenderContext::capture()));
        }
        self
    }

    /// Records `goal`, the proposition a refused C operation needed, for the
    /// report alone.
    pub(in crate::surface) fn with_reported_goal(mut self, goal: Proposition) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).goal = Some(goal);
        self.rendered = std::sync::OnceLock::new();
        self
    }

    pub(in crate::surface) fn with_unlowered_goal(mut self, goal: String) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).written_goal =
            Some(goal);
        self
    }

    pub(in crate::surface) fn with_missing_theorem_requirement(mut self, fact: String) -> Self {
        std::sync::Arc::make_mut(self.report_detail.get_or_insert_default())
            .missing_theorem_requirement = Some(fact);
        self.rendered = std::sync::OnceLock::new();
        self
    }

    pub(in crate::surface) fn missing_theorem_requirement(&self) -> Option<&str> {
        self.report_detail
            .as_ref()?
            .missing_theorem_requirement
            .as_deref()
    }

    pub(in crate::surface) fn unresolved_requirement(&self) -> Option<&UnresolvedRequirement> {
        self.unresolved_requirement.as_deref()
    }

    fn render_requirement_goal(
        &self,
        goal: &Proposition,
        labels: &mut proof_diagnostics::render::MemoryStateLabels,
    ) -> String {
        if self
            .report_detail
            .as_ref()
            .is_some_and(|detail| detail.live_view_write_overlap.is_some())
        {
            return proof_diagnostics::render::render_view_separation_goal(goal, labels);
        }
        proof_diagnostics::render::render_proposition_labeled(goal, labels)
    }

    pub(in crate::surface) fn with_unresolved_requirement(
        mut self,
        obligation: &ProofObligation,
    ) -> Self {
        if let Some(overlap) = obligation.live_view_write_overlap() {
            std::sync::Arc::make_mut(self.report_detail.get_or_insert_default())
                .live_view_write_overlap = Some(overlap);
        }
        self.unresolved_requirement = Some(std::sync::Arc::new(UnresolvedRequirement {
            proposition: obligation.proposition().clone(),
            context: diagnostics::describe_proof_obligation_context(obligation),
            introductions: obligation.introductions().cloned().unwrap_or_default(),
            call_site: obligation.call_requirement_site().cloned(),
            assertion_condition: None,
            theorem_source: None,
            statement_safety: obligation.is_signed_arithmetic_bound()
                || (obligation.requires_statement_entry()
                    && obligation.call_requirement_site().is_none()),
            surface: None,
        }));
        self
    }

    pub(in crate::surface) fn with_statement_safety_goal(self, goal: Proposition) -> Self {
        let mut error = self
            .with_reported_goal(goal.clone())
            .with_unresolved_requirement(&ProofObligation::verification_condition(goal));
        std::sync::Arc::make_mut(error.unresolved_requirement.as_mut().unwrap()).statement_safety =
            true;
        error
    }

    pub(in crate::surface) fn with_safety_preparation_error(self, detail: &str) -> Self {
        self.with_rewritten_place(|reason| Some(format!("{detail}\n{reason}")))
            .with_kind(ClickErrorKind::Internal)
    }

    /// Records a simple tactic's requirement that no execution obligation
    /// carries: the lowered `proposition`, its Surface spelling, and what
    /// owes it.
    pub(in crate::surface) fn with_spelled_requirement(
        mut self,
        proposition: Proposition,
        surface: SyntaxProposition,
        context: String,
    ) -> Self {
        self.unresolved_requirement = Some(std::sync::Arc::new(UnresolvedRequirement {
            proposition,
            context: Some(context),
            introductions: Default::default(),
            call_site: None,
            assertion_condition: None,
            theorem_source: None,
            statement_safety: false,
            surface: Some(surface),
        }));
        self
    }

    pub(in crate::surface) fn with_theorem_requirement_source(
        mut self,
        source: TheoremRequirementSource,
    ) -> Self {
        let requirement = self
            .unresolved_requirement
            .as_mut()
            .expect("attached theorem premise");
        std::sync::Arc::make_mut(requirement).theorem_source = Some(std::sync::Arc::new(source));
        self
    }

    /// Records the asserted condition behind an `assert`'s false-path
    /// truthiness requirement; see [`UnresolvedRequirement::assertion_condition`].
    pub(in crate::surface) fn with_assertion_condition(
        mut self,
        condition: Option<&crate::kernel::ProgramExpression>,
    ) -> Self {
        if let (Some(condition), Some(requirement)) =
            (condition, self.unresolved_requirement.as_mut())
        {
            std::sync::Arc::make_mut(requirement).assertion_condition = Some(condition.clone());
        }
        self
    }

    pub(crate) fn with_check_observations(
        mut self,
        checks: proof_diagnostics::CheckObservations,
    ) -> Self {
        // The innermost proof refusal owns its observations. An enclosing
        // scope's capture may be empty because the nested collector already
        // consumed them; preserve that more precise record.
        if let Some(diagnostic) = &mut self.diagnostic
            && diagnostic.checks.is_none()
        {
            std::sync::Arc::make_mut(diagnostic).checks = Some(std::sync::Arc::new(checks));
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    /// Names the function outcome path this failure lies on, so its trace
    /// shows the arm of a terminal join that holds it.
    pub(crate) fn with_failing_path(mut self, path_index: usize) -> Self {
        if let Some(diagnostic) = self.diagnostic.as_mut() {
            std::sync::Arc::make_mut(diagnostic).failing_path = Some(path_index);
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    pub(crate) fn with_search_failures(
        mut self,
        failures: Vec<proof_diagnostics::ProofSearchFailure>,
    ) -> Self {
        if !failures.is_empty() {
            self.search_failures = Some(std::sync::Arc::new(failures));
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    /// Restates where a refusal happened: `rewrite` maps the leading place of
    /// the cause text (`` `claim` tactic N ``) to the place a reader wrote,
    /// in the summary and in the attached diagnostic alike. A message whose
    /// place `rewrite` does not recognize is kept as it is.
    pub(in crate::surface) fn with_rewritten_place(
        mut self,
        rewrite: impl Fn(&str) -> Option<String>,
    ) -> Self {
        if let Some(message) = rewrite(&self.message) {
            self.message = message;
            self.rendered = std::sync::OnceLock::new();
        }
        if let Some(diagnostic) = &self.diagnostic
            && let Some(reason) = rewrite(&diagnostic.reason)
        {
            let mut diagnostic = diagnostic.as_ref().clone();
            diagnostic.reason = reason;
            self.diagnostic = Some(std::sync::Arc::new(diagnostic));
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    /// Attributes a failure no written tactic owns to the written tactic
    /// that generated the failing step, so the report can show its source.
    /// A failure that already names a written tactic keeps it.
    pub(crate) fn attributed_to_source_tactic(mut self, source_index: usize) -> Self {
        if let Some(diagnostic) = self.diagnostic.as_mut()
            && diagnostic.origin.source_tactic_path.is_none()
        {
            std::sync::Arc::make_mut(diagnostic)
                .origin
                .source_tactic_path = Some(vec![source_index]);
        }
        self
    }

    pub(crate) fn with_context(self, prefix: impl AsRef<str>) -> Self {
        self.with_prefix(format!("{}: ", prefix.as_ref()))
    }

    /// Adds a `help:` line to the report when a requirement the source stated
    /// was not proved; other errors are returned unchanged.
    pub(in crate::surface) fn with_unproved_requirement_help(mut self, help: &'static str) -> Self {
        if self.unresolved_requirement.is_some() {
            std::sync::Arc::make_mut(self.report_detail.get_or_insert_default()).help = Some(help);
            self.rendered = std::sync::OnceLock::new();
        }
        self
    }

    pub(crate) fn with_prefix(self, prefix: impl AsRef<str>) -> Self {
        let summary = format!("{}{}", prefix.as_ref(), self.message);
        Self {
            message: diagnostics::bound_error_message(summary),
            rendered: std::sync::OnceLock::new(),
            kind: self.kind,
            failed_tactic: self.failed_tactic,
            proof_refusal: self.proof_refusal,
            verification_stop: self.verification_stop,
            diagnostic: self.diagnostic,
            search_failures: self.search_failures,
            unresolved_requirement: self.unresolved_requirement,
            report_detail: self.report_detail,
            report_context: self.report_context,
        }
    }

    fn emit_timing_failure(&self) {
        if !instrumentation::enabled() {
            return;
        }
        if let Some(tactic) = self
            .report_detail
            .as_ref()
            .and_then(|detail| detail.timing_tactic.as_ref())
        {
            instrumentation::emit(VerificationEvent::TacticFailed(TacticEvent {
                source_tactic_path: tactic.source_tactic_path.clone(),
                claim: tactic.claim_label.clone(),
                tactic_index: tactic.tactic_index,
                tactic_name: tactic.tactic_name.clone(),
                class: tactic.tactic_class.clone(),
                statement_index: tactic.statement_index,
                source_index: tactic.source_index,
            }));
        }
    }
}

impl Clone for ClickError {
    fn clone(&self) -> Self {
        Self {
            message: self.message.clone(),
            rendered: std::sync::OnceLock::new(),
            kind: self.kind,
            failed_tactic: self.failed_tactic,
            proof_refusal: self.proof_refusal,
            verification_stop: self.verification_stop,
            diagnostic: self.diagnostic.clone(),
            search_failures: self.search_failures.clone(),
            unresolved_requirement: self.unresolved_requirement.clone(),
            report_detail: self.report_detail.clone(),
            report_context: self.report_context.clone(),
        }
    }
}

impl PartialEq for ClickError {
    fn eq(&self, other: &Self) -> bool {
        self.message == other.message
            && self.kind == other.kind
            && self.failed_tactic == other.failed_tactic
            && self.proof_refusal == other.proof_refusal
            && self.verification_stop == other.verification_stop
            && self.diagnostic == other.diagnostic
            && self.search_failures == other.search_failures
            && self.unresolved_requirement == other.unresolved_requirement
            && self.report_detail == other.report_detail
    }
}

impl Eq for ClickError {}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod resource_memory_tests {
    use super::*;
    mod scaling_tests {
        include!("scaling_tests/surface/resource_memory.rs");
    }
}

#[cfg(test)]
mod retained_frame_tests {
    use super::*;
    mod scaling_tests {
        include!("scaling_tests/surface/retained_frame_tests.rs");
    }
}
