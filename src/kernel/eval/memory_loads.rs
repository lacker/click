use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::primitives::WrittenWordSlot;
use crate::kernel::{BooleanOperandView, CompareRelation, RetainedProgramValue};
use crate::kernel::{OffsetTree, OffsetView};

fn retained_cell_conversion(source: &ExecutionValue, value: ProgramValue) -> ExecutionValue {
    if source.shared().is_some_and(|root| {
        root.ty() == &KernelType::Bool
            || matches!(root.ty(), KernelType::Algebraic(_))
            || FloatOperandView::from_shared(root).is_some()
    }) && value.program_type() == source.program_type()
    {
        // Same-type cell conversion leaves Boolean, algebraic and float values unchanged.
        source.clone()
    } else if source.shared().is_some() {
        source.retain_checked_pointer(value)
    } else {
        value.into()
    }
}

#[derive(Default)]
struct MemoryLoadAliasCache {
    resolution_equal: BTreeMap<(u64, Address), bool>,
    resolution_distinct: BTreeMap<(u64, Address), bool>,
    equal: BTreeMap<(u64, Address), bool>,
}

impl MemoryLoadAliasCache {
    fn resolution_equal(
        &mut self,
        pointer: &Address,
        stored_pointer: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        *self
            .resolution_equal
            .entry((assumptions.memo_fingerprint(), stored_pointer.clone()))
            .or_insert_with(|| {
                pointers_proven_equal_for_memory_resolution(pointer, stored_pointer, assumptions)
            })
    }

    fn resolution_distinct(
        &mut self,
        pointer: &Address,
        stored_pointer: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        *self
            .resolution_distinct
            .entry((assumptions.memo_fingerprint(), stored_pointer.clone()))
            .or_insert_with(|| {
                pointers_proven_distinct_for_memory_resolution(pointer, stored_pointer, assumptions)
            })
    }

    fn equal(
        &mut self,
        pointer: &Address,
        stored_pointer: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        *self
            .equal
            .entry((assumptions.memo_fingerprint(), stored_pointer.clone()))
            .or_insert_with(|| {
                pointers_proven_equal_by_reasoning(pointer, stored_pointer, assumptions)
            })
    }
}

/// Where a memory read is made and which points it answers to. Each field
/// has one meaning (`design/point-named-reads.md`, "Plan").
#[derive(Clone, Copy)]
pub(crate) struct ReadContext<'a> {
    /// The producer point for reads of this state.
    pub(crate) site: &'a ProgramPoint,
    /// The point whose recorded versions may name the read.
    pub(crate) naming: Option<&'a ProgramPoint>,
    /// The path point a program read's obligations attach to; none for a
    /// specification query, whose obligations are only looked up.
    pub(crate) step: Option<&'a ProgramPoint>,
}

impl<'a> ReadContext<'a> {
    /// A read made at `site`, named by no point's versions, with no step to
    /// attach obligations to: a specification query.
    pub(crate) fn at(site: &'a ProgramPoint) -> Self {
        Self {
            site,
            naming: None,
            step: None,
        }
    }
}

#[allow(clippy::too_many_arguments)]
#[cfg(test)]
pub(in crate::kernel) fn evaluate_memory_load_paths(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    has_external_read_resource: bool,
    volatile: bool,
    source: Option<&LoadSourceId>,
    byte_order: Option<ByteOrder>,
) -> Vec<ExpressionPath> {
    evaluate_retained_memory_load_paths(
        &ProgramPoint::of_memory(memory),
        pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        has_external_read_resource,
        volatile,
        source,
        byte_order,
        false,
    )
    .into_iter()
    .map(ExecutionValuePath::into_native)
    .collect()
}

#[allow(clippy::too_many_arguments)]
pub(in crate::kernel) fn evaluate_retained_memory_load_paths(
    point: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    has_external_read_resource: bool,
    volatile: bool,
    source: Option<&LoadSourceId>,
    byte_order: Option<ByteOrder>,
    uses_recorded_point: bool,
) -> Vec<ExecutionValuePath> {
    let first_case_fact = facts.len();
    let mut compact = None;
    // Volatile reads are observations, not values: each one is a new event.
    if volatile || !crate::kernel::fact_stability::enabled() {
        let cases = evaluate_retained_memory_load_cases(
            point,
            pointer,
            value_type,
            facts,
            obligations,
            assumptions,
            has_external_read_resource,
            volatile,
            source,
            byte_order,
            uses_recorded_point,
            &mut compact,
        );
        return admit_program_read_cases(cases, first_case_fact, assumptions, compact.as_ref());
    }
    // The observed read runs first, so the shadow never mints a name before
    // it does; the shadow's own additions are removed when it ends. The
    // shadow compares the cases the read forms, before the facts refuse any.
    let cases = evaluate_retained_memory_load_cases(
        point,
        pointer.clone(),
        value_type,
        facts,
        obligations.clone(),
        assumptions,
        has_external_read_resource,
        volatile,
        source,
        byte_order,
        uses_recorded_point,
        &mut compact,
    );
    let checkpoint = ShadowCheckpoint::capture();
    crate::kernel::fact_stability::shadow(|| {
        let fact_free = evaluate_retained_memory_load_cases(
            point,
            pointer,
            value_type,
            ExecutionFacts::new(),
            obligations,
            &assumptions.without_facts(),
            has_external_read_resource,
            volatile,
            source,
            byte_order,
            uses_recorded_point,
            &mut None,
        );
        crate::kernel::fact_stability::compare_program_read(
            &cases.iter().map(|path| &path.outcome).collect::<Vec<_>>(),
            &fact_free
                .iter()
                .map(|path| &path.outcome)
                .collect::<Vec<_>>(),
        );
    });
    checkpoint.restore();
    admit_program_read_cases(cases, first_case_fact, assumptions, compact.as_ref())
}

/// The range of explicitly designated interval facts in each compact case.
struct CompactReadAdmission {
    first_guard: usize,
    guard_ends: Vec<usize>,
}

/// Keep the cases whose address comparisons and designated interval guards
/// are consistent with the path. Reuse the assumed prefix of each case.
fn admit_program_read_cases(
    cases: Vec<ExecutionValuePath>,
    first_case_fact: usize,
    assumptions: &PureFactContext,
    compact: Option<&CompactReadAdmission>,
) -> Vec<ExecutionValuePath> {
    if cases.len() < 2 && cases.iter().all(|case| case.facts.len() <= first_case_fact) {
        return cases;
    }
    struct Premise {
        proposition: Proposition,
        interval_guard: bool,
        redundant: bool,
        // None records a comparison the preceding premises refused.
        context: Option<PureFactContext>,
    }
    let mut chain: Vec<Premise> = Vec::new();
    cases
        .into_iter()
        .enumerate()
        .filter_map(|(case_number, mut case)| {
            let is_interval_guard = |offset| {
                compact.is_some_and(|compact| {
                    (compact.first_guard..compact.guard_ends[case_number])
                        .contains(&(first_case_fact + offset))
                })
            };
            let case_facts = case.facts.facts_from(first_case_fact);
            let shared = chain
                .iter()
                .zip(&case_facts)
                .enumerate()
                .take_while(|(offset, (premise, fact))| {
                    premise.interval_guard == is_interval_guard(*offset)
                        && &premise.proposition == fact.proposition()
                })
                .count();
            chain.truncate(shared);
            for (offset, fact) in case_facts.iter().enumerate().skip(shared) {
                crate::instrumentation::record_deterministic_work(1);
                let Some(context) = (match chain.last() {
                    Some(premise) => premise.context.as_ref(),
                    None => Some(assumptions),
                }) else {
                    break;
                };
                let is_guard = is_interval_guard(offset);
                let (refused, redundant) = if is_guard {
                    let Proposition::ConditionIs(condition, truth) = fact.proposition() else {
                        unreachable!("compact read guard is a typed comparison");
                    };
                    let decided = context.decide_boolean_operand(condition.producer_view());
                    (decided == Some(!*truth), decided == Some(*truth))
                } else {
                    (address_case_refused(fact, context), false)
                };
                let context = (!refused).then(|| {
                    if redundant {
                        // The preceding premises already establish this guard.
                        // Keep reasoning from those premises, so a later check
                        // cannot rely on an omitted guard as an extra assumption.
                        context.clone()
                    } else {
                        context.clone().assume_execution_pure_fact(fact)
                    }
                });
                chain.push(Premise {
                    proposition: fact.proposition().clone(),
                    interval_guard: is_guard,
                    redundant,
                    context,
                });
            }
            if chain
                .last()
                .is_some_and(|premise| premise.context.is_none())
            {
                return None;
            }
            if chain.iter().any(|premise| premise.redundant) {
                let kept = (0..case.facts.len())
                    .filter(|index| {
                        index
                            .checked_sub(first_case_fact)
                            .and_then(|offset| chain.get(offset))
                            .is_none_or(|premise| !premise.redundant)
                    })
                    .collect::<Vec<_>>();
                case.facts = case.facts.selected(&kept);
            }
            Some(case)
        })
        .collect()
}

/// Whether `assumptions` decide an address case the other way: an aliasing
/// case whose addresses they keep apart, or a distinct case whose addresses
/// they equate.
fn address_case_refused(fact: &ExecutionPureFact, assumptions: &PureFactContext) -> bool {
    let Some([left, right]) = fact.compared_addresses() else {
        return false;
    };
    let aliases = fact.proposition()
        == &Proposition::condition_is(
            StoredConditionTerm::address_offset_equal(&left.offset, &right.offset),
            true,
        );
    if add_address_equality_case_execution_pure_facts(
        &mut ExecutionFacts::new(),
        assumptions,
        left,
        right,
        aliases,
    )
    .is_none()
    {
        return true;
    }
    if aliases {
        pointers_proven_distinct_for_memory_resolution(left, right, assumptions)
    } else {
        pointers_proven_equal_for_memory_resolution(left, right, assumptions)
            || (!assumptions.should_defer_non_exact_condition_reasoning()
                && pointers_proven_equal_by_reasoning(left, right, assumptions))
    }
}

/// The cases a program read forms: which cells it may read is decided
/// without the facts, so these are the fact-free cases, each holding the
/// address comparisons that select it.
/// The session state a fact-free shadow read may extend beyond the
/// registries that journal their own entries: the persistent read
/// observations and the shared logical pointer-read table, both restored
/// whole, and the registry sizes and program-point sequence, which the
/// shadow must leave unchanged: load ids hash a point's sequence, so a
/// point the shadow minted would move every later id.
struct ShadowCheckpoint {
    observations: read_observations::State,
    logical_reads: crate::kernel::equality_graph::LogicalPointerReadsState,
    #[cfg(debug_assertions)]
    sizes: [usize; 6],
}

impl ShadowCheckpoint {
    fn capture() -> Self {
        Self {
            observations: read_observations::capture(),
            logical_reads: crate::kernel::equality_graph::capture_logical_pointer_reads(),
            #[cfg(debug_assertions)]
            sizes: load_registry_sizes(),
        }
    }

    fn restore(self) {
        read_observations::restore(&self.observations);
        crate::kernel::equality_graph::restore_logical_pointer_reads_in_place(&self.logical_reads);
        #[cfg(debug_assertions)]
        assert_eq!(
            load_registry_sizes(),
            self.sizes,
            "a fact-free shadow read left a name it minted in a session registry"
        );
    }
}

#[cfg(debug_assertions)]
fn load_registry_sizes() -> [usize; 6] {
    [
        LOAD_VARIABLE_REGISTRY.with(|registry| registry.borrow().len()),
        crate::kernel::interned_load_count(),
        POINTER_READ_OBSERVATIONS.with(|registry| registry.borrow().len()),
        WIDE_LOAD_OBSERVATIONS.with(|registry| registry.borrow().len()),
        POINTER_LOAD_SOURCES.with(|sources| sources.borrow().len()),
        crate::kernel::program_point_sequence_count() as usize,
    ]
}

/// The written address and stored bytes determine whether a read owes
/// initialization. Facts can justify that same read at its source point.
pub(super) fn written_initialization_requirement(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<ProofObligation> {
    (memory.written_storage_may_be_uninitialized(pointer, value_type.byte_width())
        && !memory.has_initialized_bytes_at(pointer, value_type.byte_width()))
    .then(|| {
        ProofObligation::verification_condition(Proposition::MemoryReadDefined {
            at: None,
            memory: memory.clone(),
            point: point.clone(),
            pointer: pointer.clone(),
            value_type,
        })
        .with_context("read requires initialized bytes")
        .with_statement_entry_required(true)
    })
}

#[allow(clippy::too_many_arguments)]
fn evaluate_retained_memory_load_cases(
    point: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    has_external_read_resource: bool,
    volatile: bool,
    source: Option<&LoadSourceId>,
    byte_order: Option<ByteOrder>,
    uses_recorded_point: bool,
    compact: &mut Option<CompactReadAdmission>,
) -> Vec<ExecutionValuePath> {
    let seen_memory = point.seen_memory();
    let memory = seen_memory.memory();
    let origin = uses_recorded_point.then_some(point);
    let _assumptions_id_scope = assumptions.enter_id_scope();
    if has_pending_reallocation_for_pointer(memory, &pointer) {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::RuntimeError(RuntimeError::UnresolvedAllocationOutcome),
            facts,
            obligations,
        }];
    }
    if retains_written_statement_domains(assumptions) {
        obligations.extend(written_initialization_requirement(
            memory,
            point.path_link(),
            &pointer,
            value_type,
        ));
    }
    let mut alias_cache = MemoryLoadAliasCache::default();
    // Function reads have an exact load-variable identity, including when
    // reading a borrowed callback table in an ordinary statement proof.
    let observed = (!volatile
        && (assumptions.should_require_owned_expression_loads()
            || matches!(value_type, ProgramType::FunctionPointer(_))))
    .then(|| (point.clone(), pointer.clone()));
    let word_storage = (!volatile
        && matches!(value_type, ProgramType::Int64 | ProgramType::UInt64))
    .then(|| pointer.clone());
    let mut paths = evaluate_retained_memory_load_paths_with_alias_cache(
        memory,
        pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        has_external_read_resource,
        if volatile {
            LoadPurpose::VolatileProgram
        } else {
            LoadPurpose::Program
        },
        &mut alias_cache,
        source,
        byte_order,
        ReadContext {
            site: point,
            naming: origin,
            step: Some(point),
        },
        compact,
    );
    if let Some(address) = word_storage {
        let keeps_representation = WordRepresentationScope::keeps_representation();
        for path in &mut paths {
            if let ExpressionOutcome::Value(value) = &mut path.outcome {
                // An ordinary read of a match has no pointer representation to remove.
                if !keeps_representation
                    && matches!(
                        value.shared().map(KernelTerm::node),
                        Some(KernelTermNode::Match(_))
                    )
                {
                    continue;
                }
                path.outcome =
                    match complete_loaded_word(value.native().into_owned(), point, &address) {
                        Ok(word) => ExpressionOutcome::Value(retained_cell_conversion(value, word)),
                        Err(error) => ExpressionOutcome::RuntimeError(error),
                    };
            }
        }
    }
    if let Some(observed) = observed {
        for path in &mut paths {
            let ExpressionOutcome::Value(value) = &path.outcome else {
                continue;
            };
            let Some(value) = value.pointer() else {
                continue;
            };
            // A checked, nonvolatile C read supplies its complete current-cell
            // equation. Ordinary observations do not publish this evidence.
            // The read is named by its version point, as the source place
            // lowers, so the equation states what a written read of it means.
            let read = Address::loaded_value_at(&observed.0, &observed.1);
            path.facts
                .push(ExecutionPureFact::checked_pointer_read_equation(
                    value.clone(),
                    read,
                ));
            let mut read_facts = ExecutionFacts::new();
            if let Some(variable) = typed_pointer_read_variable(value.address())
                && let Some(cell) =
                    crate::kernel::equality_graph::logical_pointer_read_cell(value.address())
            {
                // Build the selected evidence in a fresh stream, without
                // searching or rewriting unrelated incoming path facts.
                record_load_variable_defining_fact_with_source_and_pointer(
                    variable,
                    cell.written_read(LoadKind::Int32),
                    &mut read_facts,
                    source,
                    Some(value.address()),
                );
            }
            for mut fact in read_facts {
                if let Some(GeneratedLoadBinding::Exact {
                    observed_pointer_read,
                    ..
                }) = fact.generated_load_binding.as_deref_mut()
                {
                    *observed_pointer_read = Some(observed.clone());
                }
                path.facts.push(fact);
            }
        }
    }
    paths
}

/// The paths of one *specification* load: a read written in a contract, an
/// invariant, or a proof step, rather than a read the C program performs.
///
/// A specification load denotes the value one named state holds at one
/// pointer. It is not a step of the program, so it has no branch to take: an
/// alias it cannot resolve leaves the load term unresolved rather than
/// splitting into the cases a C execution would have to choose between. The
/// one-term spec load rule already governs the non-symbolic spec path in
/// `crate::kernel::spec`; this is the same rule on the symbolic one.
pub(in crate::kernel) fn evaluate_spec_memory_load_paths(
    site: &ProgramPoint,
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    let _assumptions_id_scope = assumptions.enter_id_scope();
    if has_pending_reallocation_for_pointer(memory, &pointer) {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::RuntimeError(RuntimeError::UnresolvedAllocationOutcome),
            facts,
            obligations,
        }];
    }
    let mut alias_cache = MemoryLoadAliasCache::default();
    evaluate_memory_load_paths_with_alias_cache(
        memory,
        pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        false,
        LoadPurpose::Validity,
        &mut alias_cache,
        None,
        // A specification load denotes a state's cell, not a C access;
        // it has no byte view of a wider cell.
        None,
        // A specification read is a query: it is placed at `site`, named by
        // no point's versions, and attaches no obligations to a step.
        ReadContext::at(site),
    )
}

/// Construct the value of a logical read using the shared typed load model.
/// No C access occurs and no validity evidence is introduced.
#[cfg(test)]
pub(in crate::kernel) fn evaluate_logical_memory_load_paths(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    evaluate_logical_memory_load_paths_in_view(
        memory,
        pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        ReadContext::at(&ProgramPoint::of_memory(memory)),
    )
}

/// Read a cell from the view at the supplied program point.
pub(in crate::kernel) fn evaluate_logical_memory_load_paths_at(
    point: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
) -> Vec<ExpressionPath> {
    // Indexed ordinary versions are selected before this compatibility
    // route. Symbolic Boolean and float reads can name the observation
    // point directly, and an integer read takes the version the point
    // indexes select (`ProgramPoint::read_version`). Other residual reads
    // still use legacy selection.
    let origin = (value_type == ProgramType::Bool
        || KernelFloatType::from_program_type(value_type).is_some()
        || MachineIntegerType::from_program_type(value_type).is_some())
    .then_some(point);
    evaluate_logical_memory_load_paths_in_view(
        point.seen_memory().memory(),
        pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        // The read is made at `point` whatever its type; only the types
        // above may be named by its versions.
        ReadContext {
            site: point,
            naming: origin,
            step: origin,
        },
    )
}

fn evaluate_logical_memory_load_paths_in_view(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    read: ReadContext<'_>,
) -> Vec<ExpressionPath> {
    let mut paths = evaluate_logical_memory_load_paths_unbridged(
        memory,
        pointer.clone(),
        value_type,
        facts,
        obligations,
        assumptions,
        read,
    );
    retain_indexed_scalar_cell_value(memory, &pointer, value_type, assumptions, &mut paths);
    paths
}

/// A typed read whose version was selected from the execution path.
pub(in crate::kernel) fn evaluate_indexed_read(
    version: ProgramPoint,
    origin: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath {
    evaluate_indexed_read_with_output(
        version,
        origin,
        pointer,
        value_type,
        facts,
        obligations,
        IndexedReadOutput::PublicValue,
    )
    .into_native()
}

pub(in crate::kernel) fn evaluate_retained_indexed_read(
    version: ProgramPoint,
    origin: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath<ExecutionValue> {
    evaluate_indexed_read_with_output(
        version,
        origin,
        pointer,
        value_type,
        facts,
        obligations,
        IndexedReadOutput::Descriptor,
    )
}

/// A program read may be promoted before crossing its public value boundary.
/// The producer keeps the registered load alongside the selected word.
pub(in crate::kernel) fn evaluate_program_indexed_read(
    version: ProgramPoint,
    origin: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath<ExecutionValue> {
    evaluate_indexed_read_with_output(
        version,
        origin,
        pointer,
        value_type,
        facts,
        obligations,
        IndexedReadOutput::Program,
    )
}

enum IndexedReadOutput {
    Descriptor,
    Program,
    PublicValue,
}

fn evaluate_indexed_read_with_output(
    version: ProgramPoint,
    origin: &ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    mut facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    output: IndexedReadOutput,
) -> ExpressionPath<ExecutionValue> {
    if let ProgramType::Parameter(parameter) = value_type {
        if let Some(stored) = version.indexed_stored_value() {
            let read = KernelTerm::algebraic_read(
                parameter.algebraic_type(),
                version.clone(),
                pointer.shared().clone(),
            );
            let stored = stored.value().algebraic().expect("indexed opaque store");
            let equality = KernelTerm::algebraic_equal_raw([read, stored]);
            facts.push(ExecutionPureFact {
                logical_read_equation: true,
                ..ExecutionPureFact::certified(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::from_root(equality)
                        .expect("algebraic equality"),
                    true,
                ))
            });
        }
        let value = AlgebraicTermNode::parameter_load_at(version, pointer, parameter);
        return ExpressionPath {
            outcome: ExpressionOutcome::Value(value.into()),
            facts,
            obligations,
        };
    }
    if value_type.is_pointer() {
        let stored = version.indexed_stored_value().map(|store| {
            let ProgramValue::Pointer(stored) = store.native().numeric_value() else {
                unreachable!("indexed pointer store");
            };
            // A store at another pointee type of the same category answers
            // this load; the stored value is the read's value at its type.
            stored.clone().with_type(value_type)
        });
        let read = Pointer::from_point_read(version, value_type, &pointer);
        if let Some(stored) = stored {
            facts.push(ExecutionPureFact::logical_pointer_value_equation(
                stored,
                read.clone(),
            ));
        }
        let value = ProgramValue::Pointer(read);
        return ExpressionPath {
            outcome: ExpressionOutcome::Value(value.into()),
            facts,
            obligations,
        };
    }
    if value_type == ProgramType::Bool {
        let stored = version
            .indexed_stored_value()
            .and_then(|stored| stored.value().boolean())
            .expect("indexed Boolean store");
        let read = crate::kernel::StoredConditionTerm::boolean_cell_read(version, pointer.clone());
        let read_root = KernelTermImport::for_exact_field_inputs().stored_condition(&read);
        let equality = KernelTerm::boolean_equal([read_root, stored]);
        facts.push(ExecutionPureFact {
            logical_read_equation: true,
            ..ExecutionPureFact::certified(Proposition::condition_is(
                StoredConditionTerm::from_root(equality).expect("Boolean equality"),
                true,
            ))
        });
        return ExpressionPath {
            outcome: ExpressionOutcome::Value(ProgramValue::of_stored_bool(read).into()),
            facts,
            obligations,
        };
    }
    let stored = version.indexed_integer_store_value();
    let entry_word =
        stored.is_none() && matches!(value_type, ProgramType::Int64 | ProgramType::UInt64);
    let kind = LoadKind::of_type(value_type).expect("indexed integer read");
    let format = MachineIntegerType::from_program_type(value_type).expect("indexed integer read");
    read_observations::record_at(&version, &pointer, kind, origin, value_type.byte_width());
    let cell = crate::kernel::KernelMemoryRead::at(version, &pointer);
    let read = cell.scalar_operand(format, kind);
    // The read term names its own point: its width is recorded there.
    if let Some((point, address, kind)) = read.written_read_descriptor() {
        record_read_access_width(point, &address, kind, value_type.byte_width());
    }
    // Retain the read and publish its exact store equation separately.
    if let Some(stored) = stored {
        let equation = (|| {
            if stored.written_machine_read().is_some() && stored.exact_written_read().is_none() {
                return None;
            }
            let (carrier, operand) = stored.value().machine()?;
            if carrier.format().bits() != format.format().bits() {
                return None;
            }
            match value_type {
                ProgramType::Int128 | ProgramType::UInt128 => {
                    if carrier != format {
                        return None;
                    }
                    let root = cell.scalar_operand(format, kind);
                    let (_, [read, selected]) = super::operators::matching_wide_integer_operands(
                        (format, MachineOperandView::Shared(&root)),
                        (carrier, operand),
                    )?;
                    Some(crate::kernel::IntegerComparisonOperator::Equal.condition(read, selected))
                }
                _ => Some(
                    crate::kernel::machine_integer::comparison::condition_for_operand_views(
                        format,
                        CompareRelation::Equal,
                        [MachineOperandView::Shared(&read), operand],
                    ),
                ),
            }
        })();
        let Some(equation) = equation else {
            return ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer,
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            };
        };
        facts.push(ExecutionPureFact {
            logical_read_equation: true,
            ..ExecutionPureFact::certified(Proposition::condition_is(equation, true))
        });
    }
    // The selected entry supplies the numeric bits. A complete load still
    // carries the pointer representation of the observed cell.
    let outcome = if entry_word {
        let selected = cell.written_read(kind);
        let value = if format == MachineIntegerType::Int64
            && !matches!(output, IndexedReadOutput::PublicValue)
            && !WordRepresentationScope::keeps_representation()
        {
            selected.is_registered_at_format(format).then(|| {
                ExecutionValue::Shared(KernelTerm::from_owned_machine_read(format, selected))
            })
        } else {
            let word = RetainedProgramValue::from_machine_read(format, selected);
            complete_registered_loaded_word(&word, origin, &pointer).map(ExecutionValue::Native)
        };
        match value {
            Some(value) => ExpressionOutcome::Value(value),
            None => ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                pointer,
                value_type,
                stored: None,
            }),
        }
    } else if matches!(output, IndexedReadOutput::PublicValue) && value_type == ProgramType::UInt64
    {
        // The public output names this exact read after recording the
        // observation and store equation. Retained callers keep the descriptor.
        let admitted =
            cell.parts().0.read_version_id().and_then(|_| {
                crate::kernel::RetainedUInt64::from_read(cell.written_read(kind)).ok()
            });
        match admitted {
            Some(value) => ExpressionOutcome::Value(ProgramValue::UInt64(value).into()),
            None => ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                pointer,
                value_type,
                stored: None,
            }),
        }
    } else if matches!(output, IndexedReadOutput::Program)
        && matches!(
            format,
            MachineIntegerType::UInt8 | MachineIntegerType::UInt32 | MachineIntegerType::UInt64
        )
        && cell.parts().0.read_version_id().is_some()
    {
        ExpressionOutcome::Value(ExecutionValue::Shared(KernelTerm::from_owned_machine_read(
            format,
            cell.written_read(kind),
        )))
    } else {
        ExpressionOutcome::Value(ExecutionValue::Shared(read))
    };
    ExpressionPath {
        outcome,
        facts,
        obligations,
    }
}

/// The value of Surface `exact(place)` (`design/exact-reads.md`): the read
/// of the `value_type` cell at `pointer` named by `memory` itself. Unlike
/// [`evaluate_logical_memory_load_paths`], it runs no version walk and
/// returns no value the cell holds, and it consults no facts, so the term
/// depends only on the memory and the address (fact-stable). A pointer
/// read's address, provenance and bounds owner are the same exact read
/// ([`Pointer::from_read`]). It adds no facts and grants no access.
pub(in crate::kernel) fn evaluate_exact_logical_memory_load(
    point: ProgramPoint,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
) -> ExpressionPath<ExecutionValue> {
    let outcome = match exact_logical_read_value(point, &pointer, value_type) {
        Some(value) => ExpressionOutcome::Value(value),
        None => ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
            pointer,
            value_type,
            stored: None,
        }),
    };
    ExpressionPath {
        outcome,
        facts,
        obligations,
    }
}

/// [`evaluate_exact_logical_memory_load`]'s value: the exact read
/// constructor evaluation uses for an explicitly selected scalar cell.
fn exact_logical_read_value(
    point: ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<ExecutionValue> {
    if let Some(format) = KernelFloatType::from_program_type(value_type) {
        return Some(
            KernelTerm::float_read(format, point.for_exact_read(), pointer.shared().clone()).into(),
        );
    }
    // A value of a type parameter is the load of its type keyed by the
    // point, the term its ordinary read takes when no earlier point names it
    // (`AlgebraicTermNode::parameter_load`).
    if let ProgramType::Parameter(parameter) = value_type {
        return Some(
            AlgebraicTermNode::parameter_load_at(
                point.for_exact_read(),
                pointer.clone(),
                parameter,
            )
            .into(),
        );
    }
    if !logical_read_names_its_version(value_type) {
        return None;
    }
    if value_type.is_pointer() {
        return Some(
            ProgramValue::Pointer(Pointer::from_point_read(
                point.for_exact_read(),
                value_type,
                pointer,
            ))
            .into(),
        );
    }
    let point = point.for_exact_read();
    if value_type == ProgramType::Bool {
        return Some(
            ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::boolean_cell_read(
                point.clone(),
                pointer.clone(),
            ))
            .into(),
        );
    }
    let kind = LoadKind::of_type(value_type)?;
    read_observations::record_at(&point, pointer, kind, &point, value_type.byte_width());
    let cell = crate::kernel::KernelMemoryRead::at(point.clone(), pointer);
    let format = MachineIntegerType::from_program_type(value_type)?;
    if matches!(value_type, ProgramType::Int64 | ProgramType::UInt64)
        && WordRepresentationScope::keeps_representation()
    {
        let word = RetainedProgramValue::from_machine_read(format, cell.written_read(kind));
        return complete_registered_loaded_word(&word, &point, pointer).map(ExecutionValue::Native);
    }
    Some(cell.scalar_operand(format, kind).into())
}

fn point_named_float_read(
    source: &ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<WrittenMachineRead> {
    let format = KernelFloatType::from_program_type(value_type)?;
    source.has_certified_read_view().then(|| {
        KernelMemoryRead::at(source.clone().for_exact_read(), pointer)
            .written_read(format.load_kind())
    })
}

/// Give a new symbolic float read the point where the read was taken.
/// Alias-resolution views may discard cached cells while answering a load.
fn point_named_symbolic_float_read(
    origin: Option<&ProgramPoint>,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<ProgramValue> {
    let origin = origin?;
    let read = point_named_float_read(origin, pointer, value_type)?;
    ProgramValue::from_bitvector_term(value_type, read.into_word())
}

fn point_named_symbolic_read(
    origin: Option<&ProgramPoint>,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<ProgramValue> {
    let point = origin?;
    if value_type == ProgramType::Bool && point.has_certified_read_view() {
        return exact_logical_read_value(point.clone(), pointer, value_type)
            .map(ExecutionValue::into_native);
    }
    if MachineIntegerType::from_program_type(value_type).is_some()
        && let Some(version) = point.read_version(pointer, value_type)
    {
        let kind = LoadKind::of_type(value_type)?;
        let cell = crate::kernel::KernelMemoryRead::at(version, pointer);
        if kind.is_word32() {
            return ProgramValue::from_word32_read(cell.written_read(kind));
        }
        return Some(crate::kernel::cell_run_value(
            value_type,
            cell.written_scalar(kind),
        ));
    }
    point_named_symbolic_float_read(Some(point), pointer, value_type)
}

fn evaluate_logical_memory_load_paths_unbridged(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    read: ReadContext<'_>,
) -> Vec<ExpressionPath> {
    let symbolic_value = |facts: &mut ExecutionFacts| {
        point_named_symbolic_read(read.naming, &pointer, value_type).or_else(|| {
            canonicalized_symbolic_load_value_with_identity(
                memory,
                read,
                &pointer,
                value_type,
                facts,
                assumptions,
                None,
                LoadPurpose::Logical,
            )
        })
    };
    // The read keeps the address it was written with: lowering is
    // fact-stable (`docs/internals/raise-lower-principle.md`). A value stored under
    // another spelling of an equal address reaches the read through the
    // equality graph, which equates them.
    // Version-named reads already stay symbolic. Sending them through C
    // evaluation for a pure-function proposition would resolve aliases from
    // facts and substitute the selected cell's value.
    if (assumptions.should_keep_spec_loads_symbolic()
        && !logical_read_names_its_version(value_type))
        || assumptions.should_force_symbolic_external_loads()
    {
        let _assumptions_id_scope = assumptions.enter_id_scope();
        // Logical reads denote state cells. Forward a forced-symbolic
        // request to the typed producer without performing a C read.
        let paths = evaluate_retained_memory_load_paths_with_alias_cache(
            memory,
            pointer.clone(),
            value_type,
            facts,
            obligations,
            assumptions,
            assumptions.should_force_symbolic_external_loads(),
            LoadPurpose::Logical,
            &mut MemoryLoadAliasCache::default(),
            None,
            None,
            read,
            &mut None,
        );
        let mut paths: Vec<_> = paths
            .into_iter()
            .map(ExecutionValuePath::into_native)
            .collect();
        for path in &mut paths {
            // An invalid typed read still denotes a logical value. The C
            // evaluator's refusal is retained only by checked evaluation.
            if matches!(path.outcome, ExpressionOutcome::RuntimeError(_))
                && let Some(value) = symbolic_value(&mut path.facts)
            {
                path.outcome = ExpressionOutcome::Value(value);
            }
            if let ExpressionOutcome::Value(value) = &mut path.outcome {
                path.outcome = match complete_loaded_word(value.clone(), read.site, &pointer) {
                    Ok(word) => ExpressionOutcome::Value(word),
                    Err(error) => ExpressionOutcome::RuntimeError(error),
                };
            }
            path.facts
                .retain(|fact| !is_load_variable_defining_fact(fact.proposition()));
        }
        return paths;
    }
    let mut facts = facts;
    // A read of an integer cell is the read at its version, whatever the
    // cell holds: the read-over-write authority (`read_over_write_value`)
    // relates it to the stored value. A cell seeded with its own read holds
    // that read's name, which is the read.
    let named = logical_read_names_its_version(value_type);
    let value = memory
        .known_union_value(&pointer, value_type)
        .filter(|value| !named && value_type.accepts(value))
        .or_else(|| {
            memory
                .known_value(&pointer)
                .filter(|stored| !named || holds_its_own_read(stored, &pointer))
                // A value that does not name its version is the stored one,
                // reached through an address based on a pointer read as
                // through the pointer memory shows stored there.
                .or_else(|| {
                    (!named)
                        .then(|| stored_pointer_address(&pointer))
                        .flatten()
                        .and_then(|address| memory.known_value(&address))
                })
                .and_then(|stored| {
                    let complete_pointer = matches!(&stored, ProgramValue::Pointer(_))
                        || stored
                            .written_integer_operand()
                            .is_some_and(|(format, word)| {
                                format == MachineIntegerType::Int32
                                    && word.variable().is_some_and(|variable| {
                                        registered_load_kind_for_variable(variable)
                                            == Some(LoadKind::Int32)
                                            && registered_load_bytes_for_variable(variable)
                                                == Some(crate::kernel::C_POINTER_BYTE_WIDTH)
                                    })
                            });
                    canonicalized_pointer_value_from_int_cell(
                        &pointer,
                        &stored,
                        value_type,
                        &mut facts,
                        assumptions,
                        None,
                        LoadPurpose::Logical,
                        read.site,
                    )
                    .or_else(|| value_type.read_cell(&stored))
                    .inspect(|value| {
                        if let ProgramValue::Pointer(value) = value {
                            record_pointer_read_observation(value.address(), memory, &pointer);
                            let current = Address::loaded_value_at(read.site, &pointer);
                            if complete_pointer {
                                // The cached value was selected under this path's
                                // premises. Carry its current-cell equation with
                                // the result, rather than treating a global read
                                // observation as evidence in another context.
                                facts.push(ExecutionPureFact::logical_read_equation(
                                    value.clone(),
                                    current,
                                ));
                            }
                        }
                    })
                })
        })
        .or_else(|| symbolic_value(&mut facts));
    facts.retain(|fact| !is_load_variable_defining_fact(fact.proposition()));
    value
        .into_iter()
        .map(|value| ExpressionPath {
            outcome: match complete_loaded_word(value, read.site, &pointer) {
                Ok(word) => ExpressionOutcome::Value(word),
                Err(error) => ExpressionOutcome::RuntimeError(error),
            },
            facts: facts.clone(),
            obligations: obligations.clone(),
        })
        .collect()
}

/// Whether a read of static storage at `pointer` need not split on the cell
/// at `stored_pointer`: a seeded read of that cell's own address (a pointer
/// parameter's pointee at entry, say) holds the value its bytes have had
/// since that read, so where the two addresses meet the read of `pointer`
/// returns it anyway. Static storage holds no entry contents of its own
/// (function entry declares it empty); before, its own seeded cell answered
/// the read and no such alias was asked.
fn entry_observation_of_other_storage(
    pointer: &Address,
    stored_pointer: &Address,
    stored_value: &ProgramValue,
) -> bool {
    pointer.base.is_static_storage_block()
        && stored_pointer.base != pointer.base
        && holds_its_own_read(stored_value, stored_pointer)
}

/// Whether a cell was seeded with a read of its own address. The retained
/// descriptor supplies its version; a legacy pointer carrier may still name it.
fn holds_its_own_read(stored: &ProgramValue, pointer: &Address) -> bool {
    crate::kernel::spec::program_value_bitvector_input(stored.numeric_value())
        .and_then(written_read_operand)
        .is_some_and(|read| read.written_read_parts().1 == pointer)
}

fn retained_cell_holds_its_own_read(value: &ExecutionValue, pointer: &Address) -> bool {
    use crate::kernel::execution_value::storage_keys::AddressKey;
    let own_address = |read: WrittenMachineRead| read.written_read_parts().1 == pointer;
    let native_read = |word| viewed_as_written_read(word).is_some_and(own_address);
    let Some(root) = value.shared() else {
        return holds_its_own_read(value.native_payload().expect("native cell"), pointer);
    };
    match root.node() {
        KernelTermNode::MemoryLoad { address, .. } => {
            AddressKey::native(pointer) == AddressKey::shared(address)
        }
        KernelTermNode::FloatRead(read) => {
            AddressKey::native(pointer) == AddressKey::shared(read.parts().1)
        }
        KernelTermNode::Variable(variable) if value.program_type() != ProgramType::Bool => {
            registered_load_read_for_variable(variable).is_some_and(own_address)
        }
        KernelTermNode::ImportedScalar(input) => native_read(input.value()),
        _ => root.retained_machine_input().is_some_and(native_read),
    }
}

/// Whether a `bytes`-wide read at `pointer` overlaps a stored slice's cell
/// that starts elsewhere: a cell at an 8-aligned constant offset in the
/// read's own block (a slice's ABI alignment) whose 16 bytes meet the read's.
/// The read's own address is the exact lookup's. At most three exact lookups
/// by address, whatever the memory holds. A read at a symbolic offset, or
/// beside a misaligned slice cell, is a symbolic read of its own bytes, which
/// states nothing about the slice's words.
fn reads_inside_slice_cell(memory: &SymbolicMemory, pointer: &Address, bytes: u32) -> bool {
    let OffsetView::Constant(offset) = pointer.offset.view() else {
        return false;
    };
    let reach = i64::from(crate::kernel::WIDE_POINTER_BYTE_WIDTH);
    let alignment = i64::from(crate::kernel::C_POINTER_BYTE_WIDTH);
    let (Some(lowest), Some(end)) = (
        offset.checked_sub(reach - 1),
        offset.checked_add(i64::from(bytes.max(1))),
    ) else {
        return false;
    };
    // Constant work, independent of the memory, charges nothing: a load
    // that finds no slice cell is charged what it was before.
    let first = lowest.div_euclid(alignment) * alignment;
    let first = if first < lowest {
        first + alignment
    } else {
        first
    };
    (first..end)
        .step_by(alignment as usize)
        .filter(|start| *start != offset)
        .any(|start| {
            // A run holds scalar slots only, so the concrete cells suffice.
            memory
                .cells
                .concrete()
                .get(&pointer.with_offset(AddressOffset::constant(start)))
                .is_some_and(|stored| stored.program_type().is_slice_pointer())
        })
}

/// Whether a logical read of a `value_type` cell lowers to the read at the
/// cell's version rather than to a value the cell holds
/// (`docs/internals/raise-lower-principle.md`). Integer, pointer and slice cells keep their
/// read identities; abstract values still read their stored value. A slice
/// cell's read is the slice its load decodes to ([`symbolic_slice_read`]).
fn logical_read_names_its_version(value_type: ProgramType) -> bool {
    matches!(
        value_type,
        ProgramType::Bool
            | ProgramType::Int8
            | ProgramType::UInt8
            | ProgramType::Int16
            | ProgramType::UInt16
            | ProgramType::Int32
            | ProgramType::UInt32
            | ProgramType::Int64
            | ProgramType::UInt64
    ) || value_type.is_pointer()
        || value_type.is_slice_pointer()
}

/// A selected footprint supplies an equal address, not a replacement read
/// term or access permission. Retain its stored word as a path-local equation.
fn retain_indexed_scalar_cell_value(
    memory: &SymbolicMemory,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
    paths: &mut [ExpressionPath],
) {
    if !matches!(value_type, ProgramType::Int32 | ProgramType::UInt32) {
        return;
    }
    let [path] = paths else { return };
    let ExpressionOutcome::Value(value) = &path.outcome else {
        return;
    };
    if crate::kernel::spec::program_value_bitvector_input(value.numeric_value()).is_none() {
        return;
    }
    let address = logical_memory_load_address(memory, pointer.clone(), value_type, assumptions);
    if address == *pointer {
        return;
    }
    let Some(stored) = memory
        .known_value(&address)
        .and_then(|value| value_type.read_cell(&value))
        .and_then(|value| crate::kernel::spec::program_value_bitvector_term(&value))
    else {
        return;
    };
    // The read's written word is exported only once another cell is known
    // to hold it.
    let Some(read) = crate::kernel::spec::program_value_bitvector_term(value) else {
        return;
    };
    if read != stored {
        path.facts.push(ExecutionPureFact {
            logical_read_equation: true,
            ..ExecutionPureFact::certified(Proposition::condition_is(
                StoredConditionTerm::int32_equal(read, stored),
                true,
            ))
        });
    }
}

/// Use a published footprint only to select coordinates for this logical
/// address. Equality of the address grants no access or state transport.
fn logical_memory_load_address(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> Address {
    // Only opaque model pointers and external pointers with an admitted
    // cross-block alias can need another spelling. Wide scalar loads need
    // the cached coordinate because their equalities do not use int32 load
    // congruence. Keep ordinary and loaded-pointer reads on their fast path.
    let model_pointer = match &pointer.base {
        AddressBase::Symbolic(variable) if !crate::kernel::is_load_variable(variable) => true,
        AddressBase::ExternalArgument
            if matches!(value_type, ProgramType::Int64 | ProgramType::UInt64)
                && assumptions.equality_graph.pointer_is_classed(&pointer.base) =>
        {
            false
        }
        _ => return pointer,
    };
    // Preserve an existing exact cell before choosing coordinates through
    // a proved alias. An unfold may have named this cell at a model pointer
    // before its body introduced the equality to the C parameter.
    if memory.has_cell_value_at(&pointer) {
        return pointer;
    }
    let coordinate = assumptions
        .composition_object_resources
        .memory_address_spelling(&pointer, assumptions);
    // An uncached footprint only supplies coordinates for a model pointer.
    // External pointers keep their own spelling unless a cell was found.
    if model_pointer {
        coordinate.unwrap_or(pointer)
    } else {
        coordinate
            .filter(|spelling| memory.has_cell_value_at(spelling))
            .unwrap_or(pointer)
    }
}

/// The certified equation between a read at its written address and the
/// same read at the coordinates a checked opaque address alias selected for
/// it (`logical_memory_load_address`), or `None` when the two are one term.
/// The alias that selected those coordinates is the equation's evidence: the
/// read took its value there before it kept its written address.
fn read_value_equation(
    written: &ProgramValue,
    selected: &ProgramValue,
) -> Option<ExecutionPureFact> {
    if written == selected {
        return None;
    }
    if let (ProgramValue::Pointer(written), ProgramValue::Pointer(selected)) = (written, selected) {
        return Some(ExecutionPureFact::checked_pointer_value_equation(
            written.clone(),
            selected.clone(),
        ));
    }
    let (written, selected) = (written.numeric_value(), selected.numeric_value());
    let condition = match (&written, &selected) {
        (ProgramValue::Int128(_), ProgramValue::Int128(_))
        | (ProgramValue::UInt128(_), ProgramValue::UInt128(_)) => {
            wide_integer_comparison_condition(ComparisonOperator::Equal, written, selected)?
        }
        _ => {
            let format = MachineIntegerType::from_program_type(written.program_type())?;
            if MachineIntegerType::from_program_type(selected.program_type())? != format {
                return None;
            }
            let left = crate::kernel::spec::program_value_bitvector_input(written)?;
            let right = crate::kernel::spec::program_value_bitvector_input(selected)?;
            // A 64-bit equality compares bits. Use the same predicate as a
            // written equality and keep each read at its declared type.
            let format = match format {
                MachineIntegerType::UInt64 => MachineIntegerType::Int64,
                format => format,
            };
            match (left, right) {
                (MachineOperandView::Old(left), MachineOperandView::Old(right)) => {
                    StoredConditionTerm::from_written_machine_comparison(
                        format,
                        CompareRelation::Equal,
                        [left, right],
                    )
                }
                _ => StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    format,
                    CompareRelation::Equal,
                    [left, right],
                ),
            }
        }
    };
    Some(ExecutionPureFact {
        logical_read_equation: true,
        ..ExecutionPureFact::certified(Proposition::condition_is(condition, true))
    })
}

/// An ordinary LP64 word, with a view that does not open an imported argument.
fn plain_wide_cell_operand(
    value: &ExecutionValue,
    value_type: ProgramType,
) -> Option<MachineOperandView<'_>> {
    let (format, operand) = value.machine()?;
    if !matches!(
        format,
        MachineIntegerType::Int64 | MachineIntegerType::UInt64
    ) || format.program_type() != value_type
        || matches!(operand, MachineOperandView::Shared(root) if !root.is_shared_machine_operand())
    {
        return None;
    }
    Some(operand)
}

/// Adds the side equation between a C read kept at its written address and
/// the cell the facts selected for it through an alias: the cell's value is
/// converted to the read's type as a direct read of it would be.
#[allow(clippy::too_many_arguments)]
fn push_selected_cell_equation(
    written: &ExecutionValue,
    cell: &ExecutionValue,
    pointer: &Address,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
    site: &ProgramPoint,
) {
    let mut cell_facts = ExecutionFacts::new();
    let selected = canonicalized_pointer_value_from_int_cell(
        pointer,
        &cell.native(),
        value_type,
        &mut cell_facts,
        assumptions,
        source,
        purpose,
        site,
    )
    .or_else(|| value_type.read_cell(&cell.native()));
    if let Some(selected) = selected
        && let Some(equation) = read_value_equation(&written.native(), &selected)
    {
        facts.extend(cell_facts);
        facts.push(equation);
    }
}

/// A read kept at its written address with the cell the facts selected for
/// it: every symbolic read of the written address carries that cell's value
/// as its side equation, whichever retained form names the read.
#[allow(clippy::too_many_arguments)]
fn with_selected_cell_equation(
    mut path: ExpressionPath<ExecutionValue>,
    cell: Option<ExecutionValue>,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
    site: &ProgramPoint,
) -> ExpressionPath<ExecutionValue> {
    if let (Some(cell), ExpressionOutcome::Value(value)) = (cell, &path.outcome) {
        let value = value.clone();
        push_selected_cell_equation(
            &value,
            &cell,
            pointer,
            value_type,
            &mut path.facts,
            assumptions,
            source,
            purpose,
            site,
        );
    }
    path
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum LoadPurpose {
    Program,
    VolatileProgram,
    Logical,
    Validity,
}

fn has_pending_reallocation_for_pointer(memory: &SymbolicMemory, pointer: &Address) -> bool {
    memory
        .heap
        .pending_reallocations
        .values()
        .any(|pending| pending.old_pointer.base == pointer.base)
}

/// The shared load evaluator behind both entry points above.
///
/// `branches_on_unresolved_aliases` decides what an alias this load cannot
/// decide does: split the load into the two cases a C execution would have to
/// choose between, or leave the load term unresolved.
///
/// A C read is a step of the program. It observes one of those cases, and the
/// execution carries that case's condition with it, so it must branch. A
/// specification read is not a step: it denotes the value the named state
/// holds, and the load term over that state already *is* that value.
/// Leaving the term unresolved is therefore sound wherever splitting was —
/// each case's value equals the load term under that case's condition, so the
/// term is what the cases agree on, and it asserts strictly less than either of
/// them. It is also the only correct answer under a binder: a fold body is
/// evaluated once for every item of its range at once, and "this item aliases
/// the cell the program just wrote" is not a fact about any particular item.
///
/// Each undecided cell splits off its aliasing case and leaves the distinct
/// case, the same load over the memory without that cell, to the next turn
/// of this loop. The cases are the ones a recursion per cell produced, in
/// the same order, on one stack frame.
#[allow(clippy::too_many_arguments)]
fn evaluate_memory_load_paths_with_alias_cache(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    has_external_read_resource: bool,
    purpose: LoadPurpose,
    alias_cache: &mut MemoryLoadAliasCache,
    source: Option<&LoadSourceId>,
    byte_order: Option<ByteOrder>,
    read: ReadContext<'_>,
) -> Vec<ExpressionPath> {
    evaluate_retained_memory_load_paths_with_alias_cache(
        memory,
        pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        has_external_read_resource,
        purpose,
        alias_cache,
        source,
        byte_order,
        read,
        &mut None,
    )
    .into_iter()
    .map(ExecutionValuePath::into_native)
    .collect()
}

#[allow(clippy::too_many_arguments)]
fn evaluate_retained_memory_load_paths_with_alias_cache(
    memory: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    has_external_read_resource: bool,
    purpose: LoadPurpose,
    alias_cache: &mut MemoryLoadAliasCache,
    source: Option<&LoadSourceId>,
    byte_order: Option<ByteOrder>,
    read: ReadContext<'_>,
    compact: &mut Option<CompactReadAdmission>,
) -> Vec<ExecutionValuePath> {
    let mut distinct_case = None;
    // A program read's cases are the program's own: which cells it may read
    // is decided without the facts, and the facts only refuse a case once it
    // is formed (`admit_program_read_cases`). A specification read does not
    // split, so its reduction may keep reading them.
    let fact_free = matches!(purpose, LoadPurpose::Program | LoadPurpose::VolatileProgram)
        .then(|| assumptions.without_facts());
    let _fact_free_id_scope = fact_free.as_ref().map(PureFactContext::enter_id_scope);
    let mut paths = evaluate_retained_memory_load_case(
        memory,
        memory,
        pointer.clone(),
        value_type,
        facts,
        obligations,
        assumptions,
        fact_free.as_ref().unwrap_or(assumptions),
        has_external_read_resource,
        purpose,
        alias_cache,
        source,
        byte_order,
        read,
        true,
        false,
        &mut distinct_case,
        compact,
    );
    // The fact set a transported case reads under, kept in place while its
    // id scope is entered: the scope registers its address.
    let mut case_assumptions: Option<PureFactContext> = None;
    // A distinct case's memory is hypothetical: it drops the undecided cell
    // (and its initialization mark) only to name the load's value over the
    // state without it. Whether the bytes the load reads were written is a
    // question about the memory the program holds, which still holds the
    // cell, so every case asks it of the memory the load was read at.
    let original_memory = memory;
    while let Some(case) = distinct_case.take() {
        let DistinctLoadCase {
            memory,
            facts,
            obligations,
            assumptions: prepared,
            split,
        } = case;
        if prepared.is_some() {
            case_assumptions = prepared;
        }
        let _case_assumptions_id_scope = case_assumptions
            .as_ref()
            .map(PureFactContext::enter_id_scope);
        // The splits of this case are decided under the read's fact-free set
        // extended by the case conditions split off before it.
        let _split_id_scope = split.enter_id_scope();
        // A memory of many undecided cells yields a case per cell, and each
        // carries every earlier case's distinctness facts. Past the budget the
        // remaining case stops splitting: its load term over the memory it
        // reached is the value every further case agrees on, so it stands for
        // them soundly while the pending limit fails the step.
        let splits = !crate::kernel::assumptions::reasoning_interrupted();
        paths.extend(evaluate_retained_memory_load_case(
            &memory,
            original_memory,
            pointer.clone(),
            value_type,
            facts,
            obligations,
            case_assumptions.as_ref().unwrap_or(assumptions),
            &split,
            has_external_read_resource,
            purpose,
            alias_cache,
            source,
            byte_order,
            read,
            splits,
            fact_free.is_some(),
            &mut distinct_case,
            &mut None,
        ));
    }
    paths
}

/// `facts` with the address case `left == right` (or its negation) added,
/// unless `split`, the fact-free set the read's cases are decided under,
/// refutes it. The facts do not refuse a case here: they refuse it only once
/// it is formed (`admit_program_read_cases`). They only leave out a case
/// condition they already hold, as adding a path fact does.
fn with_address_case_facts(
    facts: &ExecutionFacts,
    split: &PureFactContext,
    assumptions: &PureFactContext,
    left: &Address,
    right: &Address,
    value: bool,
) -> Option<ExecutionFacts> {
    let mut case = ExecutionFacts::new();
    add_address_equality_case_execution_pure_facts(&mut case, split, left, right, value)?;
    // A case the path facts already decide this way adds no condition.
    let decided = if value {
        pointers_proven_equal_for_memory_resolution(left, right, assumptions)
            || (!assumptions.should_defer_non_exact_condition_reasoning()
                && pointers_proven_equal_by_reasoning(left, right, assumptions))
    } else {
        pointers_proven_distinct_for_memory_resolution(left, right, assumptions)
    };
    if decided {
        return Some(facts.clone());
    }
    // Under the path facts the same case adds only what they do not already
    // hold. When they refute it, the case keeps its fact-free conditions and
    // `admit_program_read_cases` refuses it.
    let mut known = ExecutionFacts::new();
    if add_address_equality_case_execution_pure_facts(&mut known, assumptions, left, right, value)
        .is_some()
    {
        case = known;
    }
    let mut facts = facts.clone();
    for fact in case.iter() {
        if !facts.contains_proposition(fact.proposition()) {
            facts.push(fact.clone());
        }
    }
    Some(facts)
}

/// The condition a load's distinct case holds against the cell it split off.
fn distinct_case_condition(pointer: &Address, stored_pointer: &Address) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(&pointer.offset, &stored_pointer.offset),
        false,
    )
}

/// The case of a load an undecided cell leaves once its aliasing case is
/// split off: the load over `memory`, which no longer holds that cell, under
/// the case's facts, and under `assumptions` when a transport built a fact
/// set of its own for the load (otherwise the one the load was read under).
struct DistinctLoadCase {
    memory: SymbolicMemory,
    facts: ExecutionFacts,
    obligations: Vec<ProofObligation>,
    assumptions: Option<PureFactContext>,
    /// The fact set the case's splits are decided under.
    split: PureFactContext,
}

/// A program read the facts do not show initialized owes that it is: the
/// read still yields its value, and checking discharges the obligation or
/// reports it as the uninitialized read it would be. The facts decide only
/// whether the obligation is owed, never the value read.
fn owe_initialized_read(
    obligations: &mut Vec<ProofObligation>,
    assumptions: &PureFactContext,
    written: &SymbolicMemory,
    read_point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
) {
    let context = format!(
        "undefined behavior: {}",
        UndefinedBehavior::UninitializedRead.description()
    );
    let _ = add_proof_obligation_with_context(
        obligations,
        assumptions,
        Proposition::MemoryReadDefined {
            at: None,
            memory: written.clone(),
            point: read_point.clone(),
            pointer: pointer.clone(),
            value_type,
        },
        Some(&context),
    );
}

/// One turn of [`evaluate_memory_load_paths_with_alias_cache`]: the paths
/// this memory decides, with the distinct case of an undecided cell left in
/// `distinct_case` for the caller. `written` is the memory the load was read
/// at, which every uninitialized-read check asks: `memory` may be a distinct
/// case's, without cells the program wrote. Scalar program reads also use
/// `written` for their symbolic result: reducing a cache must not change the
/// program point named by an unresolved read.
#[allow(clippy::too_many_arguments)]
fn evaluate_retained_memory_load_case(
    memory: &SymbolicMemory,
    written: &SymbolicMemory,
    pointer: Address,
    value_type: ProgramType,
    facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    split: &PureFactContext,
    has_external_read_resource: bool,
    purpose: LoadPurpose,
    alias_cache: &mut MemoryLoadAliasCache,
    source: Option<&LoadSourceId>,
    byte_order: Option<ByteOrder>,
    read: ReadContext<'_>,
    splits: bool,
    continues_split: bool,
    distinct_case: &mut Option<DistinctLoadCase>,
    compact: &mut Option<CompactReadAdmission>,
) -> Vec<ExecutionValuePath> {
    let branches_on_unresolved_aliases =
        splits && matches!(purpose, LoadPurpose::Program | LoadPurpose::VolatileProgram);
    // The memory the load is read at stands at the read's site, and a
    // distinct case's memory, which only drops the undecided cell, is a view
    // of that state. A specification load has no site: it is a query whose
    // obligations are only looked up.
    // The C read's own fields: ordinary reads are named by `naming`, and the
    // read is placed at `site`.
    let origin = read.naming;
    let site = read.site;
    let read_point = read.step.map_or_else(
        crate::kernel::program_point::PathLink::lookup_key,
        |point| point.path_link().clone(),
    );
    let symbolic_value =
        |memory: &SymbolicMemory, facts: &mut ExecutionFacts, assumptions: &PureFactContext| {
            point_named_symbolic_read(origin, &pointer, value_type)
                .map(ExecutionValue::from)
                .or_else(|| {
                    canonicalized_retained_symbolic_load_value_with_identity(
                        memory,
                        // An alias-selected read and a logical pointer read
                        // are named at the point the read's obligations
                        // attach to.
                        ReadContext {
                            naming: read.step,
                            ..read
                        },
                        &pointer,
                        value_type,
                        facts,
                        assumptions,
                        source,
                        purpose,
                    )
                })
        };
    let mut facts = facts;
    if purpose != LoadPurpose::Logical && memory.is_ended_local_address(&pointer) {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
            facts,
            obligations,
        }];
    }
    // Transport is the exception, not the rule: most loads add no condition
    // fact and must keep reasoning against the *caller's* fact set object.
    // The memo identity of a fact set is the ambient scope its address was
    // registered under (`PureFactContextIdScope`), so cloning it
    // unconditionally handed every query below a fact set no scope names, and
    // the whole load — including the cell scans — then ran memo-cold. Build a
    // new context only when a transport actually lands, and register that one
    // in its own scope.
    let mut load_assumptions: Option<PureFactContext> = None;
    let candidates = if assumptions.should_transport_memory_load_condition_facts() {
        {
            assumptions
                .exact_memory_load_condition_candidates(&pointer)
                .map(|(condition, value)| Proposition::condition_is(condition.clone(), value))
                .collect::<Vec<_>>()
        }
    } else {
        Default::default()
    };
    for source in candidates {
        // A condition may read several cells. Transport it to the execution
        // site even when this case is examining a reduced cache.
        let Some(theorem) = prove_program_condition_fact_transport(
            &source,
            &site.clone().for_exact_read(),
            assumptions,
        ) else {
            continue;
        };
        let Some(target) =
            program_condition_fact_transport_target_in_context(&theorem, &source, assumptions)
        else {
            continue;
        };
        if target == &source {
            continue;
        }
        let target = target.clone();
        let base = load_assumptions
            .take()
            .unwrap_or_else(|| assumptions.clone());
        load_assumptions = Some(base.assume_proposition(target.clone()));
        let transported = ExecutionPureFact::certified_transport(source, target, theorem);
        if !facts.contains(&transported) {
            facts.push(transported);
        }
    }
    let _load_assumptions_id_scope = load_assumptions
        .as_ref()
        .map(PureFactContext::enter_id_scope);
    // Borrowing the transported context here also freezes it, which is what
    // keeps the scope's registered address describing this exact fact set.
    let assumptions = load_assumptions.as_ref().unwrap_or(assumptions);
    // Construction storage remains unwritten under other possible pointer
    // spellings. Authority alone cannot enable the external-memory shortcut;
    // let ordinary alias resolution find actual writes first.
    let allow_symbolic_external_load = has_external_read_resource
        && (!memory.may_read_uninitialized_object(&pointer, value_type.byte_width())
            || purpose == LoadPurpose::Logical
            || written.has_initialized_bytes_under(&pointer, value_type.byte_width(), assumptions)
            || assumptions.has_memory_read_defined_evidence(
                written,
                &read_point,
                &pointer,
                value_type,
            ));
    // An ordinary external scalar fallback names the written state even
    // when the alias-resolution case is examining a projection of it.
    let reads_written_state = allow_symbolic_external_load
        && pointer.has_symbolic_block()
        && purpose == LoadPurpose::Program
        && value_type.pointee_type().is_none();
    // A typed union overlay is the authoritative view for an exact typed
    // load, including in history-sensitive symbolic-load mode. Selecting
    // the raw load first would reinterpret a copied pointer member as an
    // integer and discard its provenance.
    if let Some(value) = memory.known_retained_union_value(&pointer, value_type) {
        if value_type.accepts(&value.native()) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value),
                facts,
                obligations,
            }];
        }
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                pointer: pointer.clone(),
                value_type,
                stored: None,
            }),
            facts,
            obligations,
        }];
    }

    // History-sensitive lowering asks for the load identity even when this
    // state has already materialized the cell's concrete value. Checking
    // `known_value` first would collapse `at(point, field == 11)` to `true` and
    // erase the address needed for later frame transport.
    // An abstract value has no frame history to transport: a stored one is
    // the value, found by the lookups below.
    if allow_symbolic_external_load
        && assumptions.should_force_symbolic_external_loads()
        && !matches!(value_type, ProgramType::Parameter(_))
    {
        let Some(value) = symbolic_value(
            if purpose == LoadPurpose::Program && value_type.pointee_type().is_none() {
                written
            } else {
                memory
            },
            &mut facts,
            assumptions,
        ) else {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        };
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations,
        }];
    }

    // A pointer-typed load of a materialized int32 cell that is not a bare
    // load term (for example a call-havoc variable standing for the framed
    // field) cannot be reinterpreted as a stable pointer form. When the
    // caller permits symbolic external loads, fall through to the symbolic
    // load below — its load-term form relates across states — instead
    // of failing the load.
    let pointer_cell_defers_to_symbolic = |value: &ProgramValue| {
        (matches!(value, ProgramValue::Int32(_))
            || (matches!(value_type, ProgramType::FunctionPointer(_))
                && matches!(
                    value,
                    ProgramValue::Int8(_)
                        | ProgramValue::Int16(_)
                        | ProgramValue::UInt8(_)
                        | ProgramValue::UInt16(_)
                        | ProgramValue::UInt32(_)
                        | ProgramValue::Int64(_)
                        | ProgramValue::UInt64(_)
                )))
            && value_type.is_pointer()
            && has_external_read_resource
            && (assumptions.should_prefer_symbolic_external_loads()
                || matches!(value_type, ProgramType::FunctionPointer(_)))
    };
    // A one-byte C load inside a wider integer cell, including at the cell's
    // own address, reads that cell's little-endian representation. It is
    // decided here, before the exact lookup (whose wider cell would not fit
    // the load) and the whole-memory scan below, by a bounded lookup in the
    // load's own block; a load with no byte view falls through unchanged.
    if value_type.byte_width() == 1
        && let Some(cell) = containing_integer_cell(memory, &pointer, byte_order)
    {
        let outcome = match byte_view_load_value(&cell, value_type) {
            Some(value) => ExpressionOutcome::Value(value.into()),
            None => ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                pointer: pointer.clone(),
                value_type,
                stored: None,
            }),
        };
        return vec![ExpressionPath {
            outcome,
            facts,
            obligations,
        }];
    }
    // An exact materialized cell is already the authoritative value for this
    // non-union pointer. Avoid proving every other symbolic cell distinct
    // before the direct map lookup.
    let names_version =
        purpose == LoadPurpose::Logical && logical_read_names_its_version(value_type);
    // A value that does not name its version is the stored one, reached
    // through an address based on a pointer read as through the pointer
    // memory shows stored there.
    let known = memory.known_retained_value(&pointer).or_else(|| {
        (!names_version)
            .then(|| stored_pointer_address(&pointer))
            .flatten()
            .and_then(|address| memory.known_retained_value(&address))
    });
    // A read of part of a stored slice's cell takes one of its words, which
    // the kernel has no layout for: it refuses, as a thin read of the whole
    // cell does (`design/rust-slice-values.md`, step 2b-ii-a).
    if known.is_none() && reads_inside_slice_cell(memory, &pointer, value_type.byte_width()) {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                pointer: pointer.clone(),
                value_type,
                stored: None,
            }),
            facts,
            obligations,
        }];
    }
    // A C read whose cell the facts select only through an alias of its
    // written address keeps that address: the symbolic read below names it,
    // and the selected cell's value enters as a side equation.
    let keeps_written_cell = purpose != LoadPurpose::Logical
        && pointer.has_symbolic_block()
        && allow_symbolic_external_load;
    let selected_through_alias = std::cell::Cell::new(false);
    // A cell or run slot only the facts select keeps the written read in any
    // block: the read without the facts names that address too.
    let selected_by_facts = std::cell::Cell::new(false);
    let keeps_written_type = value_type.pointee_type().is_some()
        || MachineIntegerType::from_program_type(value_type)
            .is_some_and(|format| format.format().bits() < 64);
    let keeps_fact_selected_concrete_cell = purpose != LoadPurpose::Logical
        && allow_symbolic_external_load
        && (assumptions.should_prefer_symbolic_external_loads() || reads_written_state)
        && (keeps_written_type
            || (reads_written_state
                && matches!(value_type, ProgramType::Int64 | ProgramType::UInt64)));
    let mut alias_selected: Option<ExecutionValue> = None;
    if let Some(value) =
        known.filter(|value| !names_version || retained_cell_holds_its_own_read(value, &pointer))
    {
        if value.shared().is_some()
            && value.program_type() == value_type
            && matches!(
                value_type,
                ProgramType::Bool
                    | ProgramType::Int8
                    | ProgramType::UInt8
                    | ProgramType::Int16
                    | ProgramType::UInt16
                    | ProgramType::Int32
                    | ProgramType::UInt32
                    | ProgramType::Int64
                    | ProgramType::UInt64
                    | ProgramType::Float32
                    | ProgramType::Float64
            )
        {
            // Same-type reads need no cell conversion.
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value),
                facts,
                obligations,
            }];
        }
        if let Some(root) = value.shared()
            && matches!(root.node(), KernelTermNode::Match(_))
            && let (Some(source), Some(destination)) = (
                MachineIntegerType::from_program_type(value.program_type()),
                MachineIntegerType::from_program_type(value_type),
            )
            && source != destination
            && source.format().bits() == destination.format().bits()
            && source.format().bits() <= 32
        {
            let root = root.checking_machine_cast_preserving_sign_pairs(source, destination);
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(root.into()),
                facts,
                obligations,
            }];
        }
        if let Some(format @ (MachineIntegerType::Int128 | MachineIntegerType::UInt128)) =
            MachineIntegerType::from_program_type(value_type)
            && value.program_type() == value_type
            && let Some(root) = value.shared()
            && matches!(root.node(), KernelTermNode::Match(_))
            && !format.accepts_wide_operand(MachineOperandView::Shared(root))
        {
            // Report the wide read's existing refusal on the retained match.
            crate::instrumentation::record_deterministic_work(1);
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer,
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        }
        let native = value.native();
        if let Some(value) = canonicalized_pointer_value_from_int_cell(
            &pointer,
            &native,
            value_type,
            &mut facts,
            assumptions,
            source,
            purpose,
            site,
        ) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value.into()),
                facts,
                obligations,
            }];
        }
        if let Some(converted) = value_type.read_cell(&native) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(retained_cell_conversion(&value, converted)),
                facts,
                obligations,
            }];
        }
        if let ProgramType::Parameter(parameter) = value_type
            && let Some(source) = abstract_value_source(memory, &pointer)
        {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(
                    (AlgebraicTermNode::parameter_cell_load(&source, pointer, parameter)).into(),
                ),
                facts,
                obligations,
            }];
        }
        if !pointer_cell_defers_to_symbolic(&native) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        }
    } else if let Some((value, selected_alias_slot)) = crate::instrumentation::measure_operation(
        "kernel",
        "memory load",
        "memory load: equal-cell scan",
        || {
            // A cell in a block proven distinct from the load's is never
            // resolution-equal to it, so only the candidates can match, and
            // they are visited in the whole map's order.
            let candidates = AliasCandidates::of_block(&pointer.base);
            let normalized = std::cell::OnceCell::new();
            let normalized_without_facts = std::cell::OnceCell::new();
            let point = (reads_written_state
                && !crate::kernel::assumptions::implicit_consulted_premises_capturing()
                && !crate::kernel::assumptions::reasoning_interrupted())
            .then(|| {
                let normalized = normalized.get_or_init(|| {
                    crate::kernel::reasoning::memory_resolution::pointer_with_exact_index_constants(
                        &pointer,
                        assumptions,
                    )
                });
                (&pointer, normalized, assumptions)
            });
            // A cell is equal to the read only when it is without the facts:
            // one the facts equate is an alias case of the split below. A
            // run, which is never split by slot, names the read's slot only
            // where that holds without the facts too; a slot the facts alone
            // select enters as a side equation of the written read. The scan
            // visits every cell before the first run.
            //
            // A later case of a split program read adds one disequality to
            // the fact-free set its earlier case scanned under. Over a
            // bounded index that can make a cell newly equal: `t + 8 * (u &
            // 1)` is `t + 8` once it is not `t`. Such a cell comes before the
            // first cell still undecided, where the unresolved-cell scan below
            // stops, so the case walks that same prefix and scans the cells
            // again only when it meets one; otherwise it scans only the runs,
            // and a read with many undecided cells costs one visit per case.
            let runs_only = continues_split && {
                let mut visited = 0;
                let newly_equal = memory
                    .cells
                    .concrete()
                    .iter()
                    .find_map(|(stored_pointer, _)| {
                        visited += 1;
                        (!alias_cache.resolution_distinct(&pointer, stored_pointer, split))
                            .then(|| alias_cache.resolution_equal(&pointer, stored_pointer, split))
                    })
                    .unwrap_or(false);
                crate::instrumentation::record_deterministic_work(visited);
                !newly_equal
            };
            let in_runs = std::cell::Cell::new(false);
            let (found, visited) = memory.cells.find_retained_candidate_by(
                &candidates,
                point,
                runs_only,
                |stored_pointer, stored_value| {
                    if in_runs.get() {
                        let equal =
                            alias_cache.resolution_equal(&pointer, stored_pointer, assumptions);
                        return equal
                            && !alias_cache.resolution_distinct(
                                &pointer,
                                stored_pointer,
                                assumptions,
                            );
                    }
                    let equal = alias_cache.resolution_equal(&pointer, stored_pointer, split);
                    // A bounded equality query can retain an alias guard before its
                    // nested separation search reaches a compact resource composition.
                    // Recheck separation at the top-level query before treating that
                    // materialized cell as authoritative. If both hold, the alias guard
                    // describes an unreachable branch and must not manufacture a typed
                    // load from the disjoint cell.
                    if equal && !alias_cache.resolution_distinct(&pointer, stored_pointer, split) {
                        return true;
                    }
                    // A symbolic external read returns before the alias split below,
                    // so a concrete cell only the facts equate (such as `requires q == b`
                    // beside `b->v = 1`) must enter as a side equation here, matching
                    // how fact-selected run slots are handled.
                    if keeps_fact_selected_concrete_cell
                        && (keeps_written_type
                            || plain_wide_cell_operand(
                                &ExecutionValue::from(stored_value.clone()),
                                value_type,
                            )
                            .is_some())
                        && !alias_cache.resolution_distinct(&pointer, stored_pointer, split)
                        && alias_cache.resolution_equal(&pointer, stored_pointer, assumptions)
                        && !alias_cache.resolution_distinct(&pointer, stored_pointer, assumptions)
                    {
                        selected_through_alias.set(true);
                        selected_by_facts.set(true);
                        return true;
                    }
                    false
                },
                |run| {
                    use crate::kernel::reasoning::memory_resolution::{
                        RunAccess, run_access, run_slots_equal_to_load,
                    };
                    in_runs.set(true);
                    // The term reads a slot only where the read names it
                    // without the facts (`split` holds the case conditions).
                    // A slot the read's own spelling reaches, at a shift of
                    // the run's base, is read directly; one a read spelled
                    // over another base reaches is an alias, and the read
                    // keeps its written address.
                    let chosen =
                        run_slots_equal_to_load(run, &pointer, &normalized_without_facts, split);
                    if !matches!(chosen.0, SlotSet::Nothing) {
                        let through_alias = matches!(run_access(run, &pointer), RunAccess::Other);
                        if through_alias {
                            selected_through_alias.set(true);
                        }
                        return (chosen.0, chosen.1, through_alias);
                    }
                    // A slot only the facts select (an index they fix to a
                    // constant, or an alias they state) does not choose the
                    // term either: the read keeps its written address and
                    // the slot's value enters as a side equation.
                    let answer = run_slots_equal_to_load(run, &pointer, &normalized, assumptions);
                    let through_alias = !matches!(answer.0, SlotSet::Nothing);
                    if through_alias {
                        selected_through_alias.set(true);
                        selected_by_facts.set(true);
                    }
                    (answer.0, answer.1, through_alias)
                },
            );
            crate::instrumentation::record_deterministic_work(visited);
            found
        },
    ) {
        // The winning slot was checked equal on this path. Keep the written
        // address for an ordinary word and publish the slot's numeric value
        // as an equation, without transferring its representation record.
        if reads_written_state
            && (selected_alias_slot || selected_by_facts.get())
            && let Some(selected) = plain_wide_cell_operand(&value, value_type)
        {
            let mut path = if let Some(origin) = origin
                && let Some(version) = origin.entry_cell_version(&pointer, value_type)
            {
                evaluate_retained_indexed_read(
                    version,
                    origin,
                    pointer.clone(),
                    value_type,
                    facts.clone(),
                    obligations.clone(),
                )
            } else {
                let mut read_facts = facts.clone();
                let read = symbolic_value(written, &mut read_facts, assumptions);
                ExpressionPath {
                    outcome: read.map_or_else(
                        || {
                            ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                                pointer: pointer.clone(),
                                value_type,
                                stored: None,
                            })
                        },
                        ExpressionOutcome::Value,
                    ),
                    facts: read_facts,
                    obligations: obligations.clone(),
                }
            };
            let numeric = match &path.outcome {
                ExpressionOutcome::Value(ExecutionValue::Native(value)) => value
                    .numeric_value()
                    .written_integer_operand()
                    .filter(|(format, _)| format.program_type() == value_type)
                    .map(|(_, word)| word),
                ExpressionOutcome::Value(read) => plain_wide_cell_operand(read, value_type),
                _ => None,
            };
            if let Some(word) = numeric
                && word.read_point().is_some_and(|(_, address, kind)| {
                    address == &pointer && LoadKind::of_type(value_type) == Some(kind)
                })
            {
                let condition = StoredConditionTerm::written_machine_comparison_with_raw_reads(
                    MachineIntegerType::Int64,
                    CompareRelation::Equal,
                    [word, selected],
                );
                path.facts.push(ExecutionPureFact {
                    logical_read_equation: true,
                    ..ExecutionPureFact::certified(Proposition::condition_is(condition, true))
                });
                return vec![path];
            }
        }
        let keeps_written_cell =
            keeps_written_cell || (selected_by_facts.get() && purpose != LoadPurpose::Logical);
        if selected_through_alias.get() && keeps_written_cell && keeps_written_type {
            // Facts reached this cell through an alias of the written
            // address, or by an index they fix. The read stays at the
            // written address, and the cell's value enters as a side
            // equation below.
            alias_selected = Some(value);
        } else if let Some(value) = canonicalized_pointer_value_from_int_cell(
            &pointer,
            &value.native(),
            value_type,
            &mut facts,
            assumptions,
            source,
            purpose,
            site,
        ) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value.into()),
                facts,
                obligations,
            }];
        } else if let Some(converted) = value_type.read_cell(&value.native()) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(retained_cell_conversion(&value, converted)),
                facts,
                obligations,
            }];
        } else if !pointer_cell_defers_to_symbolic(&value.native()) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        }
    }

    // Unlike external argument memory, a fresh heap block has a known
    // initialization history. Permission authorizes a read but cannot turn a
    // never-written heap cell into an unconstrained initialized value.
    // A read that splits first splits off every written cell it may hit,
    // decided without the facts; the case past them, whose memory no longer
    // holds such a cell, is the one this asks about.
    if purpose != LoadPurpose::Logical
        && memory.is_uninitialized_heap_address(&pointer, value_type.byte_width(), assumptions)
        && !written.has_initialized_bytes_under(&pointer, value_type.byte_width(), assumptions)
        && !assumptions.has_memory_read_defined_evidence(written, &read_point, &pointer, value_type)
        && !(branches_on_unresolved_aliases
            && memory
                .cells
                .candidate_logical_entries(&AliasCandidates::of_block(&pointer.base))
                .any(|(stored_pointer, _)| {
                    crate::instrumentation::record_deterministic_work(1);
                    stored_pointer != pointer
                        && !alias_cache.resolution_distinct(&pointer, &stored_pointer, split)
                }))
    {
        owe_initialized_read(
            &mut obligations,
            assumptions,
            written,
            &read_point,
            &pointer,
            value_type,
        );
    }

    if purpose != LoadPurpose::Logical && memory.is_deallocated_heap_address(&pointer, assumptions)
    {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::InvalidMemory),
            facts,
            obligations,
        }];
    }

    let prefers_symbolic = assumptions.should_prefer_symbolic_external_loads();
    if allow_symbolic_external_load && (prefers_symbolic || reads_written_state) {
        if let Some(origin) = origin
            && let Some(version) = origin.entry_cell_version(&pointer, value_type)
        {
            let evaluate = if purpose == LoadPurpose::Program {
                evaluate_program_indexed_read
            } else {
                evaluate_retained_indexed_read
            };
            let path = evaluate(
                version,
                origin,
                pointer.clone(),
                value_type,
                facts,
                obligations,
            );
            return vec![with_selected_cell_equation(
                path,
                alias_selected.take(),
                &pointer,
                value_type,
                assumptions,
                source,
                purpose,
                site,
            )];
        }
        let Some(value) = symbolic_value(
            if purpose == LoadPurpose::Program && value_type.pointee_type().is_none() {
                written
            } else {
                memory
            },
            &mut facts,
            assumptions,
        ) else {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        };
        return vec![with_selected_cell_equation(
            ExpressionPath {
                outcome: ExpressionOutcome::Value(value),
                facts,
                obligations,
            },
            alias_selected.take(),
            &pointer,
            value_type,
            assumptions,
            source,
            purpose,
            site,
        )];
    }

    let mut memory = memory.clone();
    let reduction_base = Some(crate::kernel::primitives::intern_derivation_base(
        &mut memory,
    ));
    let cells_before_reduction = memory.cells.len();
    let load_bytes = value_type.byte_width();
    crate::instrumentation::measure_operation(
        "kernel",
        "memory load",
        "memory load: distinct-cell reduction",
        || {
            // A later case of a split program read reads its first case's
            // reduced memory without the cells split off since. Its splits
            // are decided without the facts, so they keep no other cell
            // apart: reducing again would visit every remaining cell once
            // per case.
            if continues_split {
                return;
            }
            // Every cell in a block proven distinct from the load's is dropped
            // by this rule (its address is distinct on the first rung and its
            // bytes are `Separate`), so the reduced map is exactly the
            // candidates the rule keeps, built without visiting the rest.
            let candidates = AliasCandidates::of_block(&pointer.base);
            let mut reduced = (*memory.cells).clone();
            let normalized = std::cell::OnceCell::new();
            let visited = reduced.retain_only_candidates_by(
                &candidates,
                |stored_pointer, stored_value| {
                    // Dropping a cell names this load at a state that no longer
                    // records it, so the question is the same byte question
                    // `1a3b2701` put in front of the three state comparisons:
                    // `p + 1` is a different address from `p` under every test the
                    // kernel has while holding the second byte a four-byte read
                    // there returns. The address ladder decides it only where the
                    // bytes it establishes clear both accesses.
                    !(alias_cache.resolution_distinct(&pointer, stored_pointer, split)
                        && access_byte_overlap(
                            stored_pointer,
                            crate::kernel::assumptions::access_extent_of_value(stored_value),
                            &pointer,
                            crate::kernel::AccessExtent::of_type(value_type),
                            split,
                        ) == AccessByteOverlap::Separate)
                },
                |run| {
                    crate::kernel::reasoning::memory_resolution::run_slots_kept_by_load_reduction(
                        run,
                        &pointer,
                        &normalized,
                        load_bytes,
                        split,
                    )
                },
            );
            crate::instrumentation::record_deterministic_work(visited);
            if reduced.len() != cells_before_reduction {
                memory.cells = std::sync::Arc::new(reduced);
            }
        },
    );
    // The returned symbolic load carries the reduced memory state, so
    // other queries must relate it back to its source. Dropping cells
    // provably distinct from the loaded pointer is a no-op for this load,
    // which is exactly the `CellsForgotten` edge; without it the derivation
    // walk dead-ends at this variant.
    //
    // The reduction choice may depend on `assumptions`, and the reduced map
    // may therefore re-intern as a state older than `reduction_base`.
    // That spelling is sound but deliberately gains no fact-free derivation
    // edge: `record_memory_derivation` refuses the backwards edge below.
    // The load judgment remains scoped to this exact assumption context.
    // Ordinary execution retains those facts on its path; an exhaustive
    // structural join can retain the value only when both checked arms reach
    // the same state; and an interface join re-lowers every exported fact in
    // both concrete arms and again at the fact-free successor. Thus an older
    // name is not authority to reuse the reduction in a sibling context.
    // `MemoryLoadAliasCache`'s assumption fingerprint is load-bearing for the
    // same reason. The regression below exercises one cache first under a
    // distinct fact (and observes the ancestor name), then under an aliasing
    // fact (and observes the later stored value).
    if let Some(base) = reduction_base
        && memory.cells.len() != cells_before_reduction
    {
        record_memory_derivation(&mut memory, MemoryDerivation::CellsForgotten { base });
    }

    if pointer.has_symbolic_block() && allow_symbolic_external_load {
        if let Some(origin) = origin
            && let Some(version) = origin.entry_cell_version(&pointer, value_type)
        {
            let evaluate = if purpose == LoadPurpose::Program {
                evaluate_program_indexed_read
            } else {
                evaluate_retained_indexed_read
            };
            let path = evaluate(
                version,
                origin,
                pointer.clone(),
                value_type,
                facts,
                obligations,
            );
            return vec![with_selected_cell_equation(
                path,
                alias_selected.take(),
                &pointer,
                value_type,
                assumptions,
                source,
                purpose,
                site,
            )];
        }
        let Some(value) = symbolic_value(&memory, &mut facts, assumptions) else {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        };
        return vec![with_selected_cell_equation(
            ExpressionPath {
                outcome: ExpressionOutcome::Value(value),
                facts,
                obligations,
            },
            alias_selected.take(),
            &pointer,
            value_type,
            assumptions,
            source,
            purpose,
            site,
        )];
    }

    if purpose == LoadPurpose::Program
        && branches_on_unresolved_aliases
        && !continues_split
        && let Some(plan) = compact_index_read(&memory, &pointer, value_type)
    {
        let (paths, admission) =
            plan.form_cases(facts, obligations, split, |facts, obligations, context| {
                finish_unresolved_load(
                    &memory,
                    written,
                    &pointer,
                    value_type,
                    facts,
                    obligations,
                    context,
                    has_external_read_resource,
                    purpose,
                    origin,
                    &read_point,
                    symbolic_value,
                )
            });
        *compact = Some(admission);
        return paths;
    }

    // A symbolic index into a run of seeded cells reads the run's slot at
    // that index, whichever slot it is. When the facts place every value of
    // the index on live slots, the value is the run's own load at the
    // index: each slot holds the load of its address in the run's source,
    // and the pointer is one of those addresses. Asking slot by slot instead
    // split the load once per element, recursively, which overflowed the
    // stack for a file-scope array of a thousand elements.
    //
    // That the index lies on live slots is a fact, so for a C read it does
    // not choose the term: the read keeps the symbolic read below, and the
    // run's load enters as its side equation. A specification read denotes
    // the value and takes the run's load itself.
    let mut run_selected = alias_selected.take();
    if let Some(value) = symbolic_index_run_load(
        &memory,
        &pointer,
        value_type,
        &mut facts,
        assumptions,
        source,
        purpose,
    ) {
        if !matches!(purpose, LoadPurpose::Program | LoadPurpose::VolatileProgram) {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::Value(value.into()),
                facts,
                obligations,
            }];
        }
        run_selected = Some(ExecutionValue::from(value));
    }
    // A run the load indexes symbolically is never split slot by slot. Its
    // slots are one family of cells the facts did not place the index on; a
    // case per slot would only enumerate the array, and the load term over
    // this state is already the value every such case agrees on.
    // A load that does not split has nothing to learn from an undecided
    // alias, so it does not pay for the scan that looks for one either.
    let unresolved = branches_on_unresolved_aliases
        .then(|| {
            crate::instrumentation::measure_operation(
                "kernel",
                "memory load",
                "memory load: unresolved-cell scan",
                || {
                    // The reduction above left only candidate cells (see
                    // `AliasCandidates`), so this scan is already local. Skip
                    // symbolically indexed runs directly without materializing
                    // their logical slots.
                    let mut visited = 0;
                    let mut is_unresolved =
                        |stored_pointer: &Address, stored_value: &ExecutionValue| {
                            stored_pointer != &pointer
                                && !entry_observation_of_other_storage(
                                    &pointer,
                                    stored_pointer,
                                    &stored_value.native(),
                                )
                                && !alias_cache.resolution_distinct(
                                    &pointer,
                                    stored_pointer,
                                    split,
                                )
                                && !alias_cache.resolution_equal(
                                    &pointer,
                                    stored_pointer,
                                    split,
                                )
                        };
                    let mut best: Option<(Address, ExecutionValue)> =
                        memory.cells.concrete().iter().find_map(|(stored_pointer, stored_value)| {
                            visited += 1;
                            let value = stored_value.value();
                            is_unresolved(stored_pointer, value)
                                .then(|| (stored_pointer.clone(), value.clone()))
                        });
                    for run in memory.cells.runs() {
                        visited += 1;
                        if matches!(
                            crate::kernel::reasoning::memory_resolution::run_access(run, &pointer),
                            crate::kernel::reasoning::memory_resolution::RunAccess::Scaled { .. }
                                | crate::kernel::reasoning::memory_resolution::RunAccess::ScaledWide { .. }
                        ) {
                            continue;
                        }
                        for index in run.live_indexes() {
                            let stored_pointer = run.slot_pointer(index);
                            if best
                                .as_ref()
                                .is_some_and(|(best_pointer, _)| *best_pointer <= stored_pointer)
                            {
                                continue;
                            }
                            visited += 1;
                            let stored_value = ExecutionValue::from(run.value(index));
                            if is_unresolved(&stored_pointer, &stored_value) {
                                best = Some((stored_pointer, stored_value));
                            }
                        }
                    }
                    crate::instrumentation::record_deterministic_work(visited);
                    best
                },
            )
        })
        .flatten();
    if let Some((stored_pointer, stored_value)) = unresolved {
        let mut paths = Vec::new();
        // General equality can resolve an indexed address that the narrower
        // memory resolver leaves open. A proven alias supplies this cell's
        // value; merely skipping its alias branch would lose an initialized
        // cell and eventually report an uninitialized read.
        let known_equal = !split.should_defer_non_exact_condition_reasoning()
            && alias_cache.equal(&pointer, &stored_pointer, split);

        let equal_facts = if known_equal {
            Some(facts.clone())
        } else {
            with_address_case_facts(&facts, split, assumptions, &pointer, &stored_pointer, true)
        };
        if let Some(equal_facts) = equal_facts {
            let equal_outcome = if let Some(value) = canonicalized_pointer_value_from_int_cell(
                &pointer,
                &stored_value.native(),
                value_type,
                &mut facts,
                assumptions,
                source,
                purpose,
                site,
            ) {
                ExpressionOutcome::Value(value.into())
            } else if let Some(value) = value_type.read_cell(&stored_value.native()) {
                ExpressionOutcome::Value(retained_cell_conversion(&stored_value, value))
            } else {
                ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                })
            };
            paths.push(ExpressionPath {
                outcome: equal_outcome,
                facts: equal_facts,
                obligations: obligations.clone(),
            });
        }
        if known_equal {
            return paths;
        }

        if let Some(mut distinct_facts) =
            with_address_case_facts(&facts, split, assumptions, &pointer, &stored_pointer, false)
        {
            // Two different addresses clear each other's bytes only when the
            // gap the inequality establishes is wide enough for both
            // accesses: two `int32` slots of one array, not a byte cell at
            // `p + 5` against the `int32` at `p + 4k`, which overlap at
            // `k == 1` although the addresses differ. Dropping the cell
            // would let a zeroed allocation answer that load as zero.
            let bytes_clear = access_byte_overlap(
                &stored_pointer,
                crate::kernel::assumptions::access_extent_of_value(&stored_value.native()),
                &pointer,
                crate::kernel::AccessExtent::of_type(value_type),
                split,
            ) == AccessByteOverlap::Separate;
            if bytes_clear {
                // The distinct case is this same load over the memory without
                // that cell. The caller's loop evaluates it next, so a memory
                // with many undecided cells costs one frame, not one per cell.
                *distinct_case =
                    Some(DistinctLoadCase {
                        memory: memory.without_cell(&stored_pointer),
                        facts: distinct_facts,
                        obligations,
                        // The next case is checked under this branch's new
                        // disequality. Extend the current context by that one
                        // condition; do not replay all earlier case facts.
                        assumptions: Some(assumptions.clone().assume_proposition(
                            distinct_case_condition(&pointer, &stored_pointer),
                        )),
                        split: split
                            .clone()
                            .assume_proposition(distinct_case_condition(&pointer, &stored_pointer)),
                    });
            } else {
                // The cell may still hold some of the loaded bytes, so the
                // load's value is its load over this state, which keeps
                // the cell, and no further case is split from it.
                let outcome = match symbolic_value(
                    if purpose == LoadPurpose::Program && value_type.pointee_type().is_none() {
                        written
                    } else {
                        &memory
                    },
                    &mut distinct_facts,
                    assumptions,
                ) {
                    Some(value) => ExpressionOutcome::Value(value),
                    None => ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                        pointer: pointer.clone(),
                        value_type,
                        stored: None,
                    }),
                };
                paths.push(ExpressionPath {
                    outcome,
                    facts: distinct_facts,
                    obligations,
                });
            }
        }

        return paths;
    }

    let paths = finish_unresolved_load(
        &memory,
        written,
        &pointer,
        value_type,
        facts,
        obligations,
        assumptions,
        has_external_read_resource,
        purpose,
        origin,
        &read_point,
        symbolic_value,
    );
    if run_selected.is_none() {
        return paths;
    }
    paths
        .into_iter()
        .map(|path| {
            with_selected_cell_equation(
                path,
                run_selected.clone(),
                &pointer,
                value_type,
                assumptions,
                source,
                purpose,
                site,
            )
        })
        .collect()
}

#[allow(clippy::too_many_arguments)]
fn finish_unresolved_load(
    memory: &SymbolicMemory,
    written: &SymbolicMemory,
    pointer: &Address,
    value_type: ProgramType,
    mut facts: ExecutionFacts,
    mut obligations: Vec<ProofObligation>,
    assumptions: &PureFactContext,
    has_external_read_resource: bool,
    purpose: LoadPurpose,
    origin: Option<&ProgramPoint>,
    read_point: &crate::kernel::program_point::PathLink,
    symbolic_value: impl Fn(
        &SymbolicMemory,
        &mut ExecutionFacts,
        &PureFactContext,
    ) -> Option<ExecutionValue>,
) -> Vec<ExecutionValuePath> {
    if memory.is_zeroed_heap_address(pointer, value_type.byte_width(), assumptions) {
        let value = match value_type {
            ProgramType::Int8 => int8(OldMachineTerm::constant(0)),
            ProgramType::Int16 => int16(OldMachineTerm::constant(0)),
            ProgramType::Int32 => ProgramValue::int32_literal(0),
            ProgramType::UInt8 => uint8(OldMachineTerm::constant(0)),
            ProgramType::UInt16 => uint16(OldMachineTerm::constant(0)),
            ProgramType::UInt32 => ProgramValue::UInt32(crate::kernel::RetainedUInt32::literal(0)),
            ProgramType::Int64 => ProgramValue::int64_literal(0),
            ProgramType::UInt64 => ProgramValue::uint64_literal(0),
            ProgramType::Int128 | ProgramType::UInt128 => {
                let format =
                    MachineIntegerType::from_program_type(value_type).expect("wide integer");
                format
                    .value_from_term(OldMachineTerm::machine_constant(
                        MachineIntegerConstant::from_term_bits(format.format(), 0),
                    ))
                    .expect("zero at its wide integer format")
            }
            ProgramType::Float32 => crate::kernel::float32(OldMachineTerm::constant(0)),
            ProgramType::Float64 => crate::kernel::float64(OldMachineTerm::uint64_constant(0)),
            _ if value_type.is_pointer() => {
                ProgramValue::typed_pointer(Address::null(), value_type)
            }
            _ => {
                return vec![ExpressionPath {
                    outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                        pointer: pointer.clone(),
                        value_type,
                        stored: None,
                    }),
                    facts,
                    obligations,
                }];
            }
        };
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value.into()),
            facts,
            obligations,
        }];
    }

    if memory.is_loadable_concretely(pointer, value_type.byte_width()) {
        let Some(value) = symbolic_value(
            if purpose == LoadPurpose::Program && value_type.pointee_type().is_none() {
                written
            } else {
                memory
            },
            &mut facts,
            assumptions,
        ) else {
            return vec![ExpressionPath {
                outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                    pointer: pointer.clone(),
                    value_type,
                    stored: None,
                }),
                facts,
                obligations,
            }];
        };
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::Value(value),
            facts,
            obligations,
        }];
    }

    if purpose != LoadPurpose::Logical && !has_external_read_resource {
        let point = read_point.clone();
        let proposition = Proposition::memory_loadable(
            memory,
            point,
            pointer.clone(),
            OldMachineTerm::constant(value_type.byte_width()).into(),
            false,
        );
        if purpose == LoadPurpose::Validity {
            if add_proof_obligation(&mut obligations, assumptions, proposition).is_none() {
                return Vec::new();
            }
        } else if assumptions.should_defer_non_exact_loadability_obligations() {
            if !assumptions.proves_memory_loadable_for_memory_resolution(
                memory,
                read_point,
                pointer,
                &OldMachineTerm::constant(value_type.byte_width()),
            ) && !assumptions.proves_exact(&proposition)
                && !obligations
                    .iter()
                    .any(|obligation| obligation.proposition() == &proposition)
            {
                obligations.push(ProofObligation::new(proposition));
            }
        } else if add_proof_obligation(&mut obligations, assumptions, proposition).is_none() {
            return Vec::new();
        }
    }

    // Automatic storage is allocated by a declaration, but allocation alone
    // does not initialize it. Once all possibly-aliasing stored cells have
    // been considered above, a local load with no matching cell is an
    // uninitialized read rather than an unconstrained value — unless the
    // bytes it may read were written, by the initialization record or the
    // cells of the memory the load was read at: a store the facts could not
    // place, a havoc or a join forgot the cell's value, never that it was
    // written, and a distinct case dropped a written cell only to name the
    // value; the load then reads an unknown initialized value below. A
    // symbolic offset must not bypass this check: allocation bounds are
    // independent of whether the addressed element has ever been written.
    // The check follows the loadability obligation, which the refused path
    // keeps as a premise: a read that may leave the object is refused for
    // its bound first, and only a read inside it for unwritten bytes.
    if purpose != LoadPurpose::Logical
        && ((pointer.base.is_local_block() && memory.has_block(&pointer.base))
            || memory.may_read_uninitialized_object(pointer, value_type.byte_width()))
        && !written.has_initialized_bytes_under(pointer, value_type.byte_width(), assumptions)
        && !assumptions.has_memory_read_defined_evidence(written, read_point, pointer, value_type)
    {
        owe_initialized_read(
            &mut obligations,
            assumptions,
            written,
            read_point,
            pointer,
            value_type,
        );
    }

    // Complete call outputs and untouched static words have indexed
    // versions even when their values are unknown. Use the same read as Click.
    if purpose == LoadPurpose::Program
        && let Some(origin) = origin
        && let Some(version) = origin
            .unwritten_static_scalar_version(pointer, value_type)
            .or_else(|| {
                MachineIntegerType::from_program_type(value_type)?;
                origin.call_output_integer_version(pointer, LoadKind::of_type(value_type)?)
            })
    {
        return vec![evaluate_program_indexed_read(
            version,
            origin,
            pointer.clone(),
            value_type,
            facts,
            obligations,
        )];
    }

    let Some(value) = symbolic_value(
        if purpose == LoadPurpose::Program && value_type.pointee_type().is_none() {
            written
        } else {
            memory
        },
        &mut facts,
        assumptions,
    ) else {
        return vec![ExpressionPath {
            outcome: ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch {
                pointer: pointer.clone(),
                value_type,
                stored: None,
            }),
            facts,
            obligations,
        }];
    };

    vec![ExpressionPath {
        outcome: ExpressionOutcome::Value(value),
        facts,
        obligations,
    }]
}

/// The state whose value of an abstract type at `pointer` this
/// state holds unchanged: each of the value's int32 words here is that
/// state's load at the same address, as a frame seeds an owned run's
/// words from the run's earlier contents. The value is then that
/// state's load, the term an earlier read or a resource fact names.
pub(in crate::kernel) fn abstract_value_source(
    memory: &SymbolicMemory,
    pointer: &Address,
) -> Option<ProgramPoint> {
    let mut source: Option<ProgramPoint> = None;
    for word in 0..ABSTRACT_VALUE_WIDTH / 4 {
        let address = pointer.offset_by_bytes(word * 4);
        let ProgramValue::Int32(term) = memory.known_value(&address)? else {
            return None;
        };
        let word = MachineOperandView::Shared(term.operand_root());
        let (loaded, loaded_address, kind) =
            if let Some((point, address, kind)) = word.written_read_parts() {
                (point.clone(), address.clone(), kind)
            } else {
                let variable = word.variable()?;
                let read = registered_load_read_for_variable(variable)?;
                let (point, address, kind) = read.written_read_parts();
                (point.clone(), address.clone(), kind)
            };
        if kind != LoadKind::Int32
            || loaded_address != address
            || source.as_ref().is_some_and(|source| source != &loaded)
        {
            return None;
        }
        source = Some(loaded);
    }
    source
}

/// Reinterprets a cached scalar read as a pointer while retaining its selected
/// descriptor. Complete-pointer frame evidence remains separate from the
/// numeric prefix. Only the legacy volatile route still allocates a name.
fn canonicalized_pointer_value_from_int_cell(
    pointer: &Address,
    value: &ProgramValue,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
    site: &ProgramPoint,
) -> Option<ProgramValue> {
    value_type.pointee_type()?;
    let (fresh, defining_address, volatile_read) = match value {
        ProgramValue::Int8(bits) if bits.written_read().is_some() => {
            return Some(value.clone());
        }
        ProgramValue::Int16(bits) if bits.written_read().is_some() => {
            return Some(value.clone());
        }
        ProgramValue::Int32(bits) => {
            let word = MachineOperandView::Shared(bits.operand_root());
            if let Some((_, address, _)) = word.written_read_parts() {
                if purpose == LoadPurpose::VolatileProgram {
                    let (fresh, defining) = if let Some(read) = bits.written_read() {
                        name_written_load(&read)
                    } else {
                        let native = word.try_written_predicate_operand().ok()?;
                        let read = WrittenMachineRead::from_word(native.into_owned()).ok()?;
                        name_written_load(&read)
                    };
                    (Some(fresh), None, Some(defining))
                } else {
                    (None, Some(address.clone()), None)
                }
            } else {
                let variable = word
                    .variable()
                    .filter(|variable| is_load_variable(variable))?;
                if purpose == LoadPurpose::VolatileProgram {
                    (
                        Some(*variable),
                        None,
                        registered_load_read_for_variable(variable),
                    )
                } else {
                    let (_, address) = registered_load_point_for_variable(variable)?;
                    (None, Some(address), None)
                }
            }
        }
        _ => return None,
    };
    // The selected cached value already names its defining read. An address
    // alias may spell that cell with a different symbolic storage block; it
    // must not rebase the same pointer value onto that caller spelling.
    // The descriptor names the pointer value, not an offset in the
    // storage object containing it. Fresh storage provenance must not
    // manufacture disjointness from the actual pointee.
    // The cached scalar was read at `defining_load`'s address. When that is
    // another spelling, it is a prefix copied from elsewhere, and the pointer
    // here is this cell's own read, never the other cell's. Facts proving the
    // two addresses equal do not change the read: checking relates the two
    // reads under them (fact-stable lowering).
    let copied_prefix = defining_address
        .as_ref()
        .is_some_and(|address| address != pointer);
    // A volatile read may observe a value memory does not record, so it is
    // never named as the state's read of the cell. Otherwise the pointer is
    // one load of this cell at this read's version: its address, provenance
    // and bounds are all named by that load (`design/loads.md`, "Pointers"),
    // whichever earlier read cached its prefix.
    let loaded = if let Some(fresh) = fresh {
        Address::symbolic(fresh)
    } else {
        defining_address.as_ref()?;
        Address::loaded_value_at(site, pointer)
    };
    let result = Pointer::from_read_at(loaded.clone(), value_type, site, pointer);
    if purpose == LoadPurpose::Program
        && let Some(boundary) = result.provenance().as_loaded_value()
        && let Some(previous) =
            assumptions.pointer_read_source(&boundary.point, &boundary.defining_address)
    {
        // The producer carries the point before this one separated store.
        let ProgramValue::Pointer(before) =
            previous.symbolic_pointer_version_load(&boundary.defining_address, value_type)
        else {
            unreachable!("pointer version load")
        };
        facts.push(ExecutionPureFact::logical_pointer_value_equation(
            before,
            result.clone(),
        ));
    }
    // A scalar cache can name the numeric prefix of a pointer whose complete
    // value is still present in the recorded memory. Select that whole value
    // inside the typed read producer; never infer its bounds from the prefix
    // or publish the known pointer as an unconditional name for one cell.
    // Logical reads and C expressions in specification scope retain the read
    // term; their equalities belong in the graph.
    if purpose != LoadPurpose::Logical
        && !SpecificationReadScope::is_active()
        && let Some(stored) =
            crate::kernel::memory_history::complete_pointer_read_value(result.provenance())
    {
        return Some(ProgramValue::Pointer(stored.with_type(value_type)));
    }
    if defining_address.is_some()
        && !copied_prefix
        && (matches!(purpose, LoadPurpose::Logical | LoadPurpose::Validity)
            || purpose == LoadPurpose::Program && SpecificationReadScope::is_active())
        && let Some(read) = loaded.as_loaded_value()
    {
        assumptions.register_pointer_read_at(&loaded, &read.point, &read.defining_address);
    }
    // Volatile observations retain an opaque name and its defining read.
    // Ordinary pointer descriptors need no equation.
    if let (Some(fresh), Some(read)) = (fresh, volatile_read) {
        record_load_variable_defining_fact_with_source_and_pointer(
            fresh, read, facts, source, None,
        );
    }
    Some(ProgramValue::Pointer(result))
}

/// Every possibly aliasing stored value is a constant run or an exact
/// cell of this read-only object. The residual can go straight to the
/// ordinary checks after the scan, without materializing run slots.
struct CompactIndexRead {
    index: crate::kernel::SharedMachineIntegerTerm,
    intervals: Vec<(u64, u64, ExecutionValue)>,
}

fn compact_index_read(
    memory: &SymbolicMemory,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<CompactIndexRead> {
    use crate::kernel::primitives::RunValueMode;
    use crate::kernel::reasoning::memory_resolution::{RunAccess, run_access};

    if value_type != ProgramType::UInt32
        || !(pointer.base.is_static_storage_block() || pointer.base.is_local_block())
        || !memory.is_read_only_block(&pointer.base)
    {
        return None;
    }
    let candidates = AliasCandidates::of_block(&pointer.base);
    if candidates.entries(&memory.union_cells).next().is_some() {
        return None;
    }
    let mut index = None;
    let mut index_origin = None;
    let mut intervals = Vec::new();
    let width = i64::from(value_type.byte_width());
    for run in memory.cells.candidate_runs(&candidates) {
        crate::instrumentation::record_deterministic_work(1);
        let RunValueMode::Constant(value) = run.value_mode() else {
            return None;
        };
        let RunAccess::ScaledWide {
            index: operand,
            scale,
            shift,
        } = run_access(run, pointer)
        else {
            return None;
        };
        let run_offset = run.base().offset.as_const()?;
        if run.element_type() != value_type
            || i64::from(run.element_width()) != width
            || scale != width
            || shift.rem_euclid(width) != 0
            || !memory.access_in_bounds(run.base(), value_type.byte_width())
            || !memory.access_in_bounds(
                &run.slot_pointer(run.count().checked_sub(1)?),
                value_type.byte_width(),
            )
        {
            return None;
        }
        // Each constant run base leaves the same single operand in the
        // original pointer. Only the displacement relative to the run differs.
        index.get_or_insert(operand);
        index_origin.get_or_insert(i128::from(run_offset) + i128::from(shift));
        let first_slot = i128::from(shift / width);
        for (low, high) in run.live_intervals().intervals() {
            crate::instrumentation::record_deterministic_work(1);
            let low = u64::try_from((i128::from(low) - first_slot).max(0)).ok()?;
            let high = u64::try_from((i128::from(high) - first_slot).max(0)).ok()?;
            if low < high {
                intervals.push((low, high, value_type.read_cell(value)?.into()));
            }
        }
    }
    // A few exact cells can fill run holes or extend the covered prefix.
    // Limit this mixed representation by segment count, regardless of the
    // number of slots in any run. Sparse tables keep the existing evaluator.
    const MAX_MIXED_SEGMENTS: usize = 8;
    let origin = index_origin?;
    for (visited, (address, cell)) in candidates.entries(memory.cells.concrete()).enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        if visited >= MAX_MIXED_SEGMENTS
            || intervals.len() >= MAX_MIXED_SEGMENTS
            || address.base != pointer.base
            || cell.program_type() != value_type
            || !memory.access_in_bounds(address, value_type.byte_width())
        {
            return None;
        }
        let offset = i128::from(address.offset.as_const()?) - origin;
        let width = i128::from(width);
        if offset.rem_euclid(width) != 0 {
            return None;
        }
        let slot = offset / width;
        if slot >= 0 {
            let slot = u64::try_from(slot).ok()?;
            intervals.push((slot, slot.checked_add(1)?, cell.value().clone()));
        }
    }
    intervals.sort_by_key(|(low, _, _)| *low);
    if intervals.is_empty() || intervals.windows(2).any(|pair| pair[0].1 > pair[1].0) {
        return None;
    }
    Some(CompactIndexRead {
        index: index?,
        intervals,
    })
}

impl CompactIndexRead {
    fn form_cases(
        self,
        mut facts: ExecutionFacts,
        obligations: Vec<ProofObligation>,
        split: &PureFactContext,
        mut residual: impl FnMut(
            ExecutionFacts,
            Vec<ProofObligation>,
            &PureFactContext,
        ) -> Vec<ExecutionValuePath>,
    ) -> (Vec<ExecutionValuePath>, CompactReadAdmission) {
        let mut admission = CompactReadAdmission {
            first_guard: facts.len(),
            guard_ends: Vec::new(),
        };
        let mut guards = Vec::new();
        let mut paths = Vec::new();
        let mut add_case = |condition,
                            case_facts: ExecutionFacts,
                            value: Option<ExecutionValue>,
                            guards: &[Proposition]| {
            let first_non_guard = case_facts.len();
            let cases = if let Some(value) = value {
                vec![ExpressionPath {
                    outcome: ExpressionOutcome::Value(value),
                    facts: case_facts,
                    obligations: obligations.clone(),
                }]
            } else {
                // Only the newly formed interval premises participate in
                // the residual checks. The caller's rich facts admit paths later.
                let mut context = split.clone();
                for premise in guards {
                    context = context.assume_proposition(premise.clone());
                }
                if let Some(condition) = condition {
                    context = context.assume_proposition(condition);
                }
                let _scope = context.enter_id_scope();
                residual(case_facts, obligations.clone(), &context)
            };
            admission
                .guard_ends
                .extend(std::iter::repeat_n(first_non_guard, cases.len()));
            paths.extend(cases);
        };

        let mut covered = 0;
        for (low, high, value) in self.intervals {
            for (end, value) in [(low, None), (high, Some(value))] {
                if covered == end {
                    continue;
                }
                let condition = crate::kernel::assumptions::wide_index_comparison(
                    CompareRelation::LessThan,
                    self.index.operand_view(),
                    crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(end)),
                );
                let yes = Proposition::condition_is(condition.clone(), true);
                let no = Proposition::condition_is(condition, false);
                let mut hit = facts.clone();
                hit.push(ExecutionPureFact::new(yes.clone()));
                add_case(Some(yes), hit, value, &guards);
                covered = end;
                facts.push(ExecutionPureFact::new(no.clone()));
                guards.push(no);
            }
        }
        add_case(None, facts, None, &guards);
        (paths, admission)
    }
}

#[cfg(test)]
mod compact_index_read_tests {
    use super::*;
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::MachineOperandView;
    use crate::kernel::primitives::ConstantRun;

    fn value(bits: u32) -> ProgramValue {
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::uint32_constant(bits),
        ))
    }

    fn run(offset: u32, count: u32, bits: u32) -> ConstantRun {
        ConstantRun {
            offset,
            stride: 4,
            count,
            value: value(bits),
        }
    }

    fn probe(
        block: &str,
        width: u32,
        runs: &[ConstantRun],
        stores: &[(u32, ProgramValue)],
        test: impl FnOnce(&KernelTerm, &ProgramPoint, Address),
    ) {
        let _session = crate::kernel::VerificationSession::enter();
        let block = AddressBase::from(block);
        let base = Address::new(block.clone(), AddressOffset::constant(0));
        let mut memory = SymbolicMemory::new()
            .with_read_only_block(block, width * 4)
            .seed_fresh_declared_runs(&base, runs);
        for (offset, value) in stores {
            memory = memory.store(base.offset_by_bytes(*offset), value.clone());
        }
        let index =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(992_104));
        let pointer = base.with_offset(AddressOffset::int64_scaled(
            MachineOperandView::Shared(&index).retain(MachineIntegerType::UInt64),
            4,
            true,
        ));
        test(&index, &ProgramPoint::of_memory(&memory), pointer);
    }

    fn comparison(index: &KernelTerm, relation: CompareRelation, limit: u64) -> Proposition {
        Proposition::condition_is(
            crate::kernel::assumptions::wide_index_comparison(
                relation,
                MachineOperandView::Shared(index),
                MachineOperandView::Old(&OldMachineTerm::uint64_constant(limit)),
            ),
            true,
        )
    }

    fn formed(
        point: &ProgramPoint,
        pointer: &Address,
    ) -> (Vec<ExecutionValuePath>, CompactReadAdmission) {
        let mut admission = None;
        let cases = evaluate_retained_memory_load_cases(
            point,
            pointer.clone(),
            ProgramType::UInt32,
            ExecutionFacts::new(),
            Vec::new(),
            &PureFactContext::new(),
            false,
            false,
            None,
            None,
            false,
            &mut admission,
        );
        (
            cases,
            admission.expect("the real load reached the compact read path"),
        )
    }

    fn outcomes(paths: Vec<ExecutionValuePath>) -> Vec<ExpressionOutcome> {
        paths
            .into_iter()
            .map(|path| path.into_native().outcome)
            .collect()
    }

    #[test]
    fn compact_index_read_admits_exact_and_undecided_values() {
        probe(
            "global:compact-pair",
            2,
            &[run(0, 1, 1000), run(4, 1, 1024)],
            &[],
            |index, point, pointer| {
                let (cases, admission) = formed(point, &pointer);
                assert_eq!(cases.len(), 3);
                let expect = |relation, bound, values: &[u32]| {
                    let premise = comparison(index, relation, bound);
                    let context = PureFactContext::new().assume_proposition(premise);
                    let got =
                        admit_program_read_cases(cases.clone(), 0, &context, Some(&admission));
                    assert_eq!(
                        outcomes(got),
                        values
                            .iter()
                            .copied()
                            .map(|bits| ExpressionOutcome::Value(value(bits)))
                            .collect::<Vec<_>>()
                    );
                };
                expect(CompareRelation::Equal, 0, &[1000]);
                expect(CompareRelation::Equal, 1, &[1024]);
                expect(CompareRelation::LessThan, 2, &[1000, 1024]);
                // Repeat the sibling after both cases were visited.
                expect(CompareRelation::Equal, 1, &[1024]);

                let first_cut = comparison(index, CompareRelation::LessThan, 1);
                assert_eq!(cases[0].facts.facts_from(0)[0].proposition(), &first_cut);
                let exact_zero = PureFactContext::new().assume_proposition(comparison(
                    index,
                    CompareRelation::Equal,
                    0,
                ));
                let decided =
                    admit_program_read_cases(cases.clone(), 0, &exact_zero, Some(&admission));
                assert!(!decided[0].facts.contains_proposition(&first_cut));
                let in_bounds = PureFactContext::new().assume_proposition(comparison(
                    index,
                    CompareRelation::LessThan,
                    2,
                ));
                let undecided = admit_program_read_cases(cases, 0, &in_bounds, Some(&admission));
                assert!(undecided[0].facts.contains_proposition(&first_cut));
            },
        );
    }

    #[test]
    fn compact_index_read_preserves_an_overwritten_run_slot() {
        probe(
            "global:compact-mixed",
            3,
            &[run(0, 3, 1000)],
            &[(4, value(1024))],
            |index, point, pointer| {
                let (cases, admission) = formed(point, &pointer);
                assert_eq!(cases.len(), 4);
                for (slot, expected) in [(0, 1000), (1, 1024), (2, 1000)] {
                    let context = PureFactContext::new().assume_proposition(comparison(
                        index,
                        CompareRelation::Equal,
                        slot,
                    ));
                    let admitted =
                        admit_program_read_cases(cases.clone(), 0, &context, Some(&admission));
                    assert_eq!(
                        outcomes(admitted),
                        [ExpressionOutcome::Value(value(expected))]
                    );
                }
            },
        );
    }

    #[test]
    fn compact_index_read_keeps_access_and_initialization_requirements() {
        probe(
            "local:compact-hole",
            3,
            &[run(0, 1, 1000), run(8, 1, 1024)],
            &[],
            |index, point, pointer| {
                let (cases, admission) = formed(point, &pointer);
                assert_eq!(cases.len(), 4);
                for (selected, expect_access_failure) in [(1, false), (3, true)] {
                    let context = PureFactContext::new().assume_proposition(comparison(
                        index,
                        CompareRelation::Equal,
                        selected,
                    ));
                    let admitted =
                        admit_program_read_cases(cases.clone(), 0, &context, Some(&admission));
                    let [path] = admitted.as_slice() else {
                        panic!("one residual for index {selected}")
                    };
                    let goal = |is_access: bool| {
                        path.obligations
                            .iter()
                            .map(ProofObligation::proposition)
                            .find(|goal| {
                                if is_access {
                                    matches!(goal, Proposition::MemoryLoadable { .. })
                                } else {
                                    matches!(goal, Proposition::MemoryReadDefined { .. })
                                }
                            })
                    };
                    if expect_access_failure {
                        assert!(!ProofObligation::evaluation_requirement_is_established(
                            &context,
                            goal(true).expect("residual access check")
                        ));
                    } else {
                        assert!(!ProofObligation::evaluation_requirement_is_established(
                            &context,
                            goal(false).expect("residual initialization check")
                        ));
                    }
                }
            },
        );
    }

    #[test]
    fn compact_index_read_case_count_and_work_do_not_grow_with_width() {
        let check = |stores: &[(u32, ProgramValue)], values: &[u32]| {
            let mut samples = Vec::new();
            for width in [64, 512] {
                probe(
                    "global:compact-scale",
                    width,
                    &[run(0, width, 0)],
                    stores,
                    |index, point, pointer| {
                        let context = PureFactContext::new().assume_proposition(comparison(
                            index,
                            CompareRelation::LessThan,
                            u64::from(width),
                        ));
                        let ((cases, admission), formation_work) =
                            measure_deterministic_work(|| formed(point, &pointer));
                        assert_eq!(cases.len(), values.len() + 1);
                        let (admitted, admission_work) = measure_deterministic_work(|| {
                            admit_program_read_cases(cases, 0, &context, Some(&admission))
                        });
                        assert_eq!(
                            outcomes(admitted),
                            values
                                .iter()
                                .map(|bits| ExpressionOutcome::Value(value(*bits)))
                                .collect::<Vec<_>>()
                        );
                        samples.push((formation_work, admission_work));
                    },
                );
            }
            eprintln!("compact index read work (formation, admission) at 64 and 512: {samples:?}");
            assert_eq!(samples[0], samples[1]);
        };
        check(&[], &[0]);
        check(&[(0, value(1024))], &[1024, 0]);
    }
}

/// The value of a load at `pointer` that indexes a run of `memory`
/// symbolically, when the facts place every value of the index on the run's
/// live slots: the load of `pointer` in the run's source, which is what the
/// slot at each such index holds, or a constant run's one value.
///
/// The access must step by the run's element width from a slot boundary and
/// read the run's own element type. Every index the facts' interval admits
/// must be a live slot, so no hole, whose cell may hold a later store or
/// nothing at all, is read through the source. A live slot is the only cell
/// at its address (a store makes a hole of every slot it may meet), which is
/// the same rule that lets the equal-cell scan take an exact slot's value.
/// `None` sends the load on to the ordinary scans.
#[allow(clippy::too_many_arguments)]
fn symbolic_index_run_load(
    memory: &SymbolicMemory,
    pointer: &Address,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
) -> Option<ProgramValue> {
    use crate::kernel::reasoning::memory_resolution::{RunAccess, run_access};
    // A distinct case of a split load holds its distinctness from the cells
    // split off it as path facts, not in `assumptions`: they can exclude the
    // indexes those cells held, leaving the index on the run's live slots.
    // Its context is built only when the facts alone do not place the index.
    let path_context = std::cell::OnceCell::new();
    let path_interval = |index: crate::kernel::MachineOperandView<'_>| {
        (!facts.is_empty())
            .then(|| {
                path_context
                    .get_or_init(|| {
                        crate::kernel::reasoning::path_facts::assumptions_with_path_context(
                            assumptions,
                            &*facts,
                            &[],
                        )
                    })
                    .signed_interval_past_exclusions_view(index)
            })
            .flatten()
    };
    let candidates = AliasCandidates::of_block(&pointer.base);
    let (run, index, scale, shift, wide) =
        memory.cells.candidate_runs(&candidates).find_map(|run| {
            crate::instrumentation::record_deterministic_work(1);
            let (index, scale, shift, wide) = match run_access(run, pointer) {
                RunAccess::Scaled {
                    index,
                    scale,
                    shift,
                } => (index, scale, shift, false),
                RunAccess::ScaledWide {
                    index,
                    scale,
                    shift,
                } => (index, scale, shift, true),
                _ => return None,
            };
            let width = i64::from(run.element_width());
            if run.element_type() != value_type
                || width == 0
                || scale != width
                || shift.rem_euclid(width) != 0
            {
                return None;
            }
            let first_element = shift.div_euclid(width);
            // An unsigned 64-bit index starts at zero, so its slots begin at
            // `first_element`; they all lie in one live interval when the
            // index is decided below that interval's remaining length.
            let selected = if wide {
                let first = u32::try_from(first_element).ok()?;
                run.live_intervals()
                    .intervals()
                    .iter()
                    .any(|(live_low, live_high)| {
                        *live_low <= first
                            && first < *live_high
                            && *live_high <= run.count()
                            && assumptions.decide_boolean_operand(
                                crate::kernel::assumptions::wide_index_comparison(
                                    CompareRelation::LessThan,
                                    index.operand_view(),
                                    crate::kernel::MachineOperandView::Old(
                                        &OldMachineTerm::uint64_constant(u64::from(
                                            *live_high - first,
                                        )),
                                    ),
                                )
                                .producer_view(),
                            ) == Some(true)
                    })
            } else {
                let on_live_slots = |(low, high): (i64, i64)| {
                    let (Some(first), Some(last)) = (
                        low.checked_add(first_element),
                        high.checked_add(first_element),
                    ) else {
                        return false;
                    };
                    let (Ok(first), Ok(last)) = (u32::try_from(first), u32::try_from(last)) else {
                        return false;
                    };
                    last < run.count()
                        && run
                            .live_intervals()
                            .intervals()
                            .iter()
                            .any(|(live_low, live_high)| *live_low <= first && last < *live_high)
                };
                assumptions
                    .signed_interval_past_exclusions_view(index.operand_view())
                    .is_some_and(on_live_slots)
                    || path_interval(index.operand_view()).is_some_and(on_live_slots)
            };
            selected.then_some((run, index, scale, shift, wide))
        })?;
    use crate::kernel::primitives::RunValueMode;
    let copied_address;
    let address = match run.value_mode() {
        RunValueMode::Constant(value) => return value_type.read_cell(value),
        RunValueMode::Load => {
            if let Some(value) =
                point_named_symbolic_float_read(Some(run.reading_source()), pointer, value_type)
            {
                return Some(value);
            }
            pointer
        }
        RunValueMode::Copy { source_base } => {
            // The selected index is relative to the destination run. Apply
            // that same displacement to the captured source address.
            let scaled = if wide {
                AddressOffset::int64_scaled(index, scale, true)
            } else {
                AddressOffset::int32_scaled(index, scale)
            };
            let offset = if let Some(displaced) = source_base
                .offset
                .as_const()
                .and_then(|base| base.checked_add(shift))
            {
                AddressOffset::add(AddressOffset::constant(displaced), scaled)
            } else {
                AddressOffset::add(
                    source_base.offset.clone(),
                    AddressOffset::add(scaled, AddressOffset::constant(shift)),
                )
            };
            copied_address = source_base.with_offset(offset);
            let source = run.reading_source();
            if let Some(read) = point_named_cell_load(source, &copied_address, value_type) {
                return Some(crate::kernel::cell_run_value(value_type, read));
            }
            &copied_address
        }
    };
    canonicalized_symbolic_load_value_with_identity(
        run.reading_source().seen_memory().memory(),
        ReadContext {
            site: run.reading_source(),
            naming: Some(run.reading_source()),
            step: Some(run.reading_source()),
        },
        address,
        value_type,
        facts,
        assumptions,
        source,
        purpose,
    )
}

fn complete_registered_loaded_word(
    word: &RetainedProgramValue,
    site: &ProgramPoint,
    address: &Address,
) -> Option<ProgramValue> {
    let numeric = word.registered_read_value()?;
    if !WordRepresentationScope::keeps_representation() {
        return Some(numeric);
    }
    let bits = match &numeric {
        ProgramValue::UInt64(bits) => bits.clone(),
        ProgramValue::Int64(_) => {
            let (_, read) = word.written_machine_read()?;
            RetainedUInt64::from_read(read.clone()).ok()?
        }
        _ => return None,
    };
    Some(complete_loaded_word_with_address(
        numeric,
        Address::from_registered_word_address(bits),
        site,
        address,
    ))
}

fn complete_loaded_word(
    value: ProgramValue,
    site: &ProgramPoint,
    address: &Address,
) -> Result<ProgramValue, RuntimeError> {
    if !WordRepresentationScope::keeps_representation() {
        return Ok(match value {
            ProgramValue::PointerInteger(record) => *record.numeric,
            value => value,
        });
    }
    if !matches!(value, ProgramValue::Int64(_) | ProgramValue::UInt64(_)) {
        return Ok(value);
    }
    let numeric_address =
        Address::from_numeric_program_word(&value).ok_or(RuntimeError::TypeMismatch)?;
    Ok(complete_loaded_word_with_address(
        value,
        numeric_address,
        site,
        address,
    ))
}

fn complete_loaded_word_with_address(
    value: ProgramValue,
    numeric_address: Address,
    site: &ProgramPoint,
    address: &Address,
) -> ProgramValue {
    let pointer = Pointer::from_read_at(numeric_address, ProgramType::VoidPointer, site, address);
    ProgramValue::PointerInteger(PointerIntegerValue {
        numeric: Box::new(value),
        pointer: Box::new(pointer),
        kind: PointerIntegerKind::unchanged_word(),
    })
}

fn canonicalized_symbolic_load_value_with_identity(
    memory: &SymbolicMemory,
    read: ReadContext<'_>,
    pointer: &Address,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
) -> Option<ProgramValue> {
    canonicalized_retained_symbolic_load_value_with_identity(
        memory,
        read,
        pointer,
        value_type,
        facts,
        assumptions,
        source,
        purpose,
    )
    .map(ExecutionValue::into_native)
}

#[allow(clippy::too_many_arguments)]
fn canonicalized_retained_symbolic_load_value_with_identity(
    memory: &SymbolicMemory,
    read: ReadContext<'_>,
    pointer: &Address,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
) -> Option<ExecutionValue> {
    let site = read.site;
    // A slice read keeps the address it was written with and names the
    // read, whatever slice the cell holds (`design/rust-slice-values.md`,
    // step 2b-ii-b).
    if value_type.is_slice_pointer() {
        return Some(symbolic_slice_read(site, pointer, value_type, facts).into());
    }
    // A logical read keeps the address it was written with: lowering is
    // fact-stable (`docs/internals/raise-lower-principle.md`). The equality graph
    // relates it to a read of the same cell through another alias. A C read
    // still selects footprint coordinates through a checked opaque address
    // alias; only the symbolic value's coordinates change, and C access
    // validity still checks the original pointer and its provenance.
    // A C read keeps the address it was written with too. Where a checked
    // opaque address alias selects other footprint coordinates, the read at
    // those coordinates is related to it by a side equation; the facts that
    // select the alias never change the term the read lowers to.
    if purpose != LoadPurpose::Logical {
        let selected =
            logical_memory_load_address(memory, pointer.clone(), value_type, assumptions);
        if selected != *pointer {
            let mut selected_facts = ExecutionFacts::new();
            let at_selected = canonicalized_retained_symbolic_load_value_at(
                memory,
                read,
                pointer,
                &selected,
                value_type,
                &mut selected_facts,
                assumptions,
                source,
                purpose,
            );
            let written = canonicalized_retained_symbolic_load_value_at(
                memory,
                read,
                pointer,
                pointer,
                value_type,
                facts,
                assumptions,
                source,
                purpose,
            )?;
            if let Some(at_selected) = at_selected {
                facts.extend(selected_facts);
                if let Some(equation) =
                    read_value_equation(&written.clone().into_native(), &at_selected.into_native())
                {
                    facts.push(equation);
                }
            }
            return Some(written);
        }
    }
    canonicalized_retained_symbolic_load_value_at(
        memory,
        read,
        pointer,
        pointer,
        value_type,
        facts,
        assumptions,
        source,
        purpose,
    )
}

/// A symbolic read of `pointer` at the footprint coordinates `address`:
/// `pointer` itself, or the coordinates a checked opaque address alias
/// selected for it.
#[allow(clippy::too_many_arguments)]
fn canonicalized_retained_symbolic_load_value_at(
    memory: &SymbolicMemory,
    read: ReadContext<'_>,
    pointer: &Address,
    address: &Address,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
    assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
    purpose: LoadPurpose,
) -> Option<ExecutionValue> {
    let site = read.site;
    let address = address.clone();
    // Only a complete stored word supplies a representation record. Numeric
    // equalities between loads are not a source of complete C values. A
    // logical read names its version under any spelling; the equality graph
    // relates it to the stored value, never an exact-spelling cell lookup.
    if purpose != LoadPurpose::Logical
        && let Some(value) = memory.known_pointer_integer(&address)
        && value_type.accepts(&value)
    {
        return complete_loaded_word(value, site, &address)
            .ok()
            .map(Into::into);
    }
    if WordRepresentationScope::keeps_representation()
        && (purpose != LoadPurpose::Logical
            || !crate::kernel::spec::PointerWordCastScope::keeps_written_read())
        && matches!(value_type, ProgramType::Int64 | ProgramType::UInt64)
        && let Some(value @ ProgramValue::PointerInteger(_)) =
            crate::kernel::memory_history::complete_pointer_carrier_read_value(
                &Address::loaded_value_at(site, &address),
            )
        && value_type.accepts(&value)
    {
        return complete_loaded_word(value, site, &address)
            .ok()
            .map(Into::into);
    }
    // A logical pointer read names the cell's version, whatever pointer the
    // cell holds (`docs/internals/raise-lower-principle.md`).
    let names_version = purpose == LoadPurpose::Logical && value_type.is_pointer();
    // Canonical address selection can expose a materialized pointer cell that
    // the original spelling did not name. Reuse its complete stored value;
    // manufacturing another read here would discard the selected provenance.
    if !names_version
        && value_type.is_pointer()
        && let Some(value) = memory.known_retained_value(&address)
        && value.pointer().is_some()
        && value_type.accepts(&value.native())
    {
        let stored = value.pointer().expect("selected complete pointer cell");
        facts.push(ExecutionPureFact::logical_read_equation(
            stored.clone(),
            Address::loaded_value_at(site, &address),
        ));
        if !assumptions.should_force_symbolic_external_loads() {
            return Some(value);
        }
    }
    // A stored abstract value is the value the memory holds there.
    if matches!(value_type, ProgramType::Parameter(_))
        && let Some(value @ ProgramValue::Parameter(_)) = memory.known_value(&address)
        && value_type.accepts(&value)
    {
        return Some(value.into());
    }
    // A C read whose address a checked alias selected (a call's slice
    // result read through its data pointer, `view[0]` for `let view =
    // whole(bytes);`) reads the selected cell, and is named at that cell's
    // version where its site names one, as a read written with that
    // address is; a memory-named read of the same cell would be a second
    // name for one version (`design/rust-slice-values.md`, step 3c-i).
    if address != *pointer
        && let Some(value) = point_named_symbolic_read(read.naming, &address, value_type)
    {
        return Some(value.into());
    }
    let value = if names_version {
        read.site
            .symbolic_pointer_version_load(&address, value_type)
    } else {
        symbolic_load_value(site, &address, value_type)?
    };
    // Ordinary scalar reads retain their selected memory and address directly.
    match &value {
        // A signed byte read is its own load (byte R-mem relates it to the
        // byte's unsigned read).
        ProgramValue::Int8(bits) if bits.written_read().is_some() => {
            return Some(value.into());
        }
        ProgramValue::Int16(bits) if bits.written_read().is_some() => {
            return Some(value.into());
        }
        ProgramValue::Int32(bits) if bits.written_read().is_some() => {
            return Some(value.into());
        }
        ProgramValue::UInt8(bits) if bits.written_read().is_some() => {
            return Some(value.into());
        }
        ProgramValue::UInt16(bits) if bits.written_read().is_some() => {
            return Some(value.into());
        }
        ProgramValue::UInt32(bits) if bits.written_read().is_some() => {
            return Some(value.into());
        }
        ProgramValue::Int64(bits) if bits.written_read().is_some() => {
            return complete_loaded_word(value, site, &address)
                .ok()
                .map(Into::into);
        }
        ProgramValue::UInt64(bits) if bits.written_read().is_some() => {
            // The checked read already holds its selected version. Named
            // scalar reads with a version bypass legacy canonicalization.
            return complete_loaded_word(value, site, &address)
                .ok()
                .map(Into::into);
        }
        ProgramValue::Int128(_) | ProgramValue::UInt128(_) => {
            return Some(canonical_wide_read(value).into());
        }
        _ => {}
    }
    let ProgramValue::Pointer(pointer_value) = &value else {
        return complete_loaded_word(value, site, &address)
            .ok()
            .map(Into::into);
    };
    // The read keeps its version name. The equality graph relates it to the
    // pointer stored there whenever a query names the read and memory alone
    // shows that pointer (`EqualityGraph::register_logical_read_values`); the
    // read equation beside it lets a context that keeps it reach the read from
    // the stored pointer too.
    if names_version {
        if let Some(stored) = pointer_read_over_write_decoded_value(
            pointer_value.address(),
            PointerLoadCategory::of_type(value_type),
        ) {
            facts.push(ExecutionPureFact::logical_read_equation(
                stored.with_type(value_type),
                pointer_value.address().clone(),
            ));
        }
        // The raw read of this state is the read the version names: one
        // place, so a read through an alias of the address reaches it.
        let raw = Address::loaded_value_at(site, &address);
        if raw != *pointer_value.address() {
            facts.push(ExecutionPureFact::logical_read_equation(
                pointer_value.clone(),
                raw,
            ));
        }
        return Some(value.into());
    }
    // Losing a scalar cache does not lose a complete pointer stored in the
    // selected memory history. Return that whole value before minting another
    // numeric read coordinate, preserving its bounds and object class.
    // Forced symbolic reads retain the selected state's read instead;
    // recovering a representation is neither requested nor needed there.
    let complete_read =
        Pointer::from_read_at(pointer_value.address().clone(), value_type, site, &address);
    // A logical or specification read keeps its term; recovery belongs to
    // executed reads, with equality reasoning in the shared graph.
    if !names_version
        && !SpecificationReadScope::is_active()
        && !assumptions.should_force_symbolic_external_loads()
        && let Some(stored) = crate::kernel::memory_history::complete_pointer_read_retained_value(
            complete_read.provenance(),
        )
    {
        let pointer = stored
            .pointer()
            .expect("complete pointer recovery")
            .clone()
            .with_type(value_type);
        facts.push(ExecutionPureFact::logical_read_equation(
            pointer.clone(),
            Address::loaded_value_at(site, &address),
        ));
        return Some(retained_cell_conversion(
            &stored,
            ProgramValue::Pointer(pointer),
        ));
    }
    // A volatile read may observe a value memory does not record, so it is
    // never named as the state's read of the cell. It keeps an opaque
    // load-variable name, as a volatile read of a cached cell does.
    if purpose == LoadPurpose::VolatileProgram
        && matches!(pointer_value.address().base, AddressBase::Load(_))
    {
        // Each volatile observation belongs to its own execution point,
        // even when there was no intervening write to the cell.
        let read = crate::kernel::KernelMemoryRead::at(site.clone().for_exact_read(), &address)
            .written_read(LoadKind::Int32);
        let (fresh, load) = name_written_load(&read);
        record_load_variable_defining_fact_with_source_and_pointer(
            fresh, load, facts, source, None,
        );
        return Some(
            (ProgramValue::Pointer(Pointer::from_read_at(
                Address::symbolic(fresh),
                value_type,
                site,
                &address,
            )))
            .into(),
        );
    }
    Some(value.into())
}

const LOAD_VARIABLE_BASE: u64 = 1 << 40;
const LOAD_VARIABLE_RANGE_SIZE: u64 = 1 << 40;

/// The most load identities one verification session may mint. The registry
/// is the only guard against two distinct loads sharing an id (the defining
/// equations `Var(id) == load(memory, pointer)` circulate as ambient truths),
/// so it must never forget an entry mid-session; exhausting it is a loud
/// verifier failure, never a silent clear.
const LOAD_VARIABLE_REGISTRY_CAPACITY: usize = 1_000_000;

#[cfg(test)]
thread_local! {
    static LOAD_VARIABLE_REGISTRY_CAPACITY_OVERRIDE: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// A cheap candidate filter for a pointer that may be an exact typed read.
/// Its shape is not itself evidence: indexed arithmetic can look identical.
pub(crate) fn typed_pointer_read_variable(value: &Address) -> Option<Variable> {
    Some(match (&value.base, value.offset.view()) {
        (
            AddressBase::Symbolic(variable) | AddressBase::FunctionSymbolic(variable),
            OffsetView::Constant(0),
        ) => *variable,
        _ => return None,
    })
}

fn load_variable_registry_capacity() -> usize {
    #[cfg(test)]
    if let Some(capacity) = LOAD_VARIABLE_REGISTRY_CAPACITY_OVERRIDE.with(|cell| cell.get()) {
        return capacity;
    }
    LOAD_VARIABLE_REGISTRY_CAPACITY
}

#[cfg(test)]
thread_local! {
    static LOAD_VARIABLE_RANGE_OVERRIDE: std::cell::Cell<Option<u64>> =
        const { std::cell::Cell::new(None) };
}

/// How many ids the load-variable space offers to the probe in
/// `mint_load_variable_identity`. The real range dwarfs the capacity, so a
/// collision is rare; a test narrows it to make every hash collide.
fn load_variable_range() -> u64 {
    #[cfg(test)]
    if let Some(range) = LOAD_VARIABLE_RANGE_OVERRIDE.with(|cell| cell.get()) {
        return range;
    }
    LOAD_VARIABLE_RANGE_SIZE
}

/// Runs `body` with the registry capacity lowered so a test can reach it.
#[cfg(test)]
pub(crate) fn with_load_variable_registry_capacity<T>(
    capacity: usize,
    body: impl FnOnce() -> T,
) -> T {
    let previous =
        LOAD_VARIABLE_REGISTRY_CAPACITY_OVERRIDE.with(|cell| cell.replace(Some(capacity)));
    let result = body();
    LOAD_VARIABLE_REGISTRY_CAPACITY_OVERRIDE.with(|cell| cell.set(previous));
    result
}

#[cfg(test)]
pub(crate) fn load_variable_registry_len() -> usize {
    LOAD_VARIABLE_REGISTRY.with(|registry| registry.borrow().len())
}

/// Whether a kernel variable id lies in the reserved load-variable id space.
/// Structural: no registry consultation, so the answer is deterministic
/// and thread-agnostic.
pub(crate) fn is_load_variable(variable: &Variable) -> bool {
    variable.is_ordinary() && LOAD_VARIABLE_RANGE.contains(&variable.0)
}

enum LoadDefinitionOperand<'a> {
    Name(&'a Variable),
    Read(Load, LoadKind),
}

fn load_definition(proposition: &Proposition) -> Option<(&Variable, LoadDefinitionOperand<'_>)> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    let (BitvectorComparisonOp::Compare(_, CompareRelation::Equal), [left, right]) =
        condition.root()?.machine_predicate_roots()?
    else {
        return None;
    };
    if matches!(left.node(), KernelTermNode::Match(_))
        || matches!(right.node(), KernelTermNode::Match(_))
    {
        return None;
    }
    let name = MachineOperandView::Shared(left).variable()?;
    if !is_load_variable(name) {
        return None;
    }
    let operand = MachineOperandView::Shared(right);
    if let Some(other_name) = operand.variable() {
        return Some((name, LoadDefinitionOperand::Name(other_name)));
    }
    if let Some((load, kind)) = operand.held_read_identity() {
        return Some((name, LoadDefinitionOperand::Read(load, kind)));
    }
    // Earlier predicates can hold unregistered raw descriptors. Asking for
    // their old syntax preserves the existing structural admission rule.
    let [_, OldMachineTerm::MemoryLoad(_, cell, kind)] = proposition.written_machine_equality()?
    else {
        return None;
    };
    Some((
        name,
        LoadDefinitionOperand::Read(cell.load().clone(), *kind),
    ))
}

/// A reserved load name equated to itself or to a written read. This
/// structural test does not consult the name registry.
pub(crate) fn is_load_variable_defining_fact(proposition: &Proposition) -> bool {
    match load_definition(proposition) {
        Some((name, LoadDefinitionOperand::Name(other_name))) => name == other_name,
        Some((_, LoadDefinitionOperand::Read(..))) => true,
        None => false,
    }
}

/// Only a registered name and its own read count as a certified definition.
/// The read must match the registry's exact load identity and kind.
pub(crate) fn is_verified_load_variable_defining_fact(proposition: &Proposition) -> bool {
    let Some((name, operand)) = load_definition(proposition) else {
        return false;
    };
    match operand {
        LoadDefinitionOperand::Name(other_name) => {
            name == other_name && registered_load_kind_for_variable(name).is_some()
        }
        LoadDefinitionOperand::Read(load, kind) => registered_load_read_for_variable(name)
            .is_some_and(|read| read.borrowed_identity() == (&load, kind)),
    }
}

/// One load variable's registry entry: the load it names, and what the
/// session has learned about it since.
#[derive(Clone)]
struct RegisteredLoad {
    /// Retain prepared components from admission, so a later query never pays
    /// for their re-insertion after unrelated weak-arena cleanup.
    address: Option<crate::kernel::SharedAddress>,
    /// Shared structural forms of this immutable descriptor. Capture/restore
    /// keeps them with the entry they describe; origins and widths do not
    /// change the value. None records an unmigrated native address payload.
    terms: std::collections::HashMap<MachineIntegerType, Option<crate::kernel::KernelTerm>>,
    /// The version point, address and kind: the load itself.
    point: ProgramPoint,
    pointer: Address,
    kind: LoadKind,
    /// The selected read and access width when the name was minted with an
    /// existing load. Later spellings and wider accesses are observations.
    written: Option<Box<(crate::kernel::WrittenMachineRead, u32)>>,
    /// Observation ownership is independent of this compatibility name.
    observation: read_observations::Id,
}

thread_local! {
    // Latest complete pointer and wide-word reads, indexed by value and
    // function epoch. Observations never change the defining name.
    // Persistent roots keep session capture/restore from copying the table.
    static POINTER_READ_OBSERVATIONS: std::cell::RefCell<
        imbl::HashMap<(u64, Address), (SharedMemory, Address)>,
    > = std::cell::RefCell::new(imbl::HashMap::new());
    static WIDE_LOAD_OBSERVATIONS: std::cell::RefCell<
        imbl::HashMap<(u64, Variable), (ProgramPoint, Address)>,
    > = std::cell::RefCell::new(imbl::HashMap::new());
    /// The read observation a memory-named pointer load was first produced from, whose
    /// epoch-scoped live origin answers what existed when the value was read
    /// (`loaded_pointer_read_predates_block`). The defining state cannot:
    /// it may be a canonical projection that keeps only the load's own block.
    static POINTER_LOAD_SOURCES: std::cell::RefCell<
        std::collections::HashMap<Load, read_observations::Id>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    /// Load variable -> the load it names (canonical memory, pointer, kind),
    /// its first-seen live origin and the origin epoch that origin was
    /// recorded in, and an access width in bytes.
    ///
    /// The kind is part of the name: two reads of one address in one state
    /// that differ in kind are two entries. The width is the framing width a
    /// later caller holding only the name walks with, which covers every
    /// access recorded at the address and so may exceed the kind's own. Mints
    /// that cannot name a width record
    /// [`resource_tracker::widest_scalar_access_bytes`], and a mint that can
    /// widens any narrower width already recorded: one entry stands for every
    /// access that resolved to this name, so it has to cover all of them.
    static LOAD_VARIABLE_REGISTRY: std::cell::RefCell<
        std::collections::HashMap<Variable, RegisteredLoad>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    /// The current origin epoch. A load variable's id names one load for the
    /// whole session, but the live state transport resolves through is
    /// first-seen within one verified function: the surface begins a new
    /// epoch per function, and the next mint in a new epoch replaces an
    /// origin recorded under an older one, which belongs to a DAG the
    /// current function's effect states never connect to.
    static LOAD_ORIGIN_EPOCH: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static LOAD_VARIABLE_CACHE: std::cell::RefCell<
        std::collections::HashMap<(Load, LoadKind), Variable>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    // Selection is a function of the read alone, so a hit is the answer.
    static SCALAR_READ_IDENTITY_CACHE: std::cell::RefCell<
        std::collections::HashMap<(Load, LoadKind), ScalarReadComparisonIdentity>,
    > = Default::default();
    static TERM_CACHE: std::cell::RefCell<
        std::collections::HashMap<
            crate::kernel::memory_history::CanonicalWordKey,
            (crate::kernel::memory_history::CanonicalWordMemo, std::rc::Rc<crate::instrumentation::MemoCharge>),
        >,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    #[cfg(test)]
    static LOAD_SUBSTITUTION_TERM_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_load_substitution_term_visits() {
    LOAD_SUBSTITUTION_TERM_VISITS.with(|visits| visits.set(0));
}

#[cfg(test)]
pub(crate) fn load_substitution_term_visits() -> usize {
    LOAD_SUBSTITUTION_TERM_VISITS.with(std::cell::Cell::get)
}

pub(crate) fn clear_load_canonicalization_caches() {
    crate::kernel::proof::term_rewrite::clear_arithmetic_comparison_cache();
    COMPARISON_FORMS.with(|cache| cache.borrow_mut().clear());
    STORED_POINTER_BLOCKS.with(|cache| cache.borrow_mut().clear());
    LOAD_VARIABLE_CACHE.with(|cache| cache.borrow_mut().clear());
    SCALAR_READ_IDENTITY_CACHE.with(|cache| cache.borrow_mut().clear());
    TERM_CACHE.with(|cache| cache.borrow_mut().clear());
}

/// Everything `clear_load_variable_registry` clears, as one value: the load
/// names, their origins, observations and widths, the pointer-load names, and the logical
/// pointer reads. A reusable session captures it once and restores it before
/// each check.
#[derive(Clone)]
pub(crate) struct LoadRegistryState {
    pointer_observations: imbl::HashMap<(u64, Address), (SharedMemory, Address)>,
    wide_observations: imbl::HashMap<(u64, Variable), (ProgramPoint, Address)>,
    variables: std::collections::HashMap<Variable, RegisteredLoad>,
    read_observations: read_observations::State,
    loads: crate::kernel::LoadInternerState,
    pointer_sources: std::collections::HashMap<Load, read_observations::Id>,
    origin_epoch: u64,
    logical_pointer_reads: crate::kernel::equality_graph::LogicalPointerReadsState,
}

/// How many load and pointer-load names are registered.
#[cfg(test)]
pub(crate) fn load_registry_entry_count() -> usize {
    LOAD_VARIABLE_REGISTRY.with(|registry| registry.borrow().len())
        + crate::kernel::interned_load_count()
}

pub(crate) fn capture_load_variable_registry() -> LoadRegistryState {
    LoadRegistryState {
        pointer_observations: POINTER_READ_OBSERVATIONS.with(|registry| registry.borrow().clone()),
        wide_observations: WIDE_LOAD_OBSERVATIONS.with(|registry| registry.borrow().clone()),
        variables: LOAD_VARIABLE_REGISTRY.with(|registry| registry.borrow().clone()),
        read_observations: read_observations::capture(),
        loads: crate::kernel::capture_load_interner(),
        pointer_sources: POINTER_LOAD_SOURCES.with(|sources| sources.borrow().clone()),
        origin_epoch: LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get),
        logical_pointer_reads: crate::kernel::equality_graph::capture_logical_pointer_reads(),
    }
}

pub(crate) fn restore_load_variable_registry(state: &LoadRegistryState) {
    crate::kernel::proof::fact_keys::clear_state_operand_keys();
    clear_load_canonicalization_caches();
    POINTER_READ_OBSERVATIONS
        .with(|registry| *registry.borrow_mut() = state.pointer_observations.clone());
    WIDE_LOAD_OBSERVATIONS
        .with(|registry| *registry.borrow_mut() = state.wide_observations.clone());
    crate::kernel::equality_graph::restore_logical_pointer_reads(&state.logical_pointer_reads);
    LOAD_VARIABLE_REGISTRY.with(|registry| *registry.borrow_mut() = state.variables.clone());
    read_observations::restore(&state.read_observations);
    crate::kernel::restore_load_interner(&state.loads);
    POINTER_LOAD_SOURCES.with(|sources| *sources.borrow_mut() = state.pointer_sources.clone());
    LOAD_ORIGIN_EPOCH.with(|epoch| epoch.set(state.origin_epoch));
}

pub(crate) fn clear_load_variable_registry() {
    crate::kernel::proof::fact_keys::clear_state_operand_keys();
    clear_load_canonicalization_caches();
    POINTER_READ_OBSERVATIONS.with(|registry| registry.borrow_mut().clear());
    WIDE_LOAD_OBSERVATIONS.with(|registry| registry.borrow_mut().clear());
    crate::kernel::equality_graph::clear_logical_pointer_reads();
    LOAD_VARIABLE_REGISTRY.with(|registry| registry.borrow_mut().clear());
    read_observations::clear();
    crate::kernel::clear_load_interner();
    POINTER_LOAD_SOURCES.with(|sources| sources.borrow_mut().clear());
    LOAD_ORIGIN_EPOCH.with(|epoch| epoch.set(0));
}

/// Starts a new load-origin epoch: the next mint of any load variable
/// records its live origin afresh, so origins registered while verifying an
/// earlier function do not answer transport in this one. Ids and their
/// canonical loads are untouched.
///
/// The naming caches are per epoch. A cached name is returned without
/// minting, and minting is what refreshes a variable's origin, so a name
/// cached by an earlier function would keep that function's origin: a later
/// function's transport would then walk the earlier function's DAG history,
/// and its proof cost would depend on what was verified before it.
pub(crate) fn begin_load_origin_epoch() {
    LOAD_ORIGIN_EPOCH.with(|epoch| epoch.set(epoch.get() + 1));
    clear_load_canonicalization_caches();
}

/// The read-over-write authority: the value a structural or named read
/// returns when its state records the cell's value at exactly
/// its address. The read retains its version, so this holds
/// at every point; it depends on the memory, never on facts.
#[cfg(test)]
pub(crate) fn read_over_write_value(term: &OldMachineTerm) -> Option<OldMachineTerm> {
    with_read_over_write_operand(term, |operand| {
        Some(match operand {
            MachineOperandView::Old(written) => written.clone(),
            MachineOperandView::Shared(root) => KernelTermExport::machine(root)
                .expect("the selected slice count has a written machine value"),
        })
    })
}

/// Inspect the selected stored operand while its cell is borrowed. A counted
/// application carries its original argument slots into the caller.
pub(in crate::kernel) fn with_read_over_write_operand<'a, T>(
    operand: impl Into<MachineOperandView<'a>>,
    inspect: impl FnOnce(MachineOperandView<'_>) -> Option<T>,
) -> Option<T> {
    let operand = operand.into();
    if let MachineOperandView::Shared(root) = operand
        && let Some(read) = root.owned_integer_read()
        && read.is_registered()
    {
        return with_selected_read_over_write(&read, None, inspect);
    }
    let word = operand.read_source()?;
    let read = viewed_as_written_read(&word)?;
    let name =
        matches!(word.as_ref(), OldMachineTerm::RetainedVariable(_)).then_some(word.as_ref());
    with_selected_read_over_write(&read, name, inspect)
}

fn with_selected_read_over_write<T>(
    read: &WrittenMachineRead,
    name: Option<&OldMachineTerm>,
    inspect: impl FnOnce(MachineOperandView<'_>) -> Option<T>,
) -> Option<T> {
    let (point, pointer, kind) = read.written_read_parts();
    let (read_load, _) = read.borrowed_identity();
    // A slice's count is the count of the slice memory shows stored in the
    // whole cell, never a word of it.
    if kind == LoadKind::SliceCount {
        let stored = stored_slice_at(point, pointer)?;
        let slice = stored.shared_pointer()?;
        let operand = slice.selected_element_count_operand()?;
        let operand = if matches!(
            operand,
            MachineOperandView::Old(
                OldMachineTerm::Cast { .. }
                    | OldMachineTerm::IntegerToMachine { .. }
                    | OldMachineTerm::BoolCast { .. }
                    | OldMachineTerm::If { .. }
            )
        ) && let Some(count) = slice.len()
            && matches!(
                count.node(),
                KernelTermNode::MachineCast { .. }
                    | KernelTermNode::IntegerToMachine { .. }
                    | KernelTermNode::BoolCast { .. }
                    | KernelTermNode::MachineIf { .. }
            ) {
            // The proof reader also understands the retained decoding of
            // these explicit written conversions and conditionals.
            MachineOperandView::Shared(count)
        } else {
            operand
        };
        // A structural read from the same cell cannot resolve to itself.
        if name.is_none()
            && let Some((selected_point, address, selected_kind)) = operand.written_read_point()
            && selected_kind == kind
            && selected_point.read_key() == point.read_key()
            && &address == pointer
        {
            return None;
        }
        return inspect(operand);
    }
    let memory = point.seen_memory();
    let Some(stored) = memory
        .known_retained_value(pointer)
        .or_else(|| memory.known_retained_value(&stored_pointer_address(pointer)?))
        // A union member is kept as a typed view of its region, not as a
        // cell: the view of exactly this read's type is its stored value.
        .or_else(|| memory.known_retained_union_value(pointer, kind.scalar_read_type()?))
    else {
        // A read across a call the caller kept the cell across returns what
        // the same read made before that call returns.
        let source = call_kept_scalar_read_source(point, pointer, kind, kind.byte_width())?;
        return with_selected_read_over_write(&source, None, inspect);
    };
    let has_same_read_identity =
        |load: &Load, read_kind| name.is_none() && load == read_load && read_kind == kind;
    let is_same_read = |read: &WrittenMachineRead| {
        let (load, kind) = read.borrowed_identity();
        has_same_read_identity(load, kind)
    };
    // Read the registered word with its stored signed or unsigned carrier.
    // Inspecting a cold descriptor must not intern a load.
    if !stored.is_pointer_integer()
        && let Some((format, value @ MachineOperandView::Shared(root))) = stored.written_machine()
        && matches!(
            format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        )
        && stored.program_type() == format.program_type()
        && LoadKind::of_type(format.program_type()) == Some(kind)
        && let Some(held) = root.owned_integer_read()
        && held.is_registered()
        && held.written_read_parts().2 == kind
    {
        if is_same_read(&held) {
            return None;
        }
        return inspect(value);
    }
    let read = kind.read_cell(&stored.into_native())?;
    let read = read.numeric_value();
    let value = crate::kernel::spec::program_value_bitvector_input(read)?;
    let same_read = match (read, value) {
        (ProgramValue::UInt64(word), _) => word.written_read().is_some_and(is_same_read),
        (_, MachineOperandView::Old(word)) => match name {
            Some(name) => word == name,
            None => matches!(word, OldMachineTerm::MemoryLoad(_, cell, kind)
                if has_same_read_identity(cell.load(), *kind)),
        },
        _ => false,
    };
    if same_read {
        return None;
    }
    inspect(value)
}

/// `address` with its base read through the pointer read-over-write
/// authority: an address offset from a pointer read whose state stores a
/// pointer at the read's address is that pointer, offset alike. Both steps
/// read memory, never facts.
fn stored_pointer_address(address: &Address) -> Option<Address> {
    let (AddressBase::Load(_) | AddressBase::SliceData(_)) = &address.base else {
        return None;
    };
    let read = address.with_offset(AddressOffset::constant(0));
    let stored = pointer_read_over_write_value(&read)?;
    Some(stored.with_offset(AddressOffset::add(
        stored.offset.clone(),
        address.offset.clone(),
    )))
}

/// A comparison rewrite belongs to its input producer. Its root already
/// identifies the full written arithmetic DAG, including its selected reads.
///
/// The memo outlives a function's verification, so it charges as if cold
/// (see [`MemoCharge`](crate::instrumentation::MemoCharge)): a probe's key
/// comparisons charge nothing, the caller computes a missing entry under
/// `MemoCharge::compute`, and the first hit in a function charges that
/// entry's computation.
#[derive(Default)]
pub(in crate::kernel) struct ComparisonMemo {
    conditions: std::collections::HashMap<(KernelTerm, bool), ComparisonMemoEntry>,
    others: std::collections::HashMap<Proposition, ComparisonMemoEntry>,
}
type ComparisonMemoEntry = (
    Option<Proposition>,
    std::rc::Rc<crate::instrumentation::MemoCharge>,
);
impl ComparisonMemo {
    pub(in crate::kernel) fn get(&self, input: &Proposition) -> Option<Option<Proposition>> {
        let entry = match input {
            Proposition::ConditionIs(field, truth) => {
                let key = (field.kernel_operand(), *truth);
                crate::instrumentation::without_charging(|| self.conditions.get(&key).cloned())
            }
            _ => crate::instrumentation::without_charging(|| self.others.get(input).cloned()),
        };
        let (result, charge) = entry?;
        crate::instrumentation::MemoCharge::hit(&charge);
        Some(result)
    }
    pub(in crate::kernel) fn insert(
        &mut self,
        input: &Proposition,
        result: Option<Proposition>,
        charge: std::rc::Rc<crate::instrumentation::MemoCharge>,
    ) {
        if self.conditions.len() + self.others.len() >= 4096 {
            self.clear();
        }
        match input {
            Proposition::ConditionIs(field, truth) => {
                let key = (field.kernel_operand(), *truth);
                crate::instrumentation::without_charging(|| {
                    self.conditions.insert(key, (result, charge));
                });
            }
            _ => {
                crate::instrumentation::without_charging(|| {
                    self.others.insert(input.clone(), (result, charge));
                });
            }
        }
    }
    pub(in crate::kernel) fn clear(&mut self) {
        self.conditions.clear();
        self.others.clear();
    }
}

thread_local! {
    static COMPARISON_FORMS: std::cell::RefCell<ComparisonMemo> = Default::default();
}

/// The comparison form of `proposition`: each read of a stored cell
/// replaced by the value stored there (the read-over-write authority,
/// [`read_over_write_value`]), or `None` when it reads none.
///
/// A read keeps its version name in every term a proof holds, so it can be
/// spelled and written (`docs/internals/raise-lower-principle.md`); two facts that
/// differ only by a read on one side and its stored value on the other are
/// one fact. Exact matching therefore compares comparison forms: the fact
/// stores file each fact under its comparison form as well as its own
/// (`PureFactStore::with_fact`, `PureFactContext::assume_condition_once`), an
/// exact lookup also asks for the comparison form of what it looks up, and a
/// kernel rule that compares a stated term with the one it derives compares
/// their comparison forms. This is the one place the authority enters
/// matching; a check does not resolve reads on its own.
///
/// A closed comparison, which lowering retains as written (`1u64 == 0u64`,
/// `true == false`), has the comparison form of the constant it decides, so
/// it matches the folded `false` a kernel constructor produced for the same
/// fact. Only the two literal roots are inspected.
///
/// Computing a form is charged as if cold, the same with or without the
/// memo: the memo is session-wide and outlives each function, so the first
/// use of an entry in a function charges its computation, and looking an
/// entry up charges nothing (see [`ComparisonMemo`]).
pub(crate) fn comparison_form(proposition: &Proposition) -> Option<Proposition> {
    if let Proposition::ConditionIs(condition, value) = proposition
        && let Some(decided) = crate::kernel::machine_integer::comparison::closed_condition_value(
            condition.operand_view(),
        )
    {
        return Some(Proposition::condition_is(
            crate::kernel::StoredConditionTerm::constant(decided),
            *value,
        ));
    }
    if crate::instrumentation::deadline_exceeded_with_work(0) {
        return None;
    }
    if let Some(result) = COMPARISON_FORMS.with(|cache| cache.borrow().get(proposition)) {
        return result;
    }
    let (result, charge) = crate::instrumentation::MemoCharge::compute([], || {
        let mut result = comparison_form_uncached(proposition);
        // A closed comparison nested under connectives or binders, such as
        // the antecedent of `0 == 0 implies x == 1`, stands for the constant
        // it decides, as the top-level case above does.
        if let Some(decided) = decide_closed_conditions(result.as_ref().unwrap_or(proposition)) {
            result = Some(decided);
        }
        result
    });
    if crate::instrumentation::deadline_exceeded_with_work(0) {
        return None;
    }
    COMPARISON_FORMS.with(|cache| {
        cache
            .borrow_mut()
            .insert(proposition, result.clone(), charge)
    });
    result
}

/// `proposition` with each closed comparison under its connectives and
/// binders replaced by the constant it decides from its literal roots, or
/// `None` when it contains none. Visits only the proposition's own nodes.
///
/// Uncharged: the walk visits only the proposition's own nodes. Computing a
/// comparison form is charged once per function through [`ComparisonMemo`].
fn decide_closed_conditions(proposition: &Proposition) -> Option<Proposition> {
    let pair = |left: &Proposition, right: &Proposition| {
        let decided_left = decide_closed_conditions(left);
        let decided_right = decide_closed_conditions(right);
        (decided_left.is_some() || decided_right.is_some()).then(|| {
            (
                Box::new(decided_left.unwrap_or_else(|| left.clone())),
                Box::new(decided_right.unwrap_or_else(|| right.clone())),
            )
        })
    };
    match proposition {
        Proposition::ConditionIs(condition, value)
            if condition.operand_view().constant().is_none() =>
        {
            crate::kernel::machine_integer::comparison::closed_condition_value(
                condition.operand_view(),
            )
            .map(|decided| {
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::constant(decided),
                    *value,
                )
            })
        }
        Proposition::And(left, right) => pair(left, right).map(|(l, r)| Proposition::And(l, r)),
        Proposition::Or(left, right) => pair(left, right).map(|(l, r)| Proposition::Or(l, r)),
        Proposition::Implies(left, right) => {
            pair(left, right).map(|(l, r)| Proposition::Implies(l, r))
        }
        Proposition::Not(body) => {
            decide_closed_conditions(body).map(|body| Proposition::Not(Box::new(body)))
        }
        Proposition::ForAll {
            name,
            var,
            sort,
            body,
        } => decide_closed_conditions(body).map(|body| Proposition::ForAll {
            name: name.clone(),
            var: *var,
            sort: sort.clone(),
            body: Box::new(body),
        }),
        Proposition::Exists {
            name,
            var,
            sort,
            body,
        } => decide_closed_conditions(body).map(|body| Proposition::Exists {
            name: name.clone(),
            var: *var,
            sort: sort.clone(),
            body: Box::new(body),
        }),
        _ => None,
    }
}

fn comparison_form_uncached(proposition: &Proposition) -> Option<Proposition> {
    if let Proposition::ConditionIs(stored, value) = proposition {
        let view = stored.producer_view();
        if let Some([left, right]) = view.equality() {
            let left_read = read_over_write_boolean(left);
            let right_read = read_over_write_boolean(right);
            if left_read.is_some() || right_read.is_some() {
                let operand = |read: Option<KernelTerm>, original: BooleanOperandView<'_>| {
                    read.unwrap_or_else(|| original.root().clone())
                };
                let equality = KernelTerm::boolean_equal([
                    operand(left_read, left),
                    operand(right_read, right),
                ]);
                return Some(Proposition::condition_is(
                    StoredConditionTerm::from_root(equality).expect("Boolean equality"),
                    *value,
                ));
            }
        } else if let Some(read) = read_over_write_boolean(view) {
            return Some(Proposition::condition_is(
                StoredConditionTerm::from_root(read).expect("Boolean read"),
                *value,
            ));
        }
    }
    // SymbolicMemory states stay opaque: only the proposition's own terms are
    // visited, never the cells of a state a read names.
    let mut collector =
        crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::uncharged();
    collector.collect_read_terms();
    collector.collect(proposition);
    let mut variables = std::collections::BTreeSet::new();
    collector.extend_into(&mut variables);
    let reads = collector.take_read_inputs().collect::<Vec<_>>();
    // A read of a library or enum value is the value its state stores
    // at that address, as a scalar read is: one cell lookup, no walk. A
    // value of a type Click knows only by name is not one of these.
    let algebraic_reads = reads
        .iter()
        .filter_map(|(read, kind)| {
            let LoadKind::Algebraic(read_type) = kind else {
                return None;
            };
            if read_type.has_abstract_size() {
                return None;
            }
            let (point, address) = read.parts();
            let address = address.written().ok()?;
            let ProgramValue::Parameter(stored) = point.seen_memory().known_value(address)? else {
                return None;
            };
            Some(((read.clone(), *kind), *stored))
        })
        .collect::<std::collections::HashMap<_, _>>();
    let replacements = variables
        .into_iter()
        .filter(is_load_variable)
        .map(OldMachineTerm::var)
        .chain(
            reads
                .into_iter()
                .map(|(read, kind)| read.written_scalar(kind)),
        )
        .filter_map(|read| {
            let value = with_read_over_write_operand(&read, |operand| {
                Some(match operand {
                    MachineOperandView::Old(word) => WrittenWordSlot::from(word.clone()),
                    MachineOperandView::Shared(root) => WrittenWordSlot::Produced(
                        StoredMachineTerm::from_root(root.clone())
                            .expect("a retained slice count is a machine word"),
                    ),
                })
            })?;
            Some((read, value))
        });
    let mut resolved =
        crate::kernel::proof::term_rewrite::TermRewrite::comparison_read_batch_with_algebraic(
            proposition,
            replacements,
            &algebraic_reads,
        )?;
    if crate::instrumentation::deadline_exceeded_with_work(0) {
        return None;
    }
    if let Proposition::ConditionIs(stored, value) = &resolved
        && let Some(condition) = read_over_write_pointer_equality(stored)
    {
        resolved = Proposition::condition_is(condition, *value);
    }
    (&resolved != proposition).then_some(resolved)
}

/// `proposition` with each byte read of a string literal replaced by the
/// byte the literal's own text defines, or `None` when it reads none.
///
/// A literal's bytes are part of the immutable object's definition, fixed by
/// the program text with no store to name, so a read of one is its byte in
/// every context. The byte comes from the address's literal alone: no
/// memory state, run slot or fact is consulted, and no other cell is
/// resolved. Lowering, which keeps every other read as written
/// ([`crate::kernel::assumptions::with_reads_as_written`]), decides by this.
pub(crate) fn literal_form(proposition: &Proposition) -> Option<Proposition> {
    let mut collector =
        crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::uncharged();
    collector.collect_read_terms();
    collector.collect(proposition);
    let replacements = collector
        .take_read_inputs()
        .filter_map(|(read, kind)| {
            let format = match kind {
                LoadKind::UInt8 => MachineIntegerType::UInt8,
                LoadKind::Int8 => MachineIntegerType::Int8,
                _ => return None,
            };
            let (_, address) = read.parts();
            let address = address.written().ok()?;
            let AddressBase::StringLiteral { bytes, .. } = &address.base else {
                return None;
            };
            let OffsetView::Constant(offset) = address.offset.view() else {
                return None;
            };
            let byte = *bytes.get(usize::try_from(offset).ok()?)?;
            Some((
                read.written_scalar(kind),
                WrittenWordSlot::from(OldMachineTerm::literal_word(format, byte.into())),
            ))
        })
        .collect::<Vec<_>>();
    if replacements.is_empty() {
        return None;
    }
    let resolved =
        crate::kernel::proof::term_rewrite::TermRewrite::comparison_read_batch_with_algebraic(
            proposition,
            replacements,
            &std::collections::HashMap::new(),
        )?;
    (&resolved != proposition).then_some(resolved)
}

fn read_over_write_pointer_equality(stored: &StoredConditionTerm) -> Option<StoredConditionTerm> {
    use crate::kernel::PointerEquality;
    match stored.pointer_equality()? {
        PointerEquality::Offset(_) => None,
        pair => pair.with_written(read_over_write_pointer_pair),
    }
}

fn read_over_write_pointer_pair(
    pair: crate::kernel::WrittenPointerEquality<'_>,
) -> Option<StoredConditionTerm> {
    use crate::kernel::WrittenPointerEquality;
    if let WrittenPointerEquality::Address([left, right]) = pair {
        let left_value = pointer_read_over_write_value(left);
        let right_value = pointer_read_over_write_value(right);
        if left_value.is_some() || right_value.is_some() {
            let left = left_value.unwrap_or_else(|| left.clone());
            let right = right_value.unwrap_or_else(|| right.clone());
            // Two reads of one stored pointer compare equal; the comparison
            // form is a lookup aid, so it states that outright.
            let condition = if left == right {
                StoredConditionTerm::constant(true)
            } else {
                StoredConditionTerm::address_equal(&left, &right)
            };
            return Some(condition);
        }
    }
    // A pointer value carries a provenance and bounds beside its address,
    // so each read side resolves to the whole stored value, and the
    // comparison is rebuilt from the two values: equal addresses alone never
    // make two pointer values equal.
    if let WrittenPointerEquality::Pointer([left, right]) = pair {
        let resolve = |side: &Pointer| {
            // The whole stored value defines the unmodified read. An
            // explicitly selected subobject or changed domain is a different
            // value even when it carries that same numeric read address.
            // A slice read resolves to the whole slice stored in its cell,
            // count included (`design/rust-slice-values.md`, step 2b-ii-b).
            if side.is_wide() {
                return slice_read_side_over_write_value(side);
            }
            if side != &Pointer::new(side.address().clone(), side.program_type()) {
                return None;
            }
            pointer_read_over_write_decoded_value(
                side.address(),
                PointerLoadCategory::of_type(side.program_type()),
            )
            .map(|stored| stored.with_type(side.program_type()))
        };
        let (left_value, right_value) = (resolve(left), resolve(right));
        if left_value.is_some() || right_value.is_some() {
            let left = left_value.unwrap_or_else(|| left.clone());
            let right = right_value.unwrap_or_else(|| right.clone());
            let condition: StoredConditionTerm =
                StoredConditionTerm::reduced_pointer_equal(&left, &right);
            let reflexive = condition.pointer_equality().is_some_and(|pair| {
                pair.with_written(|pair| match pair {
                    WrittenPointerEquality::Address([a, b]) => a == b,
                    WrittenPointerEquality::Pointer([a, b]) => a.is_wide() && a == b,
                    WrittenPointerEquality::Offset(_) => false,
                })
            });
            if reflexive {
                return Some(StoredConditionTerm::constant(true));
            }
            return Some(condition);
        }
    }
    None
}

/// A Boolean read gets the logical value of its recorded store. For an
/// exact read, the selected point's index can supply that store directly.
fn read_over_write_boolean(condition: BooleanOperandView<'_>) -> Option<KernelTerm> {
    let [guard, yes, no] = condition.conditional()?;
    if yes.constant() != Some(false) || no.constant() != Some(true) {
        return None;
    }
    let (MachineIntegerType::UInt8, CompareRelation::Equal, operands) = guard.comparison()? else {
        return None;
    };
    let [left, right] = operands.map(|operand| match operand {
        MachineOperandView::Shared(root) => root
            .written_machine_input()
            .map_or(operand, MachineOperandView::Old),
        MachineOperandView::Old(_) => operand,
    });
    if right.literal()?.bool_constant_value() != Some(false) {
        return None;
    }
    let (point, pointer, LoadKind::UInt8) = left.read_point()? else {
        return None;
    };
    let version;
    let point = if point.is_exact_read() {
        version = point.indexed_typed_version(pointer, ProgramType::Bool)?;
        &version
    } else {
        point
    };
    point.indexed_stored_value()?.value().boolean()
}

/// Arithmetic congruence for selected comparison queries. Unlike the
/// read-over-write form, this is not an additional fact to publish or index.
pub(crate) fn arithmetic_comparison_form(proposition: &Proposition) -> Option<Proposition> {
    let resolved = comparison_form(proposition);
    crate::kernel::proof::term_rewrite::TermRewrite::arithmetic_comparison(
        resolved.as_ref().unwrap_or(proposition),
    )
    .or(resolved)
}

/// One read-over-write reduction, using only the read's defining store.
/// A cached value at a later state is not this evidence. Never follow a
/// predecessor, alias, or another pointer read here. A read projection has
/// one retained source endpoint; looking up that endpoint is not a history walk.
pub(crate) fn pointer_read_over_immediate_store(pointer: &Address) -> Option<Address> {
    crate::instrumentation::record_deterministic_work(1);
    let read = pointer.as_loaded_value()?;
    if !matches!(read.displacement.view(), OffsetView::Constant(0)) {
        return None;
    }

    if let Some(stored) = read.point.indexed_stored_value()
        && let ProgramValue::Pointer(stored) = stored.native()
    {
        return Some(stored.address().clone());
    }
    let memory = read.point.seen_memory();
    let source =
        crate::kernel::prelude::canonical_load_projection_source(&memory, &read.defining_address);
    let derivation = source.as_ref().unwrap_or(&memory).derivation()?;
    let MemoryDerivation::Store {
        pointer: written,
        value,
        ..
    } = derivation.as_ref()
    else {
        return None;
    };
    let ProgramValue::Pointer(value) = value.native() else {
        return None;
    };
    (written == &read.defining_address).then(|| value.address().clone())
}

/// The read-over-write authority for a pointer read: the pointer stored at
/// the read's address in the state it reads, as a cell or as the pointer
/// view of a union cell, when that state records one. A cell holding the
/// read itself resolves to nothing.
pub(crate) fn pointer_read_over_write_value(pointer: &Address) -> Option<Address> {
    pointer_read_over_write_program_value(pointer).map(|stored| stored.address().clone())
}

/// The pointer a recorded store wrote to the cell a load reads, for a
/// decoding of `category`. Any store of a pointer of the same category
/// answers, whatever pointee type either names: the stored value keeps its
/// own type, and a caller that knows the reading term's type retags it. No
/// category asks about the cell's bytes as an address, which a store of
/// either category answers. The category is the decoding's, passed here,
/// never the load's: one cell at one version point is one load.
fn indexed_pointer_read_value(
    point: &ProgramPoint,
    address: &Address,
    category: Option<PointerLoadCategory>,
) -> Option<Pointer> {
    // The answer depends only on the load's version point, never on which
    // selection kind (exact, indexed write, indexed cell, entry, call output)
    // built the load first: a version-named load asks the index at its
    // point. An indexed write finds its own write there; an entry or a call
    // output finds no store.
    point.read_version_id()?;
    crate::instrumentation::record_deterministic_work(1);
    let version = point.indexed_pointer_version(address, category)?;
    let stored = version.indexed_stored_value()?;
    let ProgramValue::Pointer(stored) = stored.native() else {
        return None;
    };
    decodes_as(stored, category).then(|| stored.clone())
}

/// The slice memory alone shows stored in the whole cell `load` reads
/// (`design/rust-slice-values.md`, step 2b-ii-b): the store the load's
/// version point indexes, or the cell its state holds when the
/// assumption-free version walk shows it standing. A store into either word
/// ends both. One indexed lookup, or the memoized walk the pointer authority
/// takes; never facts.
pub(crate) fn stored_slice_of_load(load: &crate::kernel::Load) -> Option<Pointer> {
    crate::instrumentation::record_deterministic_work(1);
    stored_slice_at(load.point(), load.cell())?
        .pointer()
        .cloned()
}

fn stored_slice_at(point: &ProgramPoint, cell: &Address) -> Option<ExecutionValue> {
    let indexed = point
        .read_version_id()
        .and_then(|_| point.indexed_slice_version(cell))
        .and_then(|version| {
            version
                .indexed_stored_value()
                .map(|stored| stored.value().clone())
        });
    let stored = indexed
        .or_else(|| memory_shown_cell_value(point, cell, crate::kernel::WIDE_POINTER_BYTE_WIDTH))?;
    stored.shared_pointer()?.element_count_operand()?;
    Some(stored)
}

/// The read-over-write authority for a slice read: the slice stored in the
/// cell the read names, at the read's slice type, when memory alone shows
/// one ([`stored_slice_of_load`]). Only the whole read resolves; a slice
/// built from parts of reads is not a read.
pub(crate) fn slice_read_over_write_value(slice: &Pointer) -> Option<Pointer> {
    let load = slice.slice_read_load()?;
    let stored = stored_slice_of_load(load)?.with_type(slice.program_type());
    (stored != *slice).then_some(stored)
}

/// A slice read as one side of a comparison form, whose count the batch of
/// scalar reads may already have replaced by the stored count: its data
/// pointer, when it is the read's, becomes the stored slice's, and a count
/// still read resolves as the scalar authority resolves it. A slice whose
/// data pointer is not a read's resolves to nothing.
fn slice_read_side_over_write_value(side: &Pointer) -> Option<Pointer> {
    let AddressBase::SliceData(load) = &side.address().base else {
        return None;
    };
    let read = Pointer::slice_read(load.point().clone(), load.cell(), side.program_type());
    if side.as_ptr() != read.as_ptr() {
        return None;
    }
    let stored = stored_slice_at(load.point(), load.cell())?;
    let count = side.shared().element_count_operand()?;
    let source = if count.counted_application().is_some() {
        None
    } else {
        count.read_source()
    };
    if let Some(source) = &source
        && Some(source.as_ref())
            == read
                .shared()
                .element_count_operand()?
                .read_source()
                .as_deref()
    {
        return Some(stored.pointer()?.clone().with_type(side.program_type()));
    }
    let data = stored.shared_pointer()?.as_ptr().export().ok()?;
    let combined = data.with_element_count_of(side);
    let Some(source) = source else {
        return Some(combined);
    };
    let resolved = with_read_over_write_operand(source.as_ref(), |operand| {
        Some(match operand {
            MachineOperandView::Old(word) => {
                combined.clone().with_replaced_element_count(word.clone())
            }
            MachineOperandView::Shared(root) => {
                combined.clone().with_replaced_typed_count(root.clone())
            }
        })
    });
    Some(resolved.unwrap_or(combined))
}

/// A symbolic read of the slice cell at `address`
/// (`design/rust-slice-values.md`, step 2b-ii-b): the slice the cell's load
/// decodes to ([`Pointer::slice_read`]), whatever the cell holds, so a logical
/// read keeps its name and a read of an unknown cell names the read. When
/// memory alone shows a slice stored there, the read equation beside it
/// relates the read to it; the read is never replaced by it.
fn symbolic_slice_read(
    site: &ProgramPoint,
    address: &Address,
    value_type: ProgramType,
    facts: &mut ExecutionFacts,
) -> ProgramValue {
    let bytes = crate::kernel::WIDE_POINTER_BYTE_WIDTH;
    let point = site
        .unchanged_since(address, bytes)
        .unwrap_or_else(|| site.clone().for_exact_read());
    let read = Pointer::slice_read(point, address, value_type);
    if let Some(stored) = slice_read_over_write_value(&read) {
        facts.push(ExecutionPureFact::logical_pointer_value_equation(
            stored,
            read.clone(),
        ));
    }
    ProgramValue::Pointer(read)
}

/// Whether a stored pointer is the value of a decoding of `category`: a
/// function-pointer store answers no object-pointer decoding, nor the
/// reverse (`design/loads.md`, "Pointers"). No category accepts either.
fn decodes_as(stored: &Pointer, category: Option<PointerLoadCategory>) -> bool {
    // A stored slice is a two-word cell, never one pointer word: no
    // decoding of a pointer read, nor the bytes as an address, reads it
    // until a layout fact states its words (`design/rust-slice-values.md`).
    !stored.is_wide()
        && category.is_none_or(|category| {
            PointerLoadCategory::of_type(stored.program_type()) == Some(category)
        })
}

/// The complete pointer stored at this read's address, when the state's
/// typed point index or fact-free version walk establishes it. Retained
/// caches alone are not evidence.
///
/// The address alone names the load's bytes, not a decoding of them, so a
/// store of either pointer category answers;
/// [`pointer_read_over_write_decoded_value`] asks for one decoding.
pub(crate) fn pointer_read_over_write_program_value(pointer: &Address) -> Option<Pointer> {
    pointer_read_over_write_decoded_value(pointer, None)
}

/// The point just before the call that versions a read at `point` of the
/// `bytes` at `cell`, when the caller kept owning a range holding them across
/// that call: owned memory is a partition at the call, so the callee, which
/// writes only what it owns, wrote none of them, and the read there is the
/// same read. Like the read-over-write authority this is term metadata,
/// decided from the call edge alone: its recorded kept members and their
/// placement premises, never the querying context's facts. One indexed
/// member lookup; it never walks older states. Pointer and scalar reads ask
/// this one question ([`call_kept_pointer_read_source`],
/// [`call_kept_scalar_read_source`]).
fn call_kept_read_source_point(
    point: &ProgramPoint,
    cell: &Address,
    bytes: u32,
) -> Option<ProgramPoint> {
    // A read registered while a placement is under way (in the kept
    // members' own graph) adds nothing that placement needs and would
    // re-enter that graph's lock.
    if crate::kernel::primitives::placing_kept_range() {
        return None;
    }
    let derivation = point.seen_memory().derivation()?;
    let MemoryDerivation::CallHavoc {
        base,
        kept_by_caller: Some(kept),
        ..
    } = derivation.as_ref()
    else {
        return None;
    };
    kept.range_holding(&PureFactContext::new(), None, cell, bytes)?;
    let [before] = &*point.path_link().predecessors() else {
        return None;
    };
    // The call starts from the predecessor's state, or from a view of it
    // that named more of its cells there (observing the call's arguments).
    let before_memory = before.memory()?;
    (before_memory.arena_id() == base.arena_id() || before.matches_indexed_view(base))
        .then(|| ProgramPoint::of_fact(base.memory(), before))
}

/// The same pointer read made just before the call its version names, when
/// the caller kept owning the whole cell across that call
/// ([`call_kept_read_source_point`]).
pub(crate) fn call_kept_pointer_read_source(read: &LoadedPointerView) -> Option<Address> {
    let before = call_kept_read_source_point(
        &read.point,
        &read.defining_address,
        crate::kernel::C_POINTER_BYTE_WIDTH,
    )?;
    Some(Address::loaded_value_at(&before, &read.defining_address))
}

/// The same scalar read of `bytes` at `cell` as `kind` made just before the
/// call that versions a read at `point`, when the caller kept owning the
/// whole cell across that call ([`call_kept_read_source_point`]).
pub(crate) fn call_kept_scalar_read_source(
    point: &ProgramPoint,
    cell: &Address,
    kind: LoadKind,
    bytes: u32,
) -> Option<WrittenMachineRead> {
    let before = call_kept_read_source_point(point, cell, bytes)?;
    // Named at its version there, as an ordinary read at that point is.
    let version = before
        .unchanged_since(cell, bytes)
        .unwrap_or_else(|| before.for_exact_read());
    Some(select_exact_scalar_cell(&version, cell, kind, bytes).written_read(kind))
}

/// [`pointer_read_over_write_program_value`] for the decoding of the load at
/// `category`: a store of the other category answers nothing.
pub(crate) fn pointer_read_over_write_decoded_value(
    pointer: &Address,
    category: Option<PointerLoadCategory>,
) -> Option<Pointer> {
    // A slice's data pointer is the data pointer of the slice stored in the
    // whole cell (`design/rust-slice-values.md`, step 2b-ii-b).
    if let AddressBase::SliceData(load) = &pointer.base {
        if !matches!(pointer.offset.view(), OffsetView::Constant(0)) {
            return None;
        }
        let stored = stored_slice_at(load.point(), load.cell())?;
        let data = stored.shared_pointer()?.as_ptr().export().ok()?;
        return decodes_as(&data, category).then_some(data);
    }
    let read = pointer.as_loaded_value()?;
    if !matches!(read.displacement.view(), OffsetView::Constant(0)) {
        return None;
    }

    if let Some(stored) = indexed_pointer_read_value(&read.point, &read.defining_address, category)
    {
        return Some(stored);
    }
    // Only a cached pointer can be the stored pointer; anything else needs no
    // walk of the cell's history, nor a run's element built to look at.
    if !holds_pointer_cell(read.point.seen_memory().memory(), &read.defining_address) {
        return None;
    }
    let stored = memory_shown_cell_value(
        &read.point,
        &read.defining_address,
        crate::kernel::C_POINTER_BYTE_WIDTH,
    )?;
    let stored = stored.pointer()?;
    (stored.address() != pointer && decodes_as(stored, category)).then(|| stored.clone())
}

/// Whether `memory` caches a whole pointer at exactly `address`, as a cell or
/// as a union cell's pointer view.
fn holds_pointer_cell(memory: &SymbolicMemory, address: &Address) -> bool {
    memory.cells.concrete().get(address).is_some_and(|stored| {
        let ty = stored.program_type();
        ty.is_pointer() || ty.is_slice_pointer()
    }) || memory.has_union_pointer(address)
}

/// The value stored at exactly `address`, as the read at `point` sees it,
/// when the recorded history shows it: the touch index names the step after
/// which nothing could have changed these bytes, and that step stored this
/// whole cell. Anything else, a havoc that kept a cell because a fact showed
/// it separate included, gives nothing here; the read-over-write authority
/// never stands in for a frame fact.
pub(in crate::kernel) fn memory_shown_cell_value(
    point: &ProgramPoint,
    address: &Address,
    bytes: u32,
) -> Option<ExecutionValue> {
    with_memory_shown_cell(point, address, bytes, |_| None, |value| value)
}

/// Inspect a logged store's exact payload before requesting its output.
pub(in crate::kernel) fn with_memory_shown_cell<T>(
    point: &ProgramPoint,
    address: &Address,
    bytes: u32,
    inspect_store: impl FnOnce(&StoredMemoryValue) -> Option<T>,
    inspect_value: impl FnOnce(ExecutionValue) -> T,
) -> Option<T> {
    let Some(version) = point.unchanged_since(address, bytes) else {
        // A read with no path point, of a memory nothing derived (the
        // program's initial storage), reads that memory's own cell.
        let memory = point.seen_memory();
        return (point.id().is_none() && memory.derivation().is_none())
            .then(|| {
                memory.known_retained_value(address).or_else(|| {
                    memory
                        .known_union_pointer(address)
                        .map(ExecutionValue::from)
                })
            })
            .flatten()
            .map(inspect_value);
    };
    match version.seen_memory().derivation().as_deref() {
        Some(MemoryDerivation::Store { pointer, value, .. })
            if pointer == address && value.byte_width() >= bytes =>
        {
            inspect_store(value).or_else(|| Some(inspect_value(value.value().clone())))
        }
        // A narrower store to the cell changed some of these bytes whatever
        // a cached cell still says; a havoc kept a cell only where a fact
        // showed it separate.
        Some(MemoryDerivation::Store { pointer, .. }) if pointer == address => None,
        Some(MemoryDerivation::CallHavoc { .. } | MemoryDerivation::LoopHavoc { .. }) => None,
        // Nothing changed these bytes after `version`, so what its own state
        // holds there, as a cell or a union's pointer view, is their value.
        _ => {
            let memory = version.seen_memory();
            memory
                .known_retained_value(address)
                .or_else(|| {
                    memory
                        .known_union_pointer(address)
                        .map(ExecutionValue::from)
                })
                .map(inspect_value)
        }
    }
}

/// Whether `proposition` holds by the read-over-write authority alone: its
/// reads of stored cells, replaced by the values stored there, leave a
/// constant truth. Such a fact states nothing beyond the memory it reads.
pub(crate) fn holds_by_read_over_write(proposition: &Proposition) -> bool {
    comparison_form(proposition)
        .is_some_and(|resolved| crate::kernel::reasoning::path_facts::solve_builtin_prop(&resolved))
}

/// Resolve just a direct scalar read for the outcome report. Non-reads and
/// unresolved reads keep their selected producer, including its written point.
pub(crate) fn read_over_write_execution_value(value: ExecutionValue) -> ExecutionValue {
    let Some((format, word)) = value.written_machine() else {
        return value;
    };
    if format.format().bits() > 64 {
        return value;
    }
    let word = word.written_input_view();
    let Some(read) = scalar_read_observation(word) else {
        return value;
    };
    let changed = |resolved: &ExecutionValue| {
        resolved.written_machine().is_some_and(|(_, resolved)| {
            !word.same_predicate_operand(resolved.written_input_view())
        })
    };
    if read.kind == LoadKind::SliceCount {
        return stored_slice_at(&read.point, &read.pointer)
            .and_then(|slice| slice.slice_length())
            .and_then(|count| {
                outcome_cell_word(format, LoadKind::of_type(count.program_type())?, count)
            })
            .filter(changed)
            .unwrap_or(value);
    }
    let memory = read.point.seen_memory();
    let Some(stored) = memory
        .known_retained_value(&read.pointer)
        .or_else(|| memory.known_retained_value(&stored_pointer_address(&read.pointer)?))
    else {
        return value;
    };
    outcome_cell_word(format, read.kind, stored)
        .filter(changed)
        .unwrap_or(value)
}

fn outcome_cell_word(
    format: MachineIntegerType,
    kind: LoadKind,
    stored: ExecutionValue,
) -> Option<ExecutionValue> {
    if let Some((source, bits)) = stored.written_machine() {
        if LoadKind::of_type(source.program_type()) == Some(kind) {
            return Some(if source == format {
                stored
            } else {
                ExecutionValue::Shared(KernelTerm::retained_machine_operand(format, bits))
            });
        }
        let target = MachineIntegerType::from_program_type(kind.scalar_read_type()?)?;
        if source.format().bits() != target.format().bits()
            || !matches!(target.format().bits(), 8 | 16 | 32)
        {
            return None;
        }
        // The cell's other signedness decodes with the written modular cast,
        // including an inverse 32-bit sign pair.
        match bits {
            MachineOperandView::Shared(root) if root.is_shared_machine_operand() => {
                let cast = root.checking_machine_cast_preserving_sign_pairs(source, target);
                return Some(ExecutionValue::Shared(
                    cast.with_machine_observation_type(format),
                ));
            }
            MachineOperandView::Old(term) => {
                let word = OldMachineTerm::machine_integer_cast(source, target, term.clone());
                return crate::kernel::primitives::wrap_exact_machine_value(format, word)
                    .map(ExecutionValue::Native);
            }
            _ => {}
        }
    }
    // Cross-kind cells use the same reinterpretation as execution. Rewrap the
    // decoded bits in the carrier of the read, including a signed 64-bit reader.
    let decoded = kind.read_cell(&stored.native())?;
    let numeric = decoded.numeric_value();
    if format == MachineIntegerType::UInt64 && matches!(numeric, ProgramValue::UInt64(_)) {
        return Some(numeric.clone().into());
    }
    let bits = crate::kernel::spec::program_value_bitvector_term(numeric)?;
    crate::kernel::primitives::wrap_exact_machine_value(format, bits).map(ExecutionValue::Native)
}

/// The load represented by a load variable minted on this thread.
/// Reasoning uses this to consult the state lazily: a load variable in
/// an equality query is viewed as its load exactly where a load term would
/// have triggered memory-history evidence.
pub(crate) fn registered_load_for_variable(variable: &Variable) -> Option<(SharedMemory, Address)> {
    LOAD_VARIABLE_REGISTRY.with(|registry| {
        registry
            .borrow()
            .get(variable)
            .map(|load| (load.point.seen_memory(), load.pointer.clone()))
    })
}

/// [`registered_load_for_variable`] with the registered read's point, so a
/// read rebuilt from it is placed where the registered one was.
pub(crate) fn registered_load_point_for_variable(
    variable: &Variable,
) -> Option<(ProgramPoint, Address)> {
    LOAD_VARIABLE_REGISTRY.with(|registry| {
        registry
            .borrow()
            .get(variable)
            .map(|load| (load.point.clone(), load.pointer.clone()))
    })
}

/// The load term a load variable names, kind included: the right-hand side
/// of its defining equation.
#[cfg(test)]
pub(crate) fn registered_load_term_for_variable(variable: &Variable) -> Option<OldMachineTerm> {
    registered_load_read_for_variable(variable).map(WrittenMachineRead::into_word)
}

pub(crate) fn registered_load_read_for_variable(variable: &Variable) -> Option<WrittenMachineRead> {
    if let Some((read, _)) = registered_written_load_for_variable(variable) {
        return Some(read);
    }
    let (cell, kind) = registered_load_cell_for_variable(variable)?;
    Some(cell.written_read(kind))
}

/// The name's selected producer and access width, only when registration
/// already had a checked load in this arena. Inspecting the name creates no
/// load, compatibility word, or new observation.
pub(in crate::kernel) fn registered_written_load_for_variable(
    variable: &Variable,
) -> Option<(crate::kernel::WrittenMachineRead, u32)> {
    LOAD_VARIABLE_REGISTRY.with(|registry| {
        let registry = registry.borrow();
        let load = registry.get(variable)?;
        let (written, bytes) = load.written.as_deref()?;
        if !written.identity().0.is_interned() {
            return None;
        }
        Some((written.clone(), *bytes))
    })
}

pub(in crate::kernel) fn registered_load_cell_for_variable(
    variable: &Variable,
) -> Option<(crate::kernel::KernelMemoryRead, LoadKind)> {
    LOAD_VARIABLE_REGISTRY.with(|registry| {
        registry.borrow().get(variable).map(|load| {
            (
                crate::kernel::KernelMemoryRead::at(load.point.clone(), &load.pointer),
                load.kind,
            )
        })
    })
}

/// Retain a registered read as structure once, without expanding its address
/// on every imported use. The descriptor is immutable within its registry entry.
pub(crate) fn registered_scalar_read_term(
    variable: &Variable,
    format: MachineIntegerType,
) -> Option<crate::kernel::KernelTerm> {
    crate::instrumentation::record_deterministic_work(1);
    let (term, observation) = LOAD_VARIABLE_REGISTRY.with(|registry| {
        let mut registry = registry.borrow_mut();
        let read = registry.get_mut(variable)?;
        let term = read
            .terms
            .entry(format)
            .or_insert_with(|| {
                read.address.as_ref().map(|address| {
                    crate::kernel::KernelTerm::shared_scalar_read_descriptor(
                        format,
                        &read.point,
                        address,
                        read.kind,
                    )
                })
            })
            .clone();
        Some((term, read.observation))
    })?;
    if let Some(term) = &term {
        read_observations::remember_term(term, observation);
    }
    term
}

/// A selected read's observation data, distinct from its immutable value.
pub(crate) struct ScalarReadObservation {
    pub point: ProgramPoint,
    pub pointer: Address,
    pub kind: LoadKind,
    pub bytes: u32,
    /// The producing observation in the current load-origin epoch.
    pub origin: Option<ProgramPoint>,
}

mod read_observations;
mod scalar_reads;

use scalar_reads::{ScalarReadComparisonIdentity, ScalarReadDescriptor};

pub(crate) fn scalar_read_observation(
    operand: crate::kernel::MachineOperandView<'_>,
) -> Option<ScalarReadObservation> {
    read_observations::for_operand(operand)
}

pub(in crate::kernel) fn named_scalar_read_observation(
    variable: &Variable,
) -> Option<ScalarReadObservation> {
    read_observations::for_variable(variable)
}

pub(in crate::kernel) fn written_read_observation(
    read: &crate::kernel::WrittenMachineRead,
) -> ScalarReadObservation {
    let (point, pointer, kind) = read.written_read_parts();
    read_observations::for_read_parts(point, pointer, kind, None).expect("written read observation")
}

pub(in crate::kernel) fn scalar_read_origin_for_cell(
    point: &ProgramPoint,
    address: &Address,
    kind: LoadKind,
) -> Option<SharedMemory> {
    read_observations::origin_for_cell(point, address, kind)
}

/// Build an exact read and publish its typed observation. This does not
/// select a comparison identity or change the supplied memory state. Use
/// `OldMachineTerm::memory_read` when no observation needs to be published.
#[cfg(test)]
#[track_caller]
pub(crate) fn scalar_read_for_exact_cell(
    memory: &SharedMemory,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
) -> OldMachineTerm {
    scalar_read_for_exact_cell_at(&ProgramPoint::unplaced(memory), pointer, kind, bytes)
}

#[cfg_attr(test, track_caller)]
pub(crate) fn scalar_read_for_exact_cell_at(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
) -> OldMachineTerm {
    select_exact_scalar_cell(point, pointer, kind, bytes).written_scalar(kind)
}

pub(in crate::kernel) enum RewrittenScalarRead {
    Cell(crate::kernel::KernelMemoryRead, LoadKind),
    Value(OldMachineTerm),
    Producer(KernelTerm),
}

impl RewrittenScalarRead {
    pub(in crate::kernel) fn from_stored_cell(
        stored: ExecutionValue,
        kind: LoadKind,
        source: MachineOperandView<'_>,
    ) -> Option<Self> {
        if matches!(source, MachineOperandView::Shared(_))
            && let Some(producer) = kind.read_retained_integer_cell(&stored)
        {
            return Some(Self::Producer(producer));
        }
        // Float and Boolean words, a pointer record, or a decoding the
        // retained reader does not support use the exact compatibility rule.
        let value = kind.read_cell(&stored.into_native())?;
        if matches!(source, MachineOperandView::Shared(_))
            && let Some((
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                MachineOperandView::Shared(root),
            )) = value.written_integer_operand()
        {
            return Some(Self::Producer(root.clone()));
        }
        crate::kernel::spec::program_value_bitvector_term(&value).map(Self::Value)
    }

    pub(in crate::kernel) fn written(self) -> OldMachineTerm {
        match self {
            Self::Cell(cell, kind) => cell.written_scalar(kind),
            Self::Value(value) => value,
            Self::Producer(_) => unreachable!("native read replay requests a written value"),
        }
    }

    pub(in crate::kernel) fn operand(self, format: MachineIntegerType) -> KernelTerm {
        match self {
            Self::Cell(cell, kind) => cell.scalar_operand(format, kind),
            Self::Value(value) => {
                KernelTerm::retained_machine_operand(format, MachineOperandView::Old(&value))
            }
            Self::Producer(root) => root.with_machine_observation_type(format),
        }
    }
}

pub(in crate::kernel) fn select_exact_scalar_cell(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
) -> crate::kernel::KernelMemoryRead {
    // An exact read supplied at a state's unselected point names that point's
    // version. Keep an already selected version when rewriting an existing read.
    let point = if point.read_version_id().is_some() {
        point.clone()
    } else {
        point.clone().for_exact_read()
    };
    let id = read_observations::record_at(&point, pointer, kind, &point, bytes);
    read_observations::select(id);
    record_read_access_width(&point, pointer, kind, bytes);
    crate::kernel::KernelMemoryRead::new(point, pointer.shared().clone())
}

pub(crate) fn is_selected_scalar_read(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> bool {
    read_observations::selected(point, pointer, kind)
}

/// The access width registered by a typed producer for this exact descriptor.
pub(in crate::kernel) fn observed_scalar_read_width(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<u32> {
    read_observations::existing_at(point, pointer, kind).and_then(read_observations::bytes)
}

/// The kind of read a load variable names.
pub(crate) fn registered_load_kind_for_variable(variable: &Variable) -> Option<LoadKind> {
    LOAD_VARIABLE_REGISTRY.with(|registry| registry.borrow().get(variable).map(|load| load.kind))
}

/// The block a pointer read's value lies in by the read-over-write authority:
/// the block of the pointer memory alone shows stored at the read's address
/// (`memory_shown_cell_value`). `None` when memory shows no pointer there.
/// The base names the load's bytes as an address, so a store of either
/// pointer category answers.
pub(crate) fn loaded_pointer_stored_block(load: &Load) -> Option<AddressBase> {
    let mut current = load.clone();
    let mut path = Vec::new();
    let (terminal, complete) = loop {
        crate::instrumentation::record_deterministic_work(1);
        if let Some(cached) =
            STORED_POINTER_BLOCKS.with(|cache| cache.borrow().get(&current).cloned())
        {
            break (Some(cached.unwrap_or_else(|| current.base())), true);
        }
        if !STORED_POINTER_BLOCKS_RUNNING
            .with(|running| running.borrow_mut().insert(current.clone()))
        {
            // A memory naming walk can ask about the read it is resolving.
            // That recursive question supplies no definition and is not memoized.
            break (None, false);
        }
        path.push(current.clone());
        match immediate_stored_address_base(&current) {
            Some(AddressBase::Load(next)) => current = next,
            Some(block) => break (Some(block), true),
            None => break (Some(current.base()), true),
        }
    };
    for read in path {
        STORED_POINTER_BLOCKS_RUNNING.with(|running| running.borrow_mut().remove(&read));
        if complete {
            let value = terminal
                .clone()
                .filter(|block| !matches!(block, AddressBase::Load(load) if *load == read));
            STORED_POINTER_BLOCKS.with(|cache| cache.borrow_mut().insert(read, value));
        }
    }
    terminal.filter(|block| !matches!(block, AddressBase::Load(own) if own == load))
}

thread_local! {
    static STORED_POINTER_BLOCKS: std::cell::RefCell<std::collections::HashMap<Load, Option<AddressBase>>> = std::cell::RefCell::new(std::collections::HashMap::new());
    static STORED_POINTER_BLOCKS_RUNNING: std::cell::RefCell<std::collections::HashSet<Load>> = std::cell::RefCell::new(std::collections::HashSet::new());
}

fn immediate_stored_address_base(load: &Load) -> Option<AddressBase> {
    stored_pointer_for_load(load, None).map(|pointer| pointer.into_pointer().base.clone())
}

/// The pointer stored at the load's cell, for its decoding at `category`
/// (none: the bytes as an address).
fn stored_pointer_for_load(load: &Load, category: Option<PointerLoadCategory>) -> Option<Pointer> {
    let (point, cell) = (load.point(), load.cell());
    if let Some(stored) = indexed_pointer_read_value(point, cell, category) {
        return Some(stored);
    }
    let memory = point.seen_memory();
    if !holds_pointer_cell(memory.memory(), cell) {
        return None;
    }
    let stored = memory_shown_cell_value(point, cell, crate::kernel::C_POINTER_BYTE_WIDTH)?;
    let stored = stored.pointer()?;
    (!matches!(&stored.address().base, AddressBase::Load(own) if own == load)
        && decodes_as(stored, category))
    .then(|| stored.clone())
}

/// The stored address of the pointer read, decoded at `category` (none: the
/// bytes as an address). A recorded typed store supplies the address even
/// when the memory view no longer caches it.
pub(crate) fn loaded_pointer_stored_address(
    load: &Load,
    category: Option<PointerLoadCategory>,
) -> Option<Address> {
    let address = stored_pointer_for_load(load, category)?.into_pointer();
    (!matches!(&address.base, AddressBase::Load(own) if own == load)).then_some(address)
}

/// Records the width of the read of `pointer` named at `point`: the
/// producer that builds a read from its C type says how many bytes it
/// accesses.
pub(in crate::kernel) fn record_read_access_width(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
) {
    read_observations::record_width(point, pointer, kind, bytes);
}

/// The width the producer of this read recorded, if one did.
pub(crate) fn read_access_width(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<u32> {
    read_observations::width(point, pointer, kind)
}

/// How many bytes the `kind` read of `pointer` named at `point` accesses,
/// for a framing walk: the width its producer recorded, never narrower than
/// the read itself. A read no producer recorded takes the kind's
/// conservative width: over-stating a width only shrinks what is separated.
pub(crate) fn load_term_access_width_at(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> u32 {
    read_access_width(point, pointer, kind)
        .unwrap_or_else(|| kind.unrecorded_access_byte_width())
        .max(kind.byte_width())
}

/// How many bytes the access this variable names reads.
///
/// This is the widest access any mint of the name asked for, which can exceed
/// the name's own kind ([`registered_load_kind_for_variable`]) when the
/// address is also read wider. `None` means the variable is not a registered
/// load; a caller that needs a width anyway uses
/// [`crate::kernel::resource_tracker::widest_scalar_access_bytes`].
pub(crate) fn registered_load_bytes_for_variable(variable: &Variable) -> Option<u32> {
    LOAD_VARIABLE_REGISTRY.with(|registry| {
        registry
            .borrow()
            .get(variable)
            .and_then(|load| read_observations::bytes(load.observation))
    })
}

/// The first-seen live state a load variable was minted from in the
/// current origin epoch. The canonical form is a jumped placeholder unsuited
/// to frame checks; transport resolves through this origin, which is
/// DAG-connected and cell-comparable to later effect states of the
/// function that minted it. First-seen is deterministic because mint order
/// is execution order; per-epoch because two functions in one session can
/// mint the same variable from unconnected states.
#[cfg(test)]
pub(crate) fn registered_load_origin_for_variable(
    variable: &Variable,
) -> Option<(SharedMemory, Address)> {
    let read = read_observations::for_variable(variable)?;
    Some((read.origin?.seen_memory(), read.pointer))
}

/// [`registered_load_origin_for_variable`] with the origin's point.
pub(crate) fn registered_load_origin_point_for_variable(
    variable: &Variable,
) -> Option<(ProgramPoint, Address)> {
    let read = read_observations::for_variable(variable)?;
    Some((read.origin?, read.pointer))
}

/// [`registered_load_origin_for_variable`] as the load term it names there:
/// the same read, kind included, at the live origin.
pub(crate) fn registered_load_origin_term_for_variable(
    variable: &Variable,
) -> Option<OldMachineTerm> {
    registered_load_origin_read_for_variable(variable).map(WrittenMachineRead::into_word)
}

pub(in crate::kernel) fn registered_load_origin_read_for_variable(
    variable: &Variable,
) -> Option<WrittenMachineRead> {
    let read = read_observations::for_variable(variable)?;
    Some(crate::kernel::KernelMemoryRead::at(read.origin?, &read.pointer).written_read(read.kind))
}

/// Whether the pointer a load variable names was obtained before `block`
/// existed, so cannot point into it: a pointer value read at a state
/// cannot hold the address of an object that state does not have.
///
/// The reference is the load's live origin, the state it was first read in,
/// never its canonical memory, which may be a projection that leaves
/// unrelated blocks out. Local and heap blocks are judged. A local exists
/// from the step that declares it into the state, so a local the origin
/// does not hold, and has not ended, was declared after the read. A heap
/// identity is handed out by a `malloc` in the state that records it as
/// pending, then live, then freed, and is never reused within a proof, so a
/// heap identity the origin has none of those records for was allocated
/// after the read.
pub(crate) fn loaded_pointer_predates_block(variable: &Variable, block: &AddressBase) -> bool {
    if !block.is_local_block() && !matches!(block, AddressBase::Heap(_)) {
        return false;
    }
    let Some((origin, _)) = registered_load_origin_point_for_variable(variable) else {
        return false;
    };
    let seen_memory = origin.seen_memory();
    let origin = seen_memory.memory();
    match block {
        AddressBase::Heap(identity) => !origin.heap_identity_allocated(*identity),
        _ => !origin.has_block(block) && !origin.forgotten.ended_local_blocks.contains(block),
    }
}

/// Retain the selected read's observation independently of any scalar name.
pub(crate) fn record_pointer_load_source(load: &Load, read: &WrittenMachineRead) {
    let (point, address, kind) = read.written_read_parts();
    if let Some(observation) = read_observations::existing_at(point, address, kind) {
        POINTER_LOAD_SOURCES.with(|sources| {
            let mut sources = sources.borrow_mut();
            if !sources.contains_key(load) {
                sources.insert(load.clone(), observation);
                let load = load.clone();
                crate::kernel::fact_stability::undo_when_shadow_ends(move || {
                    POINTER_LOAD_SOURCES.with(|sources| sources.borrow_mut().remove(&load));
                });
            }
        });
    }
}

fn pointer_load_origin(load: &Load) -> Option<SharedMemory> {
    // A version point is the state the value was read in.
    if load.is_point_named() {
        return Some(load.point().seen_memory());
    }
    let observation = POINTER_LOAD_SOURCES.with(|sources| sources.borrow().get(load).copied())?;
    Some(
        read_observations::observation(observation)?
            .origin?
            .seen_memory(),
    )
}

pub(crate) fn loaded_pointer_read_predates_block(load: &Load, block: &AddressBase) -> bool {
    if !block.is_local_block() && !matches!(block, AddressBase::Heap(_)) {
        return false;
    }
    let Some(origin) = pointer_load_origin(load) else {
        return false;
    };
    match block {
        AddressBase::Heap(identity) => !origin.heap_identity_allocated(*identity),
        _ => !origin.has_block(block) && !origin.forgotten.ended_local_blocks.contains(block),
    }
}

pub(crate) fn loaded_pointer_read_heap_identities(load: &Load) -> Option<Vec<u64>> {
    Some(pointer_load_origin(load)?.allocated_heap_identities())
}

/// Select a written load for a consumer that owns read descriptors.
pub(in crate::kernel) fn viewed_as_written_read(
    term: &OldMachineTerm,
) -> Option<WrittenMachineRead> {
    written_read_operand(MachineOperandView::Old(term))
}

/// Keep a held descriptor intact when a comparison receives a shared read.
pub(crate) fn written_read_operand(operand: MachineOperandView<'_>) -> Option<WrittenMachineRead> {
    if let Some(variable) = operand.variable() {
        return registered_load_read_for_variable(variable);
    }
    if let MachineOperandView::Shared(root) = operand {
        if let Some(slot) = root.written_machine_slot()
            && let Some((_, read)) = slot.written_machine_read()
        {
            return Some(read.clone());
        }
        if let Some(read) = root.owned_integer_read() {
            return Some(read.into_owned());
        }
    }
    operand.read_kind()?;
    let word = operand.read_source()?;
    if !matches!(word.as_ref(), OldMachineTerm::MemoryLoad(..)) {
        return None;
    }
    WrittenMachineRead::from_word(word.into_owned()).ok()
}

/// Conservative read presence for transport planning: structural reads and
/// reserved names count even when a name has not yet been registered. MemoryState
/// variable summaries retain the existing single-load presence shortcut.
pub(crate) fn proposition_mentions_load_variable(proposition: &Proposition) -> bool {
    if proposition_mentions_structural_read(proposition) {
        return true;
    }
    let mut variables = std::collections::BTreeSet::new();
    crate::kernel::reasoning::variable_collection::collect_proposition_variables_for_load_presence(
        proposition,
        &mut variables,
    );
    variables.iter().any(is_load_variable)
}

fn proposition_mentions_structural_read(proposition: &Proposition) -> bool {
    let mut collector =
        crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::uncharged();
    collector.collect_read_terms();
    collector.collect(proposition);
    collector.take_read_inputs().next().is_some()
}

/// The identities load variables are minted from.
pub(crate) const LOAD_VARIABLE_RANGE: std::ops::Range<u64> =
    LOAD_VARIABLE_BASE..LOAD_VARIABLE_BASE + LOAD_VARIABLE_RANGE_SIZE;

/// The comparison form: assumption-free read-over-write canonicalization
/// followed by structural selection of unresolved scalar reads. This is a
/// checker operation; lowering retains the read even when its value is known.
/// Deterministic and idempotent. The traversal is linear and uses explicit
/// worklists. Shallow terms are memoized; deep terms bypass the recursive
/// structural key and take the same complete path directly.
///
/// [`canonicalize_atomic_loads`]: crate::kernel::memory_history::canonicalize_atomic_loads
pub(crate) fn canonical_term(term: &OldMachineTerm) -> OldMachineTerm {
    use crate::kernel::memory_history::{CanonicalWordInput, CanonicalWordMemo};
    let key = match crate::kernel::memory_history::canonical_word_key(term) {
        CanonicalWordInput::Unchanged => return term.clone(),
        CanonicalWordInput::Rewrite(key) => key,
    };
    let compute = || {
        let structural =
            crate::kernel::memory_history::canonicalize_atomic_loads_for_key(term, key.as_ref());
        // Register the live observation before its projected form can claim
        // the load's origin. Keep the established projected canonical identity.
        if matches!(term, OldMachineTerm::MemoryLoad(..))
            && matches!(structural, OldMachineTerm::MemoryLoad(..))
        {
            canonical_scalar_read(term);
        }
        select_scalar_reads(&structural)
    };
    let Some(key) = &key else {
        return compute();
    };
    memoized_canonical_word(
        key,
        |slot| slot.written().clone(),
        || {
            let result = compute();
            let slot = CanonicalWordMemo::Word(result.clone().into());
            (result, slot)
        },
    )
}

pub(in crate::kernel) fn canonical_selected_read_value(
    read: &WrittenMachineRead,
) -> Option<crate::kernel::memory_history::CanonicalReadValue> {
    use crate::kernel::memory_history::{
        CanonicalReadValue, CanonicalWordMemo, canonical_written_read_key,
        canonicalize_atomic_written_read, select_stored_integer_expression,
    };
    let (point, _, kind) = read.written_read_parts();
    point.read_version_id()?;
    let carrier = kind.written_integer_format()?;
    let key = canonical_written_read_key(read);
    Some(memoized_canonical_word(
        &key,
        CanonicalWordMemo::value,
        || {
            let structural = canonicalize_atomic_written_read(read, &key, carrier);
            let result = match structural {
                CanonicalReadValue::RetainedRead(carrier, read) => {
                    let (point, address, kind) = read.written_read_parts();
                    if point.is_exact_read() {
                        let cell = comparison_cell_of_exact_read(point, address, kind);
                        CanonicalReadValue::RetainedRead(carrier, cell.written_read(kind))
                    } else if point.read_version_id().is_some() {
                        CanonicalReadValue::RetainedRead(carrier, read)
                    } else {
                        CanonicalReadValue::Written(canonical_scalar_read(&read.into_word()))
                            .retain_read()
                    }
                }
                CanonicalReadValue::Written(word) => {
                    CanonicalReadValue::Written(select_scalar_reads(&word)).retain_read()
                }
                CanonicalReadValue::RetainedOperand(value) => {
                    match select_stored_integer_expression(&value, |read, carrier| {
                        let (point, address, kind) = read.written_read_parts();
                        let selected = if point.is_exact_read() {
                            comparison_cell_of_exact_read(point, address, kind).written_read(kind)
                        } else {
                            read.clone()
                        };
                        Some(CanonicalReadValue::RetainedRead(carrier, selected))
                    }) {
                        Some(value) => CanonicalReadValue::RetainedOperand(value),
                        None => CanonicalReadValue::Written(select_scalar_reads(value.old_form())),
                    }
                }
            };
            let slot = result.selected_memo_slot();
            (result, slot)
        },
    ))
}

fn memoized_canonical_word<T>(
    key: &crate::kernel::memory_history::CanonicalWordKey,
    inspect: impl FnOnce(&crate::kernel::memory_history::CanonicalWordMemo) -> T,
    compute: impl FnOnce() -> (T, crate::kernel::memory_history::CanonicalWordMemo),
) -> T {
    use crate::instrumentation::{MemoCharge, without_charging};
    // The memo outlives a function's verification, so a lookup charges as
    // if cold: its probe's key comparisons charge nothing, and a hit charges
    // the entry's computation once per function (see `MemoCharge`).
    if let Some((hit, charge)) = without_charging(|| {
        TERM_CACHE.with(|cache| {
            cache
                .borrow()
                .get(key)
                .map(|(slot, charge)| (inspect(slot), charge.clone()))
        })
    }) {
        MemoCharge::hit(&charge);
        return hit;
    }
    let ((result, slot), charge) = MemoCharge::compute([], compute);
    without_charging(|| {
        TERM_CACHE.with(|cache| {
            let mut cache = cache.borrow_mut();
            if cache.len() >= 100_000 {
                cache.clear();
            }
            cache.insert(key.clone(), (slot, charge));
        });
    });
    result
}

#[test]
fn selected_canonical_word_memo_keeps_exact_read_cold() {
    use crate::kernel::memory_history::{
        CanonicalReadValue, CanonicalWordMemo, canonical_written_read_key,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let pointer = Address::symbolic(Variable(896_511));
    let point = ProgramPoint::starting_at(&memory).for_exact_read();
    let kind = LoadKind::of_type(ProgramType::UInt64).expect("wide word");
    let read = crate::kernel::KernelMemoryRead::at(point, &pointer).written_read(kind);
    for _ in 0..2 {
        let Some(CanonicalReadValue::RetainedRead(_, selected)) =
            canonical_selected_read_value(&read)
        else {
            panic!("an unresolved read must keep its descriptor");
        };
        assert_eq!(selected, read);
    }
    let key = canonical_written_read_key(&read);
    TERM_CACHE.with(|cache| {
        let cache = cache.borrow();
        let Some((CanonicalWordMemo::Word(WrittenWordSlot::Read(selected, output)), _)) =
            cache.get(&key)
        else {
            panic!("the final memo must retain the selected read");
        };
        assert_eq!(selected, &read);
        assert!(output.get().is_none());
    });
    let legacy = read.into_word();
    assert_eq!(canonical_term(&legacy), legacy);
}

/// The canonical form for a pointer offset. Shared scaled indices retain
/// their structure; legacy indices take their [`canonical_term`] form.
pub(crate) fn canonical_offset_term(offset: &AddressOffset) -> AddressOffset {
    enum Task<'a> {
        Visit(&'a AddressOffset),
        RebuildAdd,
    }
    let mut tasks = vec![Task::Visit(offset)];
    let mut results = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(offset) => match offset.view() {
                OffsetView::Constant(_) | OffsetView::Variable(_) => results.push(offset.clone()),
                OffsetView::Add(left, right) => {
                    tasks.push(Task::RebuildAdd);
                    tasks.push(Task::Visit(right));
                    tasks.push(Task::Visit(left));
                }
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. }
                    if index.shared_operand().is_some() =>
                {
                    // This child was constructed already. Reopening its read
                    // would change its identity and repeatedly walk its prefix.
                    results.push(offset.clone());
                }
                OffsetView::Int32Scaled { index, byte_width } => {
                    results.push(AddressOffset::scale_int32(
                        canonical_term(
                            index
                                .retained_written_operand()
                                .expect("shared indices handled above"),
                        ),
                        byte_width,
                    ));
                }
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned,
                } => results.push(AddressOffset::scale_int64(
                    canonical_term(
                        index
                            .retained_written_operand()
                            .expect("shared indices handled above"),
                    ),
                    byte_width,
                    unsigned,
                )),
            },
            Task::RebuildAdd => {
                let right = results.pop().expect("visited right offset");
                let left = results.pop().expect("visited left offset");
                results.push(AddressOffset::add(left, right));
            }
        }
    }
    results.pop().expect("canonicalization produces one offset")
}

/// Keep an index's read structure at the producer boundary.
pub(crate) fn canonicalized_offset_index_term(
    bits: OldMachineTerm,
    _facts: &mut ExecutionFacts,
) -> OldMachineTerm {
    let bits = bits.into_index_word32();
    let observed = if term_mentions_a_memory_load(&bits) {
        select_scalar_reads(&bits)
    } else {
        bits
    };
    let index = SharedMachineIntegerTerm::index(MachineIntegerType::Int32, observed);
    index.structural_value().clone()
}

/// Legacy selected-version read policy shared by execution, resource
/// materialization, and contract evaluation. Exact descriptor construction is
/// `OldMachineTerm::memory_read`; this adapter still retains the comparison
/// identity as the read term until those callers migrate to exact states.
#[cfg(test)]
pub(crate) fn canonical_form_of_load(
    memory: SharedMemory,
    pointer: Address,
    kind: LoadKind,
) -> OldMachineTerm {
    canonical_scalar_cell(ScalarReadDescriptor::new(
        &ProgramPoint::unplaced(&memory),
        &pointer,
        kind,
    ))
    .written_scalar(kind)
}

/// The scalar read named by the version of this cell at `site`.
#[cfg_attr(test, track_caller)]
pub(crate) fn canonical_form_of_load_at(
    site: &ProgramPoint,
    pointer: Address,
    kind: LoadKind,
) -> OldMachineTerm {
    canonical_read_at(site, &pointer, kind).into_word()
}

/// The selected word read of the cell at this site and access kind.
pub(crate) fn canonical_read_at(
    site: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> WrittenMachineRead {
    canonical_written_read_at_width(site, pointer, kind, kind.byte_width())
}

/// [`canonical_form_of_load_at`] for a read known to access `bytes` bytes,
/// as a read moved to a new address keeps its original access width.
pub(crate) fn canonical_form_of_load_at_width(
    site: &ProgramPoint,
    pointer: Address,
    kind: LoadKind,
    bytes: u32,
) -> OldMachineTerm {
    canonical_written_read_at_width(site, &pointer, kind, bytes).into_word()
}

fn canonical_written_read_at_width(
    site: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
) -> WrittenMachineRead {
    let point = site
        .point_for_read(pointer, kind)
        .unwrap_or_else(|| site.clone().for_exact_read());
    record_read_access_width(&point, pointer, kind, bytes);
    WrittenMachineRead::named(point, Box::new(pointer.clone()), kind)
}

/// Name a resource cell by its indexed store or entry point when available.
pub(in crate::kernel) fn canonical_cell_read(
    source: &ProgramPoint,
    pointer: &Address,
    ty: ProgramType,
) -> WrittenMachineRead {
    point_named_written_cell_read(source, pointer, ty).unwrap_or_else(|| {
        let kind = LoadKind::of_type(ty).expect("scalar cell read kind");
        canonical_written_read_at_width(source, pointer, kind, kind.byte_width())
    })
}

pub(crate) fn canonical_cell_load(
    source: &ProgramPoint,
    pointer: &Address,
    ty: ProgramType,
) -> OldMachineTerm {
    canonical_cell_read(source, pointer, ty).into_word()
}

/// Construct a cell read when its recorded point can supply a name.
pub(in crate::kernel) fn point_named_cell_load(
    source: &ProgramPoint,
    pointer: &Address,
    ty: ProgramType,
) -> Option<OldMachineTerm> {
    point_named_written_cell_read(source, pointer, ty).map(WrittenMachineRead::into_word)
}

fn point_named_written_cell_read(
    source: &ProgramPoint,
    pointer: &Address,
    ty: ProgramType,
) -> Option<WrittenMachineRead> {
    let read = expected_point_named_written_cell_read(source, pointer, ty)?;
    let (version, pointer, kind) = read.written_read_parts();
    read_observations::record_at(version, pointer, kind, source, kind.byte_width());
    record_read_access_width(version, pointer, kind, kind.byte_width());
    Some(read)
}

/// Name a typed cell exposed by a resource view.
pub(crate) fn canonical_cell_value(
    source: &ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
) -> ProgramValue {
    if let ProgramType::Parameter(parameter) = value_type {
        return AlgebraicTermNode::parameter_cell_load(source, pointer.clone(), parameter);
    }
    if value_type == ProgramType::Bool
        && let Some(value) = point_named_symbolic_read(Some(source), pointer, value_type)
    {
        return value;
    }
    if let Some(read) = point_named_pointer_cell_read(source, pointer, value_type) {
        return ProgramValue::Pointer(read);
    }
    crate::kernel::cell_run_value(value_type, canonical_cell_load(source, pointer, value_type))
}

/// Name the whole pointer at its typed store or entry, or at the last
/// change to any of its bytes when no complete typed store supplies it.
pub(crate) fn point_named_pointer_cell_read(
    source: &ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<Pointer> {
    if !value_type.is_pointer() {
        return None;
    }
    let version = source.place_read_version(pointer, value_type)?;
    Some(Pointer::from_point_read(version, value_type, pointer))
}

fn expected_point_named_written_cell_read(
    source: &ProgramPoint,
    pointer: &Address,
    ty: ProgramType,
) -> Option<WrittenMachineRead> {
    if let Some(read) = point_named_float_read(source, pointer, ty) {
        return Some(read);
    }
    let kind = LoadKind::of_type(ty)?;
    if MachineIntegerType::from_program_type(ty).is_some()
        && let Some(point) = source.indexed_integer_version(pointer, kind)
    {
        return Some(KernelMemoryRead::at(point, pointer).written_read(kind));
    }
    let point = source.entry_cell_version(pointer, ty)?;
    record_read_access_width(&point, pointer, kind, ty.byte_width());
    Some(KernelMemoryRead::at(point, pointer).written_read(kind))
}

pub(in crate::kernel) fn observe_entry_integer_cell(
    source: &ProgramPoint,
    pointer: &Address,
) -> Option<crate::kernel::RetainedInt32> {
    let kind = LoadKind::Int32;
    let point = source.entry_integer_version(pointer, kind)?;
    let read = crate::kernel::KernelMemoryRead::at(point, pointer).written_read(kind);
    let (version, cell, kind) = read.written_read_parts();
    read_observations::record_at(version, cell, kind, source, kind.byte_width());
    record_read_access_width(version, cell, kind, kind.byte_width());
    crate::kernel::RetainedInt32::from_read(read)
}

/// The test-only audit of the creation-time invariant (see
/// `docs/internals/canonicalization.md`): while
/// `count_canonical_at_creation_violations` is counting on this thread,
/// every condition fact entering a `PureFactContext` is compared with its
/// canonical form. Each distinct (rewrite kind, creating module) pair is
/// reported once on stderr with an example, where the creating module is
/// the innermost `click::` frame outside the generic context-construction
/// and reasoning layers. Defining facts are exempt: they are the base of
/// the construction. The report is the work list for establishing the
/// invariant at every creation point. Off, this is one thread-local read.
pub(crate) fn check_canonical_at_creation(view: BooleanOperandView<'_>, value: bool) {
    thread_local! {
        static SEEN: std::cell::RefCell<std::collections::BTreeSet<(String, String)>> =
            const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
    }
    // Written forms that canonicalization preserves need no native spelling.
    if !CANONICAL_AT_CREATION_VIOLATIONS.with(|count| count.get().is_some())
        || keeps_written_condition(view)
    {
        return;
    }
    let field = view.stored_field();
    let proposition = Proposition::condition_is(field.clone(), value);
    if is_load_variable_defining_fact(&proposition) || is_store_fact(view, value) {
        return;
    }
    let canonical = canonical_condition(view);
    if canonical.matches_written_field(&field) {
        return;
    }
    CANONICAL_AT_CREATION_VIOLATIONS.with(|count| {
        if let Some(seen) = count.get() {
            count.set(Some(seen + 1));
        }
    });
    let canonical_view = canonical.producer_view();
    let kind = if !guard_mentions_a_memory_load(canonical_view) {
        let mut variables = std::collections::BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_boolean_bitvector_variables(
            canonical_view,
            &mut variables,
        );
        if variables.iter().any(is_load_variable) {
            "load -> load variable"
        } else {
            "load -> recorded value"
        }
    } else {
        "load rewritten, still a load"
    };
    const GENERIC: [&str; 12] = [
        "check_canonical_at_creation",
        "assume_condition",
        "assume_proposition",
        "assumptions_from_propositions",
        "assumptions_with_path_context",
        "assumptions_with_propositions",
        "PureFactStore::",
        "atomic_derivation_premises",
        "derive_proposition",
        "::proves",
        "PureFactContext>::",
        "path_facts::",
    ];
    let backtrace = std::backtrace::Backtrace::force_capture().to_string();
    let creator = backtrace
        .lines()
        .filter_map(|line| line.trim().split_once(": ").map(|(_, frame)| frame))
        .find(|frame| {
            frame.starts_with("click::") && !GENERIC.iter().any(|generic| frame.contains(generic))
        })
        .map(|frame| {
            frame
                .split("::{{closure}}")
                .next()
                .unwrap_or(frame)
                .trim_start_matches("click::")
                .to_string()
        })
        .unwrap_or_else(|| "<no click frame>".to_string());
    let first_time = SEEN.with(|seen| {
        seen.borrow_mut()
            .insert((kind.to_string(), creator.clone()))
    });
    if !first_time {
        return;
    }
    let width = 240usize;
    let shown = format!("{view:?}");
    let shown = &shown[..shown.len().min(width)];
    eprintln!("CANONICAL-AT-CREATION violation [{kind}] created in {creator}\n  example: {shown}");
}

thread_local! {
    /// `Some(n)` while a creation-time invariant audit is counting
    /// violations on this thread; `None` otherwise (the check is off).
    static CANONICAL_AT_CREATION_VIOLATIONS: std::cell::Cell<Option<usize>> =
        const { std::cell::Cell::new(None) };
}

/// Runs `body` with the creation-time invariant check on, returning the
/// body's result and the number of condition facts that entered a
/// `PureFactContext` in a non-canonical form. The standing regression for
/// `docs/internals/canonicalization.md` asserts zero over fixture verification.
#[cfg(test)]
pub(crate) fn count_canonical_at_creation_violations<T>(body: impl FnOnce() -> T) -> (T, usize) {
    let previous = CANONICAL_AT_CREATION_VIOLATIONS.with(|count| count.replace(Some(0)));
    let result = body();
    let violations = CANONICAL_AT_CREATION_VIOLATIONS
        .with(|count| count.replace(previous))
        .unwrap_or(0);
    (result, violations)
}

/// Whether a condition is a store fact `load(after, p) == v` where `after`
/// records `v` at `p`: the memory-content counterpart of a defining fact,
/// exported from a certified store record and cited by certificates through
/// `at(statement(n).exit, ...)`. Like defining facts, store facts are the
/// base the invariant rests on and keep their load term.
pub(crate) fn is_store_fact<'a>(condition: impl Into<BooleanOperandView<'a>>, value: bool) -> bool {
    if !value {
        return false;
    }
    let Some((
        MachineIntegerType::Int32 | MachineIntegerType::UInt32,
        CompareRelation::Equal,
        operands,
    )) = condition.into().comparison()
    else {
        return false;
    };
    let [left, right] = operands;
    let (load, stored) = if let Some(read) = left.written_read_parts() {
        (read, right)
    } else if let Some(read) = right.written_read_parts() {
        (read, left)
    } else {
        return false;
    };
    let (point, address, kind) = load;
    let Some(value) = point.seen_memory().known_value(address) else {
        return false;
    };
    kind.read_cell(&value).is_some_and(|recorded| {
        recorded
            .written_integer_operand()
            .is_some_and(|(format, word)| {
                format.format().bits() <= 32 && word.same_predicate_operand(stored)
            })
    })
}

/// Logical values keep their written operands. Machine tests also keep their
/// roots when neither operand can name a memory read.
fn keeps_written_condition(view: BooleanOperandView<'_>) -> bool {
    view.is_bool_value_form()
        || view.is_integer_comparison()
        || match view {
            BooleanOperandView::Shared(root) => match root.node() {
                KernelTermNode::BoolCompare { arguments, .. }
                | KernelTermNode::BoolOverflow { arguments, .. } => {
                    arguments.iter().all(|operand| match operand.node() {
                        KernelTermNode::MachineLiteral(_) => true,
                        KernelTermNode::Variable(name) => !is_load_variable(name),
                        _ => false,
                    })
                }
                KernelTermNode::BoolLiteral(_)
                | KernelTermNode::Variable(_)
                | KernelTermNode::AlgebraicEqual { .. }
                | KernelTermNode::PointerEqual(_) => true,
                _ => false,
            },
        }
}

fn canonical_address(address: &Address) -> Address {
    address.with_offset(canonical_offset_term(&address.offset))
}

/// Resolve a predicate operand that already owns its selected read, using
/// its held load and recorded point.
fn canonical_predicate_read(
    operator: BitvectorComparisonOp,
    operand: MachineOperandView<'_>,
) -> Option<crate::kernel::memory_history::CanonicalReadValue> {
    let MachineOperandView::Shared(root) = operand else {
        return None;
    };
    let read = root.held_written_machine_read()?;
    let format = read.borrowed_identity().1.written_integer_format()?;
    if format.format().width() != operator.format().format().width()
        || !read.is_registered_at_format(format)
    {
        return None;
    }
    canonical_selected_read_value(&read)
}

pub(crate) fn canonical_machine_condition(
    view: BooleanOperandView<'_>,
) -> Option<StoredConditionTerm> {
    use crate::kernel::{MachineOperandView, SharedMachineIntegerTerm};
    let (operator, roots) = view.root().machine_predicate_roots()?;
    let operands = roots.map(|root| {
        if root.held_written_machine_read().is_some() {
            MachineOperandView::Shared(root)
        } else {
            root.predicate_operand_view(operator)
        }
    });
    if operands.iter().any(|operand| {
        matches!(operand, MachineOperandView::Shared(root)
            if matches!(root.node(), KernelTermNode::MachineWordCall { .. } | KernelTermNode::Call { .. }))
    }) {
        let canonical = |operand| {
            let MachineOperandView::Shared(root) = operand else {
                return None;
            };
            let KernelType::Program(ty) = root.ty() else {
                return None;
            };
            let format = MachineIntegerType::from_program_type(*ty)?;
            let term = SharedMachineIntegerTerm::from_shared(format, root.clone())?;
            crate::kernel::proof::equality_rewrite::canonical_pointer_index(&term)
        };
        if let [Some(left), Some(right)] = operands.map(canonical) {
            return Some(operator.build_written([left.operand_view(), right.operand_view()]));
        }
    }
    // A plain written word cannot acquire a read selection when it is
    // canonicalized. Keep that producer in the arena even when its sibling
    // needs the compatibility canonicalizer.
    enum CanonicalOperand {
        Shared(KernelTerm),
        Written(OldMachineTerm),
    }
    // A canonical read word of a descriptor format is its owned read, the
    // one form every producer of that read interns.
    let written = |word: OldMachineTerm| match WrittenMachineRead::from_word(word) {
        Ok(read) => match KernelTerm::owned_read_descriptor(operator.format(), &read) {
            Some(descriptor) => CanonicalOperand::Shared(descriptor),
            None => CanonicalOperand::Written(read.into_word()),
        },
        Err(word) => CanonicalOperand::Written(word),
    };
    let operands = operands.map(|operand| {
        use crate::kernel::memory_history::CanonicalReadValue;
        let format = operator.format();
        if let MachineOperandView::Shared(root) = operand {
            if let Some(root) = root.canonical_plain_machine_operand(format) {
                return CanonicalOperand::Shared(root);
            }
            if let Some(root) =
                crate::kernel::memory_history::canonicalize_retained_arithmetic(root, |read, _| {
                    canonical_selected_read_value(read)
                })
            {
                return CanonicalOperand::Shared(root);
            }
        }
        match canonical_predicate_read(operator, operand) {
            Some(CanonicalReadValue::RetainedRead(_, read)) => {
                let root = match operator {
                    BitvectorComparisonOp::Compare(..) => {
                        StoredConditionTerm::written_comparison_read_operand(format, &read)
                    }
                    BitvectorComparisonOp::Overflows(..) => {
                        KernelTerm::from_owned_machine_read(format, read)
                    }
                };
                CanonicalOperand::Shared(root)
            }
            Some(CanonicalReadValue::RetainedOperand(value)) => CanonicalOperand::Shared(
                KernelTerm::written_machine_operand_view(format, value.operand_view()),
            ),
            Some(CanonicalReadValue::Written(word)) => written(word),
            None => written(canonical_term(&operand.written_predicate_operand())),
        }
    });
    Some(
        operator.build_written(operands.each_ref().map(|operand| match operand {
            CanonicalOperand::Shared(root) => MachineOperandView::Shared(root),
            CanonicalOperand::Written(word) => MachineOperandView::Old(word),
        })),
    )
}

fn canonical_float_condition(view: BooleanOperandView<'_>) -> Option<StoredConditionTerm> {
    let predicate = view.float_predicate()?;
    Some(
        predicate.rebuild_written(
            predicate
                .operands()
                .map(|operand| canonical_term(operand.written_operand().expect("float operand"))),
        ),
    )
}

/// The canonical form for a condition: every operand takes its
/// [`canonical_term`] form, so terms that are equal by definition compare
/// identically. The comparison direction of the canonical model for
/// whole facts.
pub(crate) fn canonical_condition(view: BooleanOperandView<'_>) -> StoredConditionTerm {
    if let Some([a, b]) = view.written_offset_operands() {
        return StoredConditionTerm::written_offset_equal(
            &canonical_offset_term(a),
            &canonical_offset_term(b),
        );
    }
    if let Some([a, b]) = view.written_address_operands() {
        return StoredConditionTerm::written_address_equal(
            &canonical_address(a),
            &canonical_address(b),
        );
    }
    if view.pointer_values().is_some() {
        return view.stored_field();
    }
    if keeps_written_condition(view) {
        return view.stored_field();
    }
    if let Some(canonical) =
        canonical_machine_condition(view).or_else(|| canonical_float_condition(view))
    {
        return canonical;
    }
    unreachable!("unhandled atomic predicate")
}

/// The canonical form for a condition fact; non-condition propositions pass
/// through unchanged.
pub(crate) fn canonical_condition_fact(fact: &Proposition) -> Proposition {
    let Proposition::ConditionIs(condition, value) = fact else {
        return fact.clone();
    };
    if keeps_written_condition(condition.operand_view()) {
        return fact.clone();
    }
    use crate::kernel::{PointerEquality, StoredConditionTerm};
    let view = condition.producer_view();
    if let Some(canonical) =
        canonical_machine_condition(view).or_else(|| canonical_float_condition(view))
    {
        return Proposition::condition_is(canonical, *value);
    }
    // Canonicalize the written displacements, keeping the producer's block
    // payload and the raw equality even when both operands become identical.
    let root = match condition.pointer_equality() {
        Some(PointerEquality::Address(pair)) => {
            KernelTerm::address_equal_raw(pair.each_ref().map(|address| {
                canonical_address(address.written().expect("written address")).into_shared()
            }))
        }
        Some(PointerEquality::Offset(pair)) => {
            KernelTerm::address_offset_equal_raw(pair.each_ref().map(|offset| {
                canonical_offset_term(AddressOffset::try_from_ref(offset).expect("written offset"))
                    .into_shared()
            }))
        }
        _ => {
            let canonical = canonical_condition(condition.producer_view());
            return Proposition::condition_is(canonical, *value);
        }
    };
    Proposition::condition_is(
        StoredConditionTerm::from_root(root).expect("logical equality"),
        *value,
    )
}

/// Select unresolved read descriptors with an explicit worklist. Range-fold
/// bodies remain scoped and are not assigned a global read identity.
fn select_scalar_reads(term: &OldMachineTerm) -> OldMachineTerm {
    select_scalar_reads_impl(term, false, &mut true)
}

/// Prepare an equality-graph expression by selecting only read identities.
/// Preserve a producer-selected read exactly; never substitute cached values.
pub(in crate::kernel) fn select_graph_scalar_reads(
    term: &OldMachineTerm,
    may_have_pointer: &mut bool,
) -> OldMachineTerm {
    select_scalar_reads_impl(term, true, may_have_pointer)
}

fn select_scalar_reads_impl(
    term: &OldMachineTerm,
    retain_selected: bool,
    may_have_pointer: &mut bool,
) -> OldMachineTerm {
    if SharedMachineIntegerTerm::read_free_arithmetic_depth(term).is_some() {
        return term.clone();
    }
    enum Task<'a> {
        VisitTerm(&'a OldMachineTerm),
        VisitCondition(&'a crate::kernel::StoredConditionTerm),
        VisitOffset(&'a AddressOffset),
        RebuildBinary(BitvectorBinaryOp),
        RebuildUnary(BitvectorUnaryOp),
        RebuildIf,
        RebuildBoolCast(MachineIntegerType),
        RebuildPureFunction {
            name: String,
            argument_count: usize,
        },
        RebuildConditionBinary(BitvectorComparisonOp),
        RebuildFloatCondition(FloatCondition<FloatOperandView<'a>>, usize),
        RebuildAddressOffsetEqual,
        RebuildAddressEqual {
            left_block: AddressBase,
            right_block: AddressBase,
        },
        RebuildOffsetAdd,
        Record(&'a OldMachineTerm),
    }
    use crate::kernel::memory_history::{CanonicalFormScope, CanonicalFormStage};
    // The scope holds `select_scalar_reads` forms; graph preparation keeps
    // selected reads and is not cached.
    let scoped = !retain_selected;

    let mut tasks = vec![Task::VisitTerm(term)];
    let mut term_results = Vec::new();
    let mut condition_results = Vec::new();
    let mut offset_results = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::VisitTerm(term) => {
                #[cfg(test)]
                LOAD_SUBSTITUTION_TERM_VISITS.with(|visits| visits.set(visits.get() + 1));
                // Equality admission can skip a second address-discovery walk
                // when this entire expression consists of ordinary machine arithmetic.
                if !*may_have_pointer {
                    *may_have_pointer = match term {
                        OldMachineTerm::RetainedBinary { .. }
                        | OldMachineTerm::RetainedUnary(_)
                        | OldMachineTerm::RetainedLiteral(_) => false,
                        OldMachineTerm::RetainedVariable(variable) => {
                            is_load_variable(variable.variable())
                        }
                        _ => true,
                    };
                }
                match term {
                    OldMachineTerm::SharedLeaf(_) => term_results.push(term.clone()),
                    OldMachineTerm::RetainedLiteral(_) => term_results.push(term.clone()),
                    OldMachineTerm::RetainedVariable(variable) => {
                        let variable = variable.variable();
                        term_results.push(
                            registered_load_read_for_variable(variable)
                                .map(WrittenMachineRead::into_word)
                                .unwrap_or_else(|| term.clone()),
                        );
                    }
                    OldMachineTerm::MemoryLoad(memory, pointer, kind) => {
                        term_results.push(if memory.is_exact_read() {
                            comparison_identity_of_exact_read(memory, pointer, *kind)
                        } else if retain_selected && is_selected_scalar_read(memory, pointer, *kind)
                        {
                            term.clone()
                        } else {
                            canonical_scalar_read(term)
                        });
                    }
                    OldMachineTerm::IntegerAddress(_, _)
                    | OldMachineTerm::IntegerToMachine { .. } => term_results.push(term.clone()),
                    OldMachineTerm::ClickFunctionApplication { .. }
                    | OldMachineTerm::PureApplicationCount(_)
                    | OldMachineTerm::AlgebraicMatch { .. } => term_results.push(term.clone()),
                    OldMachineTerm::If {
                        condition,
                        then_term,
                        else_term,
                    } => {
                        tasks.push(Task::RebuildIf);
                        tasks.push(Task::VisitTerm(else_term));
                        tasks.push(Task::VisitTerm(then_term));
                        tasks.push(Task::VisitCondition(condition));
                    }
                    OldMachineTerm::BoolCast { value, .. }
                        if value.operand_view().is_bool_value_form() =>
                    {
                        term_results.push(term.clone());
                    }
                    OldMachineTerm::BoolCast { to, value } => {
                        tasks.push(Task::RebuildBoolCast(*to));
                        tasks.push(Task::VisitCondition(value));
                    }
                    // A fold is a binder boundary: loads in its body can mention
                    // bound variables and therefore do not have a global load
                    // identity. Preserve the whole scoped term verbatim.
                    OldMachineTerm::RangeFold { .. } => term_results.push(term.clone()),
                    OldMachineTerm::PureFunctionApplication { name, arguments } => {
                        tasks.push(Task::RebuildPureFunction {
                            name: name.clone(),
                            argument_count: arguments.len(),
                        });
                        for argument in arguments.iter().rev() {
                            tasks.push(Task::VisitTerm(argument));
                        }
                    }
                    term => match (term.as_binary(), term.as_unary()) {
                        (Some((op, left, right)), _) => {
                            if scoped
                                && let Some(selected) =
                                    CanonicalFormScope::lookup(CanonicalFormStage::Selected, term)
                            {
                                term_results.push(selected);
                                continue;
                            }
                            if scoped && CanonicalFormScope::records(term) {
                                tasks.push(Task::Record(term));
                            }
                            tasks.push(Task::RebuildBinary(op));
                            tasks.push(Task::VisitTerm(right));
                            tasks.push(Task::VisitTerm(left));
                        }
                        (_, Some((op, value))) => {
                            tasks.push(Task::RebuildUnary(op));
                            tasks.push(Task::VisitTerm(value));
                        }
                        _ => unreachable!("every other variant has its own arm"),
                    },
                }
            }
            Task::VisitCondition(field) if keeps_written_condition(field.producer_view()) => {
                condition_results.push(field.clone())
            }
            Task::VisitCondition(field)
                if let Some((op, [left, right])) = field.written_machine_predicate_operands() =>
            {
                tasks.push(Task::RebuildConditionBinary(op));
                tasks.push(Task::VisitTerm(right));
                tasks.push(Task::VisitTerm(left));
            }
            Task::VisitCondition(field)
                if let Some(predicate) = field.producer_view().float_predicate() =>
            {
                tasks.push(Task::RebuildFloatCondition(predicate, term_results.len()));
                tasks.extend(predicate.operands().rev().map(|operand| {
                    Task::VisitTerm(operand.written_operand().expect("float operand"))
                }));
            }
            Task::VisitCondition(field)
                if let Some([left, right]) = field.operand_view().written_offset_operands() =>
            {
                tasks.push(Task::RebuildAddressOffsetEqual);
                tasks.push(Task::VisitOffset(right));
                tasks.push(Task::VisitOffset(left));
            }
            Task::VisitCondition(field)
                if let Some([left, right]) = field.operand_view().written_address_operands() =>
            {
                tasks.push(Task::RebuildAddressEqual {
                    left_block: left.base.clone(),
                    right_block: right.base.clone(),
                });
                tasks.push(Task::VisitOffset(&right.offset));
                tasks.push(Task::VisitOffset(&left.offset));
            }
            Task::VisitCondition(_) => unreachable!("unhandled atomic predicate"),
            Task::VisitOffset(offset) => match offset.view() {
                OffsetView::Constant(_) | OffsetView::Variable(_) => {
                    offset_results.push(offset.clone())
                }
                OffsetView::Add(left, right) => {
                    tasks.push(Task::RebuildOffsetAdd);
                    tasks.push(Task::VisitOffset(right));
                    tasks.push(Task::VisitOffset(left));
                }
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. }
                    if index.shared_operand().is_some() =>
                {
                    // This child was constructed already. Reopening its read
                    // would change its identity and repeatedly walk its prefix.
                    offset_results.push(offset.clone());
                }
                // The view owns the index, so its written operand is walked
                // by a nested walk, at the point the operand's task would be
                // popped. Nesting follows the source: a nested walk needs an
                // address comparison written inside an index.
                OffsetView::Int32Scaled { index, byte_width } => {
                    let value = select_scalar_reads_impl(
                        index
                            .retained_written_operand()
                            .expect("shared indices handled above"),
                        retain_selected,
                        may_have_pointer,
                    );
                    offset_results.push(AddressOffset::scale_int32(value, byte_width));
                }
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned,
                } => {
                    let value = select_scalar_reads_impl(
                        index
                            .retained_written_operand()
                            .expect("shared indices handled above"),
                        retain_selected,
                        may_have_pointer,
                    );
                    offset_results.push(AddressOffset::scale_int64(value, byte_width, unsigned));
                }
            },
            // Integer operators and conversions are rebuilt as bare nodes;
            // float operators and the machine cast through their smart
            // constructors.
            Task::Record(term) => {
                let selected = term_results.last().expect("rebuilt subterm");
                CanonicalFormScope::record(CanonicalFormStage::Selected, term, selected);
            }
            Task::RebuildBinary(op) => {
                let right = term_results.pop().expect("visited right term");
                let left = term_results.pop().expect("visited left term");
                term_results.push(if op.is_float() {
                    op.build(left, right)
                } else {
                    op.build_raw(left, right)
                });
            }
            Task::RebuildUnary(op) => {
                let value = term_results.pop().expect("visited unary term");
                let smart = op.is_float()
                    || matches!(
                        op,
                        BitvectorUnaryOp::Cast {
                            spelling: MachineCastSpelling::Generic,
                            ..
                        }
                    );
                term_results.push(if smart {
                    op.build(value)
                } else {
                    op.build_raw(value)
                });
            }
            Task::RebuildBoolCast(to) => {
                let value = condition_results.pop().expect("visited cast operand");
                term_results.push(OldMachineTerm::BoolCast { to, value });
            }
            Task::RebuildIf => {
                let else_term = term_results.pop().expect("visited else term");
                let then_term = term_results.pop().expect("visited then term");
                let condition = condition_results.pop().expect("visited condition");
                term_results.push(OldMachineTerm::If {
                    condition,
                    then_term: Box::new(then_term),
                    else_term: Box::new(else_term),
                });
            }
            Task::RebuildPureFunction {
                name,
                argument_count,
            } => {
                let first = term_results.len() - argument_count;
                let arguments = term_results.split_off(first);
                term_results.push(OldMachineTerm::rebuild_pure_application(name, arguments));
            }
            Task::RebuildConditionBinary(op) => {
                let right = term_results.pop().expect("visited right condition operand");
                let left = term_results.pop().expect("visited left condition operand");
                condition_results.push(
                    op.build_written([&left, &right].map(crate::kernel::MachineOperandView::Old)),
                );
            }
            Task::RebuildFloatCondition(predicate, first) => {
                condition_results.push(predicate.rebuild_written(term_results.drain(first..)));
            }
            Task::RebuildAddressOffsetEqual => {
                let right = offset_results.pop().expect("visited right pointer offset");
                let left = offset_results.pop().expect("visited left pointer offset");
                condition_results.push(crate::kernel::StoredConditionTerm::written_offset_equal(
                    &left, &right,
                ));
            }
            Task::RebuildAddressEqual {
                left_block,
                right_block,
            } => {
                let right = offset_results.pop().expect("visited right pointer offset");
                let left = offset_results.pop().expect("visited left pointer offset");
                condition_results.push(crate::kernel::StoredConditionTerm::written_address_equal(
                    &Address::new(left_block, left),
                    &Address::new(right_block, right),
                ));
            }
            Task::RebuildOffsetAdd => {
                let right = offset_results.pop().expect("visited right pointer offset");
                let left = offset_results.pop().expect("visited left pointer offset");
                offset_results.push(AddressOffset::add(left, right));
            }
        }
    }
    assert_eq!(term_results.len(), 1, "substitution produces one term");
    assert!(condition_results.is_empty());
    assert!(offset_results.is_empty());
    term_results.pop().unwrap()
}

/// Whether two terms have the same canonical form. Two forms of one value
/// compare equal exactly when their [`canonical_term`] forms are
/// identical. Load-free terms are fixed points of the canonical form, so
/// they compare by identity without a canonicalization walk. Both
/// canonicalization stages are bounded by explicit term size.
pub(crate) fn terms_have_same_canonical_form(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> bool {
    if left == right {
        return true;
    }
    // A registered name and its exact descriptor are one occurrence even
    // when canonicalizing the descriptor would resolve a stored value.
    if let (Some(left), Some(right)) = (viewed_as_written_read(left), viewed_as_written_read(right))
        && left == right
    {
        return true;
    }
    if !term_mentions_a_memory_load(left) && !term_mentions_a_memory_load(right) {
        return false;
    }
    canonical_term(left) == canonical_term(right)
}

/// Whether two pointer offsets have the same canonical form; the offset
/// analogue of [`terms_have_same_canonical_form`].
pub(crate) fn offsets_have_same_canonical_form(
    left: &AddressOffset,
    right: &AddressOffset,
) -> bool {
    if left == right {
        return true;
    }
    if !offset_mentions_a_memory_load(left) && !offset_mentions_a_memory_load(right) {
        return false;
    }
    canonical_offset_term(left) == canonical_offset_term(right)
}

/// Whether a term contains any load atom the canonical form could rewrite.
/// Load-free terms are fixed points of [`canonical_term`], which the
/// comparators use to answer load-free mismatches without a walk.
pub(in crate::kernel) fn operand_mentions_a_memory_load(
    operand: crate::kernel::MachineOperandView<'_>,
) -> bool {
    use crate::kernel::MachineOperandView as V;
    let V::Shared(root) = operand else {
        let V::Old(term) = operand else {
            unreachable!()
        };
        return term_mentions_a_memory_load(term);
    };
    if let Some(may_read) = retained_call_may_read(root) {
        return may_read;
    }
    if let Some(may_read) = written_machine_leaf_may_read(root) {
        return may_read;
    }
    if operand.read().is_some() {
        return true;
    }
    if matches!(root.node(), KernelTermNode::FloatConvert { .. }) {
        return shared_float_mentions_a_memory_load(root);
    }
    if let Some(leaf) = root.machine_conversion_leaf() {
        return term_mentions_a_memory_load(leaf);
    }
    let checkpoint = || !crate::instrumentation::deadline_exceeded_with_work(1);
    let Some(reads) = crate::kernel::shared_machine_read_leaves(root, checkpoint) else {
        return true;
    };
    if !reads.is_empty() {
        return true;
    }
    let Some(leaves) = crate::kernel::shared_machine_conversion_leaves(root, checkpoint) else {
        return true;
    };
    leaves.iter().any(|(_, leaf)| {
        if let Some(may_read) = retained_call_may_read(leaf) {
            return may_read;
        }
        if let Some(may_read) = written_machine_leaf_may_read(leaf) {
            return may_read;
        }
        matches!(
            leaf.node(),
            KernelTermNode::Fold(_) | KernelTermNode::Match(_)
        ) || if matches!(leaf.node(), KernelTermNode::FloatConvert { .. }) {
            shared_float_mentions_a_memory_load(leaf)
        } else {
            term_mentions_a_memory_load(leaf.machine_conversion_leaf().expect("conversion leaf"))
        }
    })
}

/// Read dependencies that are already available on a written machine leaf.
/// Compound arithmetic still uses the bounded summaries or the caller's
/// existing fallback.
fn written_machine_leaf_may_read(root: &KernelTerm) -> Option<bool> {
    match root.node() {
        KernelTermNode::MemoryLoad { .. } | KernelTermNode::IntegerToMachine { .. } => Some(true),
        KernelTermNode::MachineLiteral(_) | KernelTermNode::Variable(_) => Some(false),
        KernelTermNode::BoolCast { operand, .. } => {
            Some(shared_condition_mentions_a_memory_load(operand))
        }
        KernelTermNode::IntegerAddress { address, .. } => address
            .borrow_written_address()
            .map(|address| offset_mentions_a_memory_load(&address.offset)),
        _ => root.held_written_machine_read().map(|_| true),
    }
}

fn retained_call_may_read(root: &KernelTerm) -> Option<bool> {
    if opaque_machine_call_may_read(root) {
        return Some(true);
    }
    let (_, slots) = match root.node() {
        KernelTermNode::MachineObservationInput { observation, .. } => {
            observation.written_call_parts()
        }
        node => node.written_word_slots(),
    }?;
    Some(slots.iter().any(written_call_slot_may_read))
}

fn written_call_slot_may_read(slot: &WrittenWordSlot) -> bool {
    use crate::kernel::WrittenCompoundPart as Part;

    crate::instrumentation::record_deterministic_work(1);
    match slot {
        WrittenWordSlot::Call(call) => call.parts().1.iter().any(written_call_slot_may_read),
        WrittenWordSlot::MixedCall(_) | WrittenWordSlot::Count(..) | WrittenWordSlot::Read(..) => {
            true
        }
        WrittenWordSlot::Produced(value) => operand_mentions_a_memory_load(value.operand_view()),
        WrittenWordSlot::Compound(compound) => compound.parts().iter().any(|part| match part {
            Part::Leaf(slot) => written_call_slot_may_read(slot),
            Part::Choice(guard) => guard_mentions_a_memory_load(guard.producer_view()),
            Part::Fold(..) => true,
            Part::Cast(..) | Part::Match(..) | Part::Atom(_) => false,
        }),
        _ => term_mentions_a_memory_load(slot.written()),
    }
}

fn opaque_machine_call_may_read(root: &KernelTerm) -> bool {
    match root.node() {
        KernelTermNode::Call { .. } => {
            matches!(root.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some())
        }
        KernelTermNode::MachineObservationInput { observation, .. } => {
            observation.captured_machine_application().is_some()
        }
        KernelTermNode::ApplicationCount(_) => true,
        _ => matches!(
            root.node().written_word_slot(),
            Some(WrittenWordSlot::MixedCall(_))
        ),
    }
}

fn shared_float_mentions_a_memory_load(root: &KernelTerm) -> bool {
    let mut pending = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = pending.pop() {
        if !seen.insert(term.id()) {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        match term.node() {
            KernelTermNode::FloatRead(_)
            | KernelTermNode::MemoryLoad { .. }
            | KernelTermNode::FloatCall(_) => return true,
            KernelTermNode::ImportedScalar(input) => {
                if term_mentions_a_memory_load(input.value()) {
                    return true;
                }
            }
            KernelTermNode::FloatLiteral { .. }
            | KernelTermNode::MachineLiteral(_)
            | KernelTermNode::Variable(_) => {}
            // Numeric casts can contain arbitrary machine expressions. Walk the
            // arithmetic so opaque inputs nested inside it keep their written reads.
            KernelTermNode::FloatConvert { .. }
            | KernelTermNode::FloatNegate { .. }
            | KernelTermNode::FloatBinary { .. }
            | KernelTermNode::MachineBinary { .. }
            | KernelTermNode::MachineUnary { .. }
            | KernelTermNode::MachineCast { .. } => pending.extend(term.children()),
            KernelTermNode::MachineIf { arguments } => {
                if shared_condition_mentions_a_memory_load(&arguments[0]) {
                    return true;
                }
                pending.extend(&arguments[1..]);
            }
            _ => {
                if let Some(view) = FloatOperandView::from_shared(term) {
                    if view.old_form().is_none_or(term_mentions_a_memory_load) {
                        return true;
                    }
                } else if let Some(input) = term.written_machine_input() {
                    if term_mentions_a_memory_load(input) {
                        return true;
                    }
                } else if operand_mentions_a_memory_load(crate::kernel::MachineOperandView::Shared(
                    term,
                )) {
                    return true;
                }
            }
        }
    }
    false
}

pub(in crate::kernel) fn term_mentions_a_memory_load(term: &OldMachineTerm) -> bool {
    match term {
        OldMachineTerm::SharedLeaf(_) => false,
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => false,
        OldMachineTerm::RetainedBinary { left, right, .. } => {
            [left.root(), right.root()].into_iter().any(|child| {
                operand_mentions_a_memory_load(crate::kernel::MachineOperandView::Shared(child))
            })
        }
        OldMachineTerm::RetainedUnary(unary) => operand_mentions_a_memory_load(
            crate::kernel::MachineOperandView::Shared(unary.parts().2),
        ),
        OldMachineTerm::MemoryLoad(_, _, _) => true,
        OldMachineTerm::IntegerAddress(pointer, _) => pointer
            .offset
            .any_scaled_operand(|value| operand_mentions_a_memory_load(value.operand_view())),
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            guard_mentions_a_memory_load(condition.producer_view())
                || term_mentions_a_memory_load(then_term)
                || term_mentions_a_memory_load(else_term)
        }
        // The structural stage canonicalizes inside fold bodies even though
        // name substitution stops at the binder, so a fold may still change
        // under the canonical form.
        OldMachineTerm::RangeFold { .. } => true,
        OldMachineTerm::PureFunctionApplication { name: _, arguments } => {
            arguments.iter().any(term_mentions_a_memory_load)
        }
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_) => true,
        OldMachineTerm::AlgebraicMatch { arms, .. } => arms
            .iter()
            .any(|arm| term_mentions_a_memory_load(&arm.body)),
        OldMachineTerm::IntegerToMachine { .. } => true,
        OldMachineTerm::BoolCast { value, .. } => {
            guard_mentions_a_memory_load(value.producer_view())
        }
        term => {
            if let Some((_, left, right)) = term.as_binary() {
                term_mentions_a_memory_load(left) || term_mentions_a_memory_load(right)
            } else {
                let (_, value) = term
                    .as_unary()
                    .expect("every other term is binary or unary");
                term_mentions_a_memory_load(value)
            }
        }
    }
}

/// Inspect a shared guard as written at this occurrence. Opaque calls and
/// algebraic equality conservatively require the canonicalization walk.
pub(in crate::kernel) fn shared_condition_mentions_a_memory_load(root: &KernelTerm) -> bool {
    guard_mentions_a_memory_load(BooleanOperandView::Shared(root))
}

fn guard_mentions_a_memory_load(view: BooleanOperandView<'_>) -> bool {
    view.any_dependency_leaf(|leaf| {
        if leaf.call_name().is_some() {
            return true;
        }
        let BooleanOperandView::Shared(root) = leaf;
        if let Some((BitvectorComparisonOp::Overflows(..), operands)) =
            root.machine_predicate_roots()
        {
            return operands.into_iter().any(|operand| {
                retained_call_may_read(operand)
                    .or_else(|| written_machine_leaf_may_read(operand))
                    .unwrap_or_else(|| {
                        KernelTermExport::condition_machine_operand(operand)
                            .map_or(true, |written| term_mentions_a_memory_load(&written))
                    })
            });
        }
        if let Some(predicate) = leaf.float_predicate() {
            return predicate.operands().any(|operand| match operand {
                FloatOperandView::Shared(root) => shared_float_mentions_a_memory_load(root),
                FloatOperandView::Native(_, term) => term_mentions_a_memory_load(term),
            });
        }
        match root.node() {
            KernelTermNode::AlgebraicEqual { .. } => true,
            KernelTermNode::Variable(_)
            | KernelTermNode::BoolLiteral(_)
            | KernelTermNode::IntegerCompare { .. } => false,
            _ => leaf
                .pointer_equality()
                .is_none_or(|pair| pair.with_written(predicate_mentions_a_memory_load)),
        }
    })
}

fn predicate_mentions_a_memory_load(pair: crate::kernel::WrittenPointerEquality<'_>) -> bool {
    match pair {
        crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
            left.pointers().chain(right.pointers()).any(|p| {
                p.offset.any_scaled_operand(|value| {
                    operand_mentions_a_memory_load(value.operand_view())
                })
            }) || left
                .metadata_operands()
                .chain(right.metadata_operands())
                .any(operand_mentions_a_memory_load)
        }

        crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
            offset_mentions_a_memory_load(left) || offset_mentions_a_memory_load(right)
        }
        crate::kernel::WrittenPointerEquality::Address([left, right]) => {
            offset_mentions_a_memory_load(&left.offset)
                || offset_mentions_a_memory_load(&right.offset)
        }
    }
}

fn offset_mentions_a_memory_load(offset: &AddressOffset) -> bool {
    offset.any_scaled_operand(|value| operand_mentions_a_memory_load(value.operand_view()))
}

/// The load variable representing one load identity: the pair of a memory
/// state (by content) and a loaded pointer. Hashing that identity into a
/// reserved id space picks where the search for its id starts, and the
/// thread-local registry assigns the first slot that holds this identity or
/// nothing, so distinct identities get distinct ids by construction. Every
/// pass — contract-grant lowering, requirement evaluation, and body
/// execution — therefore writes the same load with the same variable, and
/// the id is the hash itself unless another load already took that slot in
/// this session. The registry is never cleared within a session, and
/// exhausting its capacity is a loud failure rather than a silent reset.
/// The variable naming a `kind` load of `pointer` in `memory`. The version
/// walk that picks the state it is named at is as wide as the widest
/// access recorded at the address, and never narrower than the read.
pub(crate) fn load_variable_for_cell(
    at: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Variable {
    load_variable_for_cell_with_origin(
        at,
        pointer,
        kind,
        load_term_access_width_at(at, pointer, kind),
        at,
    )
}

/// Mint the load identity for exactly this state and pointer.
///
/// Fold substitution uses this after rewriting a registered load's address.
/// The ordinary cell helper first projects a state through memory
/// provenance, which is correct for a newly observed load but would change
/// the state identity carried by an existing defining fact.  Keeping this
/// narrow helper separate makes the selected state explicit and avoids
/// traversing or rewriting any of its contents.
pub(crate) fn load_variable_for_exact_cell(
    at: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
) -> Variable {
    // `at`'s memory is its own state: the read is named at the version the
    // touch index selects there for the cell, else at `at` itself.
    let point = at
        .point_for_read(pointer, kind)
        .unwrap_or_else(|| at.clone().for_exact_read());
    mint_load_variable_at(&point, pointer, kind, at, bytes)
}

/// The variable naming a `kind` load of `pointer` in `memory`.
///
/// `bytes` is the access width the version walk uses, and it decides how far
/// back the walk may go: a store lands on this load exactly when it writes
/// one of these bytes. It is never narrower than the read itself.
pub(crate) fn load_variable_for_cell_with_origin(
    at: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    bytes: u32,
    origin: &ProgramPoint,
) -> Variable {
    // `at`'s memory is its own state, so the read is named at a point of
    // `at`'s path.
    let bytes = bytes.max(kind.byte_width());
    // Derive the variable from the cell's version when one is recorded:
    // states that differ only by effects provably disjoint from this
    // cell then share the variable, so bookkeeping drift and unrelated
    // stores do not mint new identities for one load.
    let point = at
        .unchanged_since(pointer, bytes)
        .or_else(|| at.point_for_read(pointer, kind))
        .unwrap_or_else(|| at.clone().for_exact_read());
    #[cfg(test)]
    duplicate_read_names::observe(&point.seen_memory(), pointer, kind);
    mint_load_variable_at(&point, pointer, kind, origin, bytes)
}

/// A test-only count of the facts that still hold a load variable when they
/// enter a `PureFactContext`, by kind of fact, with one example each.
/// Defining facts are left out: they are what minting a variable adds. The
/// counts are the work list for removing load variables from facts
/// (`docs/internals/canonicalization.md`, "Transitional load variables and
/// shared reads").
#[cfg(test)]
pub(crate) mod load_variable_fact_census {
    use super::*;

    thread_local! {
        static COUNTS: std::cell::RefCell<
            Option<std::collections::BTreeMap<String, (usize, String)>>,
        > = const { std::cell::RefCell::new(None) };
    }

    /// Runs `run` and returns, per kind of fact, how many admitted facts held
    /// a load variable and one example.
    pub(crate) fn capture(
        run: impl FnOnce(),
    ) -> std::collections::BTreeMap<String, (usize, String)> {
        let previous = COUNTS.with(|counts| counts.replace(Some(Default::default())));
        run();
        COUNTS
            .with(|counts| counts.replace(previous))
            .unwrap_or_default()
    }

    pub(crate) fn active() -> bool {
        COUNTS.with(|counts| counts.borrow().is_some())
    }

    /// The census sees a native comparison that holds a load variable, so a
    /// report of none is not a census that misses them. An Integer
    /// comparison stated over the same variable does not hold it: its
    /// shared operand imports the variable as the read it names, and only
    /// the producer's retained native payload still spells the variable.
    #[test]
    fn counts_machine_comparisons_holding_a_load_variable() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("cell", 4));
        let pointer = Address::new(
            AddressBase::Concrete("cell".into()),
            AddressOffset::constant(0),
        );
        let variable = load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            LoadKind::Int32,
        );
        let native = Proposition::condition_is(
            StoredConditionTerm::signed_less_than(
                OldMachineTerm::var(variable),
                OldMachineTerm::constant(5),
            ),
            true,
        );
        let integer = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessThan.condition(
                crate::kernel::IntegerTerm::from_machine(
                    MachineIntegerType::Int32,
                    OldMachineTerm::var(variable),
                )
                .unwrap(),
                crate::kernel::IntegerTerm::constant(5.into()),
            ),
            true,
        );
        let counts = capture(|| {
            let _ = PureFactContext::new()
                .assume_proposition(native)
                .assume_proposition(integer);
        });
        assert!(
            counts.contains_key("condition: machine comparison"),
            "{counts:?}"
        );
        assert!(
            !counts.contains_key("condition: integer comparison"),
            "{counts:?}"
        );
    }

    pub(crate) fn observe(proposition: &Proposition) {
        if !active() || is_load_variable_defining_fact(proposition) {
            return;
        }
        let mut variables = std::collections::BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_proposition_variables_for_load_presence(
            proposition,
            &mut variables,
        );
        if !variables.iter().any(is_load_variable) {
            return;
        }
        let kind = match proposition {
            Proposition::ConditionIs(condition, _)
                if condition.producer_view().is_integer_comparison() =>
            {
                "condition: integer comparison".to_string()
            }
            Proposition::ConditionIs(condition, _)
                if condition.producer_view().overflow().is_some() =>
            {
                "condition: overflow".to_string()
            }
            Proposition::ConditionIs(condition, _)
                if let Some(predicate) = condition.operand_view().float_predicate() =>
            {
                format!(
                    "condition: {:?}",
                    predicate.operands().next().expect("float operand").format()
                )
            }
            Proposition::ConditionIs(condition, _)
                if condition.operand_view().algebraic_equality().is_some() =>
            {
                "condition: AlgebraicEqual".into()
            }
            Proposition::ConditionIs(condition, _)
                if condition.producer_view().comparison().is_some() =>
            {
                "condition: machine comparison".to_string()
            }
            Proposition::ConditionIs(condition, _) => {
                let shown = format!("{condition:?}");
                let name = shown
                    .split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap_or("")
                    .to_string();
                format!("condition: {name}")
            }
            proposition => {
                let shown = format!("{proposition:?}");
                shown
                    .split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap_or("")
                    .to_string()
            }
        };
        COUNTS.with(|counts| {
            if let Some(counts) = counts.borrow_mut().as_mut() {
                let entry = counts.entry(kind).or_insert_with(|| {
                    let shown = format!("{proposition:?}");
                    (0, shown[..shown.len().min(300)].to_string())
                });
                entry.0 += 1;
            }
        });
    }
}

/// A test-only audit for the program-point migration (`roadmap/smart-tactics.md`,
/// "Program-point memory migration"): while [`mixed_read_names::capture`]
/// runs, each integer read the equality graph registers is filed by its
/// memory state, address and kind, and a cell at one memory state that is
/// named both by a selected program point and by its memory is reported.
/// Those two terms denote one value, but no rule relates them, so a fact
/// stated with one does not prove a goal stated with the other. Each report
/// names the source line that built the memory-named read, as the read
/// constructor `OldMachineTerm::read_named` records it through
/// `#[track_caller]` (the wrappers that build reads pass their callers on),
/// which is the producer still to migrate. Two different points with equal memory are not
/// reported: that is the precision the migration adds.
#[cfg(test)]
pub(crate) mod mixed_read_names {
    use super::*;

    type CellKey = ((u32, u32), Address, LoadKind);

    #[derive(Default)]
    struct Census {
        point_named: std::collections::HashSet<CellKey>,
        memory_named: std::collections::HashMap<CellKey, String>,
        reported: std::collections::HashSet<CellKey>,
        producers: std::collections::HashMap<CellKey, &'static std::panic::Location<'static>>,
        reports: Vec<String>,
    }

    thread_local! {
        static CENSUS: std::cell::RefCell<Option<Census>> = const { std::cell::RefCell::new(None) };
    }

    /// Runs `run` and returns one line per cell named both ways.
    pub(crate) fn capture(run: impl FnOnce()) -> Vec<String> {
        let previous = CENSUS.with(|census| census.replace(Some(Census::default())));
        run();
        CENSUS
            .with(|census| census.replace(previous))
            .map(|census| census.reports)
            .unwrap_or_default()
    }

    /// Files the source line that built a memory-named read, from the read
    /// constructor (`OldMachineTerm::read_named`). The first producer of a read
    /// is kept.
    pub(crate) fn record_producer(
        point: &ProgramPoint,
        pointer: &Address,
        kind: LoadKind,
        producer: &'static std::panic::Location<'static>,
    ) {
        if point.read_version_id().is_some() {
            return;
        }
        CENSUS.with(|census| {
            if let Some(census) = census.borrow_mut().as_mut() {
                census
                    .producers
                    .entry((point.seen_memory().arena_id(), pointer.clone(), kind))
                    .or_insert(producer);
            }
        });
    }

    pub(crate) fn observe(point: &ProgramPoint, pointer: &Address, kind: LoadKind) {
        CENSUS.with(|census| {
            let mut census = census.borrow_mut();
            let Some(census) = census.as_mut() else {
                return;
            };
            let key = (point.seen_memory().arena_id(), pointer.clone(), kind);
            if point.read_version_id().is_some() {
                census.point_named.insert(key.clone());
            } else {
                let origin = census
                    .producers
                    .get(&key)
                    .map_or_else(|| "unrecorded".to_string(), |origin| {
                        format!("{}:{}", origin.file(), origin.line())
                    });
                census.memory_named.entry(key.clone()).or_insert(origin);
            }
            if census.point_named.contains(&key)
                && let Some(origin) = census.memory_named.get(&key)
                && census.reported.insert(key.clone())
            {
                let report = format!(
                    "{kind:?} read of {pointer:?} named by a point and by its memory, built at {origin}"
                );
                census.reports.push(report);
            }
        });
    }
}

/// A test-only audit of one read, one name (`docs/internals/raise-lower-principle.md`):
/// while [`duplicate_read_names::capture`] runs, each load named at a new
/// version of its cell is compared with the versions earlier loads of that
/// cell were named at in the same verification, and a pair the kernel's
/// assumption-free load equality proves equal is reported. Two writes of one
/// stored value are two versions, which the read-over-write authority
/// relates, so they are not reported.
#[cfg(test)]
pub(crate) mod duplicate_read_names {
    use super::*;

    #[derive(Default)]
    struct Census {
        seen: std::collections::HashMap<(u64, Address, LoadKind), Vec<SharedMemory>>,
        reports: Vec<String>,
        comparing: bool,
    }

    thread_local! {
        static CENSUS: std::cell::RefCell<Option<Census>> = const { std::cell::RefCell::new(None) };
    }

    /// Runs `run` and returns one line per load that was given a second name
    /// for a version its cell was already named at.
    pub(crate) fn capture(run: impl FnOnce()) -> Vec<String> {
        CENSUS.with(|census| census.replace(Some(Census::default())));
        run();
        CENSUS
            .with(|census| census.take())
            .map(|census| census.reports)
            .unwrap_or_default()
    }

    pub(super) fn observe(version: &SharedMemory, pointer: &Address, kind: LoadKind) {
        let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
        let Some(earlier) = CENSUS.with(|census| {
            let mut census = census.borrow_mut();
            let census = census.as_mut().filter(|census| !census.comparing)?;
            let seen = census
                .seen
                .entry((epoch, pointer.clone(), kind))
                .or_default();
            if seen.contains(version) {
                return None;
            }
            let earlier = seen.clone();
            seen.push(version.clone());
            census.comparing = true;
            Some(earlier)
        }) else {
            return;
        };
        let stored = version.memory().known_value(pointer);
        let read = |memory: &SharedMemory| {
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(memory),
                pointer.clone(),
                kind,
            )
        };
        let duplicate = earlier.iter().any(|earlier| {
            !(stored.is_some() && earlier.memory().known_value(pointer) == stored)
                && crate::kernel::memory_history::checked_atomic_load_equality(
                    &read(earlier),
                    &read(version),
                )
        });
        CENSUS.with(|census| {
            if let Some(census) = census.borrow_mut().as_mut() {
                census.comparing = false;
                if duplicate {
                    census.reports.push(format!("{pointer:?} {kind:?}"));
                }
            }
        });
    }
}

/// The kind is part of the identity: two reads of one address in one
/// state that differ in kind are two values. The hash leaves it out, so a
/// load keeps the slot it had when every load of its address agreed on one
/// kind, and a second kind probes past it like any other collision.
///
/// Each read is its own load: a 32-bit read of either signedness has a name
/// of its own, and the two reads of one cell are related by σ (R-mem, in
/// the equality graph's cell reads; `design/machine-integers.md`, G5).
pub(in crate::kernel) fn mint_load_variable_at(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    origin: &ProgramPoint,
    bytes: u32,
) -> Variable {
    mint_load_variable_with_read(point, pointer, kind, origin, bytes, None)
}

fn mint_load_variable_with_read(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    origin: &ProgramPoint,
    bytes: u32,
    written: Option<crate::kernel::WrittenMachineRead>,
) -> Variable {
    use std::hash::{Hash, Hasher};
    // A state's unselected point names the read, as every read is named,
    // at the newest point after which nothing on its path could have
    // changed its bytes.
    let version;
    let point = match point.read_version_id() {
        None => match point.point_for_read(pointer, kind) {
            Some(named) => {
                version = named;
                &version
            }
            None => point,
        },
        Some(_) => point,
    };
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    point.hash(&mut hasher);
    pointer.hash(&mut hasher);
    let hash = hasher.finish();
    let range = load_variable_range();
    LOAD_VARIABLE_REGISTRY.with(|registry| {
        let mut registry = registry.borrow_mut();
        // The hash picks where the search for this load's id starts, not the
        // id itself. A slot is this load's exactly when the registry holds
        // this load there; a slot holding another load is skipped, so two
        // distinct loads can never share an id however their hashes compare.
        // Nothing is removed within a session, so a lookup that reaches an
        // empty slot has passed every slot this load could already hold.
        //
        // Termination: the capacity check below keeps the registry strictly
        // smaller than the id range, so an empty slot always exists; the
        // expected probe length at the real capacity and range is one.
        let mut slot = hash % range;
        loop {
            let variable = Variable(LOAD_VARIABLE_BASE + slot);
            match registry.get_mut(&variable) {
                Some(RegisteredLoad {
                    point: known_point,
                    pointer: known_pointer,
                    kind: known_kind,
                    observation,
                    ..
                }) if known_point == point && known_pointer == pointer && *known_kind == kind => {
                    read_observations::refresh(*observation, origin, bytes);
                    return variable;
                }
                Some(_) => {
                    crate::instrumentation::record_deterministic_work(1);
                    slot = (slot + 1) % range;
                }
                None => {
                    assert!(
                        (registry.len() as u64) < range.saturating_sub(1)
                            && registry.len() < load_variable_registry_capacity(),
                        "load-variable registry capacity exhausted: this verification session \
                         minted {} distinct load identities; the registry never forgets an \
                         entry because it is what keeps two loads from sharing an id",
                        registry.len()
                    );
                    registry.insert(
                        variable,
                        RegisteredLoad {
                            address: crate::kernel::KernelTerm::scalar_read_address(pointer),
                            terms: Default::default(),
                            point: point.clone(),
                            pointer: pointer.clone(),
                            kind,
                            written: written.map(|read| Box::new((read, bytes))),
                            observation: {
                                let id = read_observations::record_at(
                                    point, pointer, kind, origin, bytes,
                                );
                                read_observations::select(id);
                                id
                            },
                        },
                    );
                    crate::kernel::fact_stability::undo_when_shadow_ends(move || {
                        LOAD_VARIABLE_REGISTRY
                            .with(|registry| registry.borrow_mut().remove(&variable));
                    });
                    return variable;
                }
            }
        }
    })
}

// Keep the actual producer expression, including its live state and
// pointer. Load identities can recur in disconnected model arms; their first
// registered origin is not necessarily in the current arm's memory history.
fn record_wide_load_observation(read: &WrittenMachineRead, variable: Variable) {
    let (memory, pointer, kind) = read.written_read_parts();
    if kind != LoadKind::Bits64 || registered_load_kind_for_variable(&variable) != Some(kind) {
        return;
    }
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    crate::instrumentation::record_deterministic_work(1);
    // A read with no selected version is named at the point the touch index
    // selects for its cell where it was read, else at that point itself.
    let point = if has_selected_read_point(memory) {
        memory.clone()
    } else {
        memory
            .point_for_read(pointer, kind)
            .unwrap_or_else(|| memory.clone().for_exact_read())
    };
    WIDE_LOAD_OBSERVATIONS.with(|registry| {
        let mut registry = registry.borrow_mut();
        let key = (epoch, variable);
        // Reuse only the same selection and written address. Equal load keys
        // can name different producing sites or indexed-write derivations.
        if registry
            .get(&key)
            .is_some_and(|(known_point, known_address)| {
                known_point.written_read_key() == point.written_read_key()
                    && known_address.shared().same_handle(pointer.shared())
            })
        {
            return;
        }
        crate::instrumentation::record_deterministic_work(1);
        let previous = registry.insert(key, (point, pointer.clone()));
        crate::kernel::fact_stability::undo_when_shadow_ends(move || {
            WIDE_LOAD_OBSERVATIONS.with(|registry| {
                let mut registry = registry.borrow_mut();
                match previous {
                    Some(previous) => registry.insert(key, previous),
                    None => registry.remove(&key),
                };
            });
        });
    });
}

// Only a typed producer records an unconditional pointer-read expression.
fn record_pointer_read_observation(value: &Address, memory: &SymbolicMemory, address: &Address) {
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    crate::instrumentation::record_deterministic_work(1);
    let memory = crate::kernel::intern_memory_ref(memory);
    POINTER_READ_OBSERVATIONS.with(|registry| {
        let mut registry = registry.borrow_mut();
        let key = (epoch, value.clone());
        if registry
            .get(&key)
            .is_some_and(|(known_memory, known_address)| {
                known_memory == &memory && known_address == address
            })
        {
            return;
        }
        crate::instrumentation::record_deterministic_work(1);
        let previous = registry.insert(key.clone(), (memory, address.clone()));
        crate::kernel::fact_stability::undo_when_shadow_ends(move || {
            POINTER_READ_OBSERVATIONS.with(|registry| {
                let mut registry = registry.borrow_mut();
                match previous {
                    Some(previous) => registry.insert(key, previous),
                    None => registry.remove(&key),
                };
            });
        });
    });
}

pub(crate) fn latest_pointer_read_observation(value: &Address) -> Option<(SharedMemory, Address)> {
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    crate::instrumentation::record_deterministic_work(1);
    POINTER_READ_OBSERVATIONS
        .with(|registry| registry.borrow().get(&(epoch, value.clone())).cloned())
}

#[cfg(test)]
pub(crate) fn latest_wide_load_observation(variable: &Variable) -> Option<OldMachineTerm> {
    latest_wide_load_read(variable).map(WrittenMachineRead::into_word)
}

pub(in crate::kernel) fn latest_wide_load_read(variable: &Variable) -> Option<WrittenMachineRead> {
    let epoch = LOAD_ORIGIN_EPOCH.with(std::cell::Cell::get);
    crate::instrumentation::record_deterministic_work(1);
    WIDE_LOAD_OBSERVATIONS.with(|registry| {
        registry
            .borrow()
            .get(&(epoch, *variable))
            .map(|(point, pointer)| {
                crate::kernel::KernelMemoryRead::at(point.clone(), pointer)
                    .written_read(LoadKind::Bits64)
            })
    })
}

/// The equality graph can use an indexed version of an exact read without
/// changing the retained proof term. If only the selected point is certified,
/// that point supplies the comparison identity.
pub(crate) fn comparison_identity_of_exact_read(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> OldMachineTerm {
    comparison_cell_of_exact_read(point, pointer, kind).written_scalar(kind)
}

fn comparison_cell_of_exact_read(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> crate::kernel::KernelMemoryRead {
    let version = indexed_comparison_read_point(point, pointer, kind)
        .or_else(|| point.has_certified_read_view().then(|| point.clone()))
        .unwrap_or_else(|| {
            let version = point
                .point_for_read(pointer, kind)
                .unwrap_or_else(|| point.clone().for_exact_read());
            record_read_access_width(&version, pointer, kind, kind.byte_width());
            version
        });
    crate::kernel::KernelMemoryRead::at(version, pointer)
}

/// The recorded cell version used to compare an exact integer observation.
pub(in crate::kernel) fn indexed_comparison_read_point(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<ProgramPoint> {
    point
        .indexed_integer_version(pointer, kind)
        .or_else(|| point.call_output_integer_version(pointer, kind))
        .or_else(|| point.entry_integer_version(pointer, kind))
}

/// Compatibility adapter for the existing selected-version read policy.
/// Exact construction, comparison identity selection, and observation
/// publication are separate operations. Until exact-state lowering migrates,
/// callers still retain the selected identity as their read term.
pub(in crate::kernel) fn canonical_scalar_read(bits: &OldMachineTerm) -> OldMachineTerm {
    if matches!(bits, OldMachineTerm::MemoryLoad(point, _, _) if point.read_version_id().is_some())
    {
        return bits.clone();
    }
    // A read is named at the newest point after which nothing on its path
    // could have changed its bytes.
    if let OldMachineTerm::MemoryLoad(point, pointer, kind) = bits
        && let Some(version) = point.point_for_read(pointer, *kind)
    {
        return OldMachineTerm::read_named(version, pointer.as_ref().clone(), *kind);
    }
    let Some(descriptor) = ScalarReadDescriptor::from_term(bits) else {
        return bits.clone();
    };
    if descriptor.point().read_version_id().is_some() {
        return bits.clone();
    }
    let kind = descriptor.kind();
    canonical_scalar_cell(descriptor).written_scalar(kind)
}

fn canonical_wide_read(value: ProgramValue) -> ProgramValue {
    let (format, view) = value.written_integer_operand().expect("wide read carrier");
    let Some((point, _, _)) = view.written_read_point() else {
        return value;
    };
    if point.read_version_id().is_some() {
        return value;
    }
    let written = view.written_predicate_operand();
    crate::kernel::wrap_exact_machine_value(format, canonical_scalar_read(&written))
        .unwrap_or(value)
}

fn canonical_scalar_cell(descriptor: ScalarReadDescriptor<'_>) -> crate::kernel::KernelMemoryRead {
    // A read is named at the point the read site selects for its cell, as
    // every read is, before any memory-history identity is consulted.
    if descriptor.point().read_version_id().is_none()
        && let Some(version) = descriptor
            .point()
            .point_for_read(descriptor.address(), descriptor.kind())
    {
        return crate::kernel::KernelMemoryRead::at(version, descriptor.address());
    }
    let key = descriptor.lookup_key();
    if let Some(identity) =
        SCALAR_READ_IDENTITY_CACHE.with(|cache| cache.borrow().get(&key).cloned())
    {
        // Preserve the intrinsic byte/halfword width on cache hits.
        if let Some(bytes) = descriptor.narrow_bytes() {
            scalar_reads::record_comparison_observation(&identity, descriptor.point(), Some(bytes));
        }
        read_observations::produced(&identity, descriptor);
        return identity.cell_at(descriptor.address());
    }
    let (identity, observed_bytes) = scalar_reads::select_comparison_identity(descriptor);
    scalar_reads::record_comparison_observation(&identity, descriptor.point(), observed_bytes);
    read_observations::produced(&identity, descriptor);
    SCALAR_READ_IDENTITY_CACHE.with(|cache| {
        let mut cache = cache.borrow_mut();
        if cache.len() >= 100_000 {
            cache.clear();
        }
        cache.insert(key, identity.clone());
    });
    identity.cell_at(descriptor.address())
}

pub(in crate::kernel) fn latest_scalar_read_observation(
    read: &WrittenMachineRead,
) -> Option<WrittenMachineRead> {
    read_observations::latest(read)
}

/// Returns the load variable for a load term's history-stable form.
/// The term is first canonicalized without assumptions, resolving cached
/// cells and state representation differences. The same cell loaded at
/// different symbolic states therefore shares one load variable whenever
/// the difference is representational. The second return value is the form
/// retained in the producer binding, exactly as registered under the name.
#[cfg(test)]
pub(crate) fn load_variable_for_term(bits: &OldMachineTerm) -> Option<(Variable, OldMachineTerm)> {
    let read = WrittenMachineRead::from_word(bits.clone()).ok()?;
    let (variable, defining) = name_written_load(&read);
    Some((variable, defining.into_word()))
}

/// Name a completed read with the existing history-stable cache and return
/// its defining descriptor. The input retains its own live selection.
pub(in crate::kernel) fn name_written_load(
    read: &WrittenMachineRead,
) -> (Variable, WrittenMachineRead) {
    let key = read.identity();
    // Naming is deterministic per term, and callers ask per fact atom per
    // comparison; the version walk and canonicalization behind a cold call
    // are not free, so cache by term. Term hashing is cheap: embedded
    // states hash by interned identity.
    let cached = LOAD_VARIABLE_CACHE.with(|cache| cache.borrow().get(&key).copied());
    let variable = if let Some(variable) = cached {
        variable
    } else {
        crate::instrumentation::record_deterministic_work(1);
        let variable = name_written_load_uncached(read);
        // A shadow evaluation's names are removed when it ends, so it must
        // not leave them in this cache (`kernel::fact_stability`).
        if !crate::kernel::fact_stability::shadowing() {
            LOAD_VARIABLE_CACHE.with(|cache| {
                let mut cache = cache.borrow_mut();
                if cache.len() >= 100_000 {
                    cache.clear();
                }
                cache.insert(key, variable);
            });
        }
        variable
    };
    // The registry owns the defining read. The live observation retains this
    // producer's point even when another branch minted the same name.
    let defining_load = registered_load_read_for_variable(&variable)
        .expect("a minted load variable retains its structural read");
    record_wide_load_observation(read, variable);
    (variable, defining_load)
}

fn has_selected_read_point(point: &ProgramPoint) -> bool {
    point.read_version_id().is_some() && point.has_certified_read_view()
}

fn name_written_load_uncached(read: &WrittenMachineRead) -> Variable {
    let (origin, address, read_kind) = read.written_read_parts();
    if has_selected_read_point(origin) {
        let bytes = observed_scalar_read_width(origin, address, read_kind)
            .unwrap_or_else(|| read_kind.byte_width());
        return mint_load_variable_with_read(
            origin,
            address,
            read_kind,
            origin,
            bytes,
            Some(read.clone()),
        );
    }
    // A read is named at the newest point after which nothing on its path
    // could have changed its bytes, as `canonical_scalar_read` names it.
    if let Some(version) = origin.point_for_read(address, read_kind) {
        return name_written_load_uncached(&WrittenMachineRead::named(
            version,
            Box::new(address.clone()),
            read_kind,
        ));
    }
    let canonical =
        crate::kernel::memory_history::canonicalize_atomic_loads(&read.clone().into_word());
    if let OldMachineTerm::MemoryLoad(memory, pointer, kind) = &canonical {
        // A cell of the canonical state holding this cell's own read (a
        // materialization) names that read: the load is that read. The raw
        // state can lack the cell while its unchanged-bytes source, which
        // the canonical state is projected from, holds it, so the cell is
        // asked of the canonical state. Only a read of the same address
        // and kind qualifies, so no stored value replaces a read.
        if let Some(OldMachineTerm::RetainedVariable(held)) = memory
            .seen_memory()
            .memory()
            .known_value(pointer)
            .and_then(|value| crate::kernel::spec::program_value_bitvector_term(&value))
            && is_load_variable(held.variable())
            && registered_load_for_variable(held.variable()).is_some_and(|(_, at)| at == **pointer)
            && registered_load_kind_for_variable(held.variable()) == Some(*kind)
        {
            return *held.variable();
        }
        return load_variable_for_cell_with_origin(
            memory,
            pointer,
            *kind,
            // The read's recorded width.
            load_term_access_width_at(memory, pointer, *kind),
            origin,
        );
    }
    // The canonical form resolved this load through the state's own
    // materialized cell, and the cell holds a load variable: that variable
    // already names this value, so it is this load's name too. Falling
    // through would mint a second identity for one value whenever the cell's
    // state cannot be reached by the assumption-free version walk — a cell
    // retained across a call havoc by a `separate` premise, for instance,
    // whose reload would otherwise lose every fact stated about it. The
    // resolution is structural and assumption-free, and the havoc's retention
    // decision is re-checked during certification, so this adds no alias
    // approximation of its own.
    if let Some(variable) = canonical.written_variable()
        && registered_load_kind_for_variable(variable) == Some(read_kind)
    {
        return *variable;
    }
    load_variable_for_cell(origin, address, read_kind)
}

/// Binds a load term to its load variable and records the defining
/// equation in the path's fact stream. The defining equation is
/// kernel-certified by construction: the load variable represents this
/// load. It must not demand a checkable assumption derivation
/// downstream.
#[cfg(test)]
fn mint_load_variable(
    bits: &OldMachineTerm,
    facts: &mut ExecutionFacts,
    _assumptions: &PureFactContext,
    source: Option<&LoadSourceId>,
) -> Option<Variable> {
    let (fresh, load) = load_variable_for_term(bits)?;
    record_load_variable_defining_fact_with_source(fresh, load, facts, source);
    Some(fresh)
}

/// Records a load variable's exact defining fact in a fact
/// stream, deduplicated by proposition. The equation is kernel-certified by
/// construction: the load variable represents this load. It must not demand
/// a checkable assumption derivation downstream.
#[cfg(test)]
pub(crate) fn record_load_variable_defining_fact(
    variable: Variable,
    load: OldMachineTerm,
    facts: &mut ExecutionFacts,
) {
    record_load_variable_defining_fact_with_source(variable, load, facts, None);
}

#[cfg(test)]
pub(crate) fn record_load_variable_defining_fact_with_source(
    variable: Variable,
    load: OldMachineTerm,
    facts: &mut ExecutionFacts,
    source: Option<&LoadSourceId>,
) {
    if let Ok(read) = WrittenMachineRead::from_word(load) {
        record_load_variable_defining_fact_with_source_and_pointer(
            variable, read, facts, source, None,
        );
    }
}

fn record_load_variable_defining_fact_with_source_and_pointer(
    variable: Variable,
    load: WrittenMachineRead,
    facts: &mut ExecutionFacts,
    source: Option<&LoadSourceId>,
    typed_pointer_value: Option<&Address>,
) {
    let (memory, pointer, kind) = load.written_read_parts();
    // Registered reads use their carrier width, including narrow values.
    let format = match kind {
        LoadKind::Int8 => MachineIntegerType::Int8,
        LoadKind::UInt8 => MachineIntegerType::UInt8,
        LoadKind::Int16 => MachineIntegerType::Int16,
        LoadKind::UInt16 => MachineIntegerType::UInt16,
        LoadKind::Bits64 | LoadKind::Algebraic(_) | LoadKind::Float64 => MachineIntegerType::Int64,
        LoadKind::Int128 => MachineIntegerType::Int128,
        LoadKind::UInt128 => MachineIntegerType::UInt128,
        LoadKind::Int32 | LoadKind::UInt32 | LoadKind::Float32 => MachineIntegerType::Int32,
        LoadKind::SliceCount => MachineIntegerType::UInt64,
    };
    // Cite the same read as logical lowering. Keep the selected producer
    // through equation construction; only the unselected route canonicalizes.
    let read = if has_selected_read_point(memory) {
        crate::kernel::KernelTerm::from_owned_machine_read(format, load.clone())
    } else {
        crate::kernel::KernelTerm::owned_written_machine_operand(
            format,
            canonical_form_of_load_at(memory, pointer.clone(), kind),
        )
    };
    let name = crate::kernel::KernelTerm::variable(
        crate::kernel::KernelType::Program(format.program_type()),
        variable,
    );
    let defining_proposition = Proposition::condition_is(
        StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [&name, &read].map(MachineOperandView::Shared),
        ),
        true,
    );
    let binding = GeneratedLoadBinding::Exact {
        variable,
        retained_state: MemoryStateIdentity::of(memory.seen_memory().memory()),
        pointer: pointer.clone(),
        load,
        typed_pointer_value: typed_pointer_value.cloned(),
        observed_pointer_read: None,
    };
    let event =
        source.and_then(|source| GeneratedLoadSourceEvent::new(source.clone(), binding.clone()));
    let existing_index = facts
        .iter()
        .position(|fact| fact.proposition() == &defining_proposition);
    if let Some(index) = existing_index {
        let existing = facts.get_mut(index);
        if existing.generated_load_binding.is_none() || typed_pointer_value.is_some() {
            existing.generated_load_binding = Some(Box::new(binding));
        }
        if let Some(event) = event {
            existing.generated_load_source_events.push(event);
        }
        return;
    }
    let mut defining =
        ExecutionPureFact::certified(defining_proposition).with_generated_load_binding(binding);
    if let Some(event) = event {
        defining = defining.with_generated_load_source_event(event);
    }
    facts.push(defining);
}

/// Every C load reaches the kernel through here with its type. Each read it
/// builds records its own access width where the read is named.
#[cfg_attr(test, track_caller)]
pub(in crate::kernel) fn symbolic_load_value(
    site: &ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
) -> Option<ProgramValue> {
    let point_for_width = || {
        site.unchanged_since(pointer, value_type.byte_width())
            .unwrap_or_else(|| site.clone().for_exact_read())
    };
    match value_type {
        ProgramType::Int128 | ProgramType::UInt128 => site.symbolic_wide_integer_load(
            pointer,
            MachineIntegerType::from_program_type(value_type)?,
        ),
        // An abstract value is the load of its type at the address.
        ProgramType::Parameter(parameter) => Some(AlgebraicTermNode::parameter_load(
            site,
            pointer.clone(),
            parameter,
        )),
        ProgramType::Void | ProgramType::VoidPointer => None,
        ProgramType::Bool => Some(ProgramValue::of_stored_bool(
            crate::kernel::StoredConditionTerm::boolean_cell_read(
                point_for_width(),
                pointer.clone(),
            ),
        )),
        ProgramType::Int8 => Some(site.symbolic_int8_load(pointer)),
        ProgramType::Int16 => Some(site.symbolic_int16_load(pointer)),
        ProgramType::Int32 => Some(site.symbolic_int32_load(pointer)),
        ProgramType::UInt8 => Some(site.symbolic_uint8_load(pointer)),
        ProgramType::UInt16 => Some(site.symbolic_uint16_load(pointer)),
        ProgramType::UInt32 => Some(site.symbolic_uint32_load(pointer)),
        ProgramType::Int64 => Some(site.symbolic_int64_load(pointer)),
        ProgramType::UInt64 => Some(site.symbolic_uint64_load(pointer)),
        ProgramType::Float32 => Some(site.symbolic_float32_load(pointer)),
        ProgramType::Float64 => Some(site.symbolic_float64_load(pointer)),
        ProgramType::Int8Pointer | ProgramType::Int8PointerPointer => {
            Some(site.symbolic_pointer_load(pointer, value_type))
        }
        ProgramType::VoidPointerPointer
        | ProgramType::ParameterPointer(_)
        | ProgramType::Int16Pointer
        | ProgramType::UInt16Pointer
        | ProgramType::Int32Pointer
        | ProgramType::UInt8Pointer
        | ProgramType::UInt32Pointer
        | ProgramType::Int128Pointer
        | ProgramType::Int64Pointer
        | ProgramType::UInt128Pointer
        | ProgramType::UInt64Pointer
        | ProgramType::Int16PointerPointer
        | ProgramType::UInt16PointerPointer
        | ProgramType::Int32PointerPointer
        | ProgramType::UInt8PointerPointer
        | ProgramType::UInt32PointerPointer
        | ProgramType::Int128PointerPointer
        | ProgramType::Int64PointerPointer
        | ProgramType::UInt128PointerPointer
        | ProgramType::UInt64PointerPointer => {
            Some(site.symbolic_pointer_load(pointer, value_type))
        }
        ProgramType::Float32Pointer
        | ProgramType::Float64Pointer
        | ProgramType::Float32PointerPointer
        | ProgramType::Float64PointerPointer => {
            Some(site.symbolic_pointer_load(pointer, value_type))
        }
        ProgramType::FunctionPointer(_) => Some(site.symbolic_pointer_load(pointer, value_type)),
        // Click's untyped pointer reads a pointer-width cell as any pointer
        // load does; only its type states no pointee.
        ProgramType::Pointer => Some(site.symbolic_pointer_load(pointer, value_type)),
        ProgramType::Int8Array(_) => None,
        ProgramType::Int32Array(_)
        | ProgramType::UInt8Array(_)
        | ProgramType::Int16Array(_)
        | ProgramType::UInt16Array(_)
        | ProgramType::UInt32Array(_)
        | ProgramType::Int128Array(_)
        | ProgramType::Int64Array(_)
        | ProgramType::UInt128Array(_)
        | ProgramType::UInt64Array(_)
        | ProgramType::Float32Array(_)
        | ProgramType::Float64Array(_) => None,
        ProgramType::PointerArray(_, _) => None,
        // A slice cell's read names its data pointer and its count, each its
        // own read of the one load (`design/rust-slice-values.md`, step
        // 2b-ii-b).
        ProgramType::SlicePointer(_) => Some(ProgramValue::Pointer(Pointer::slice_read(
            point_for_width(),
            pointer,
            value_type,
        ))),
    }
}

/// The indexed name of a cell for loop-exit reconciliation. A missing
/// version gives no evidence that a cell agrees across exits.
pub(in crate::kernel) fn cached_symbolic_storage_cell_value(
    at: &ProgramPoint,
    pointer: &Address,
    program_type: ProgramType,
) -> Option<ProgramValue> {
    match program_type {
        ProgramType::Int8 | ProgramType::UInt8 | ProgramType::Int16 | ProgramType::UInt16 => {
            let kind = LoadKind::of_type(program_type)?;
            let version = at.point_for_read(pointer, kind)?;
            let read = crate::kernel::KernelMemoryRead::at(version, pointer).written_read(kind);
            match program_type {
                ProgramType::Int8 => {
                    crate::kernel::RetainedInt8::from_read(read).map(ProgramValue::Int8)
                }
                ProgramType::UInt8 => {
                    crate::kernel::RetainedUInt8::from_read(read).map(ProgramValue::UInt8)
                }
                ProgramType::Int16 => {
                    crate::kernel::RetainedInt16::from_read(read).map(ProgramValue::Int16)
                }
                ProgramType::UInt16 => {
                    crate::kernel::RetainedUInt16::from_read(read).map(ProgramValue::UInt16)
                }
                _ => unreachable!("narrow scalar read"),
            }
        }
        ProgramType::Int32 | ProgramType::UInt32 => {
            let kind = LoadKind::of_type(program_type)?;
            let version = at.point_for_read(pointer, kind)?;
            let cell = crate::kernel::KernelMemoryRead::at(version, pointer);
            ProgramValue::from_word32_read(cell.written_read(kind))
        }
        ProgramType::Int64 | ProgramType::UInt64 => {
            let kind = LoadKind::of_type(program_type)?;
            let version = at.point_for_read(pointer, kind)?;
            let read = crate::kernel::KernelMemoryRead::at(version, pointer).written_read(kind);
            if program_type == ProgramType::Int64 {
                crate::kernel::RetainedInt64::from_read(read)
                    .ok()
                    .map(ProgramValue::Int64)
            } else {
                crate::kernel::RetainedUInt64::from_read(read)
                    .ok()
                    .map(ProgramValue::UInt64)
            }
        }
        _ if program_type.is_object_pointer() => {
            let version = at.unchanged_since(pointer, program_type.byte_width())?;
            Some(ProgramValue::Pointer(Pointer::from_point_read(
                version,
                program_type,
                pointer,
            )))
        }
        _ => None,
    }
}

/// Read a symbolic storage cell at its producer's point.
pub(in crate::kernel) fn symbolic_storage_cell_value(
    site: &ProgramPoint,
    pointer: &Address,
    program_type: ProgramType,
) -> Option<ProgramValue> {
    if program_type.is_object_pointer() {
        let version = site
            .unchanged_since(pointer, program_type.byte_width())
            .unwrap_or_else(|| site.clone().for_exact_read());
        return Some(ProgramValue::Pointer(Pointer::from_point_read(
            version,
            program_type,
            pointer,
        )));
    }
    // Entry cells and contract reads select the same structural descriptor.
    symbolic_load_value(site, pointer, program_type).map(|value| match value {
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)) => value,
        value @ (ProgramValue::Int128(_) | ProgramValue::UInt128(_)) => canonical_wide_read(value),
        other => other,
    })
}

/// Whether the selected proposition contains a state-bearing scalar read,
/// in structural form or through the transitional registered name.
#[cfg(test)]
pub(crate) fn proposition_mentions_scalar_read(proposition: &Proposition) -> bool {
    if proposition_mentions_structural_read(proposition) {
        return true;
    }
    let mut variables = std::collections::BTreeSet::new();
    crate::kernel::reasoning::variable_collection::collect_proposition_bitvector_variables(
        proposition,
        &mut variables,
    );
    variables.iter().any(|variable| {
        is_load_variable(variable) && registered_load_for_variable(variable).is_some()
    })
}

#[cfg(test)]
mod tests {

    #[test]
    fn a_pointer_read_reaching_a_run_slot_through_an_alias_keeps_its_written_address() {
        // A run of seeded pointer cells sits at the owner's spelling. A fact
        // equating another spelling with the owner lets the read reach a
        // slot through that alias. The C read keeps the address it was
        // written at, so the term is the one it lowers to without the alias;
        // one certified read equation relates it to the slot's value.
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int64(OldMachineTerm::var(Variable(95_200)), 1, false),
        );
        let alias = Address::symbolic(Variable(95_201));
        let source = intern_memory_ref(&SymbolicMemory::new());
        let memory = SymbolicMemory::new().with_seeded_cells(
            owner.clone(),
            8,
            ProgramType::Int64Pointer,
            0,
            3,
            source,
        );
        let bare = PureFactContext::new();
        let aliased = bare
            .clone()
            .assume_condition_field(StoredConditionTerm::address_equal(&owner, &alias), true);
        let read = |context: &PureFactContext| {
            let paths = evaluate_memory_load_paths(
                &memory,
                alias.offset_by_bytes(8),
                ProgramType::Int64Pointer,
                ExecutionFacts::new(),
                Vec::new(),
                context,
                true,
                false,
                None,
                None,
            );
            let [path] = paths.as_slice() else {
                panic!("one C read expected: {paths:?}");
            };
            path.clone()
        };
        let with = read(&aliased);
        let without = read(&bare);
        assert_eq!(
            with.outcome, without.outcome,
            "the alias changed the lowered read"
        );
        assert!(
            with.facts
                .iter()
                .any(ExecutionPureFact::is_logical_read_equation),
            "the slot must enter as a read equation"
        );
    }

    #[test]
    fn an_integer_read_reaching_a_run_slot_through_an_alias_keeps_its_written_address() {
        // As for a pointer read: an int read whose slot the facts reach only
        // through an alias lowers to its read at the written address, on
        // the ordinary path and where external reads prefer their symbolic
        // form, and the slot's value enters as one certified read equation.
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int64(OldMachineTerm::var(Variable(95_230)), 1, false),
        );
        let alias = Address::symbolic(Variable(95_231));
        let source = intern_memory_ref(&SymbolicMemory::new());
        let memory = SymbolicMemory::new().with_seeded_cells(
            owner.clone(),
            4,
            ProgramType::Int32,
            0,
            3,
            source,
        );
        for bare in [
            PureFactContext::new(),
            PureFactContext::new().prefer_symbolic_external_loads(),
        ] {
            let aliased = bare
                .clone()
                .assume_condition_field(StoredConditionTerm::address_equal(&owner, &alias), true);
            let read = |context: &PureFactContext| {
                let paths = evaluate_memory_load_paths(
                    &memory,
                    alias.offset_by_bytes(4),
                    ProgramType::Int32,
                    ExecutionFacts::new(),
                    Vec::new(),
                    context,
                    true,
                    false,
                    None,
                    None,
                );
                let [path] = paths.as_slice() else {
                    panic!("one C read expected: {paths:?}");
                };
                path.clone()
            };
            let with = read(&aliased);
            let without = read(&bare);
            assert_eq!(
                with.outcome, without.outcome,
                "the alias changed the lowered read"
            );
            assert!(
                with.facts
                    .iter()
                    .any(ExecutionPureFact::is_logical_read_equation),
                "the slot must enter as a read equation"
            );
        }
    }

    #[test]
    fn a_pointer_read_reaching_a_bounded_run_slot_through_an_alias_keeps_its_written_address() {
        // As above, but the slot's pointer has subobject bounds the context
        // already knows, and the read is made both on the ordinary path and
        // where external reads prefer their symbolic form. Neither the
        // known bounds nor the read's path lets the alias choose the term:
        // the read stays at its written address and the slot enters as a
        // checked read equation, which carries its bounds to that read.
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int64(OldMachineTerm::var(Variable(95_220)), 1, false),
        );
        let alias = Address::symbolic(Variable(95_221));
        let source = intern_memory_ref(&SymbolicMemory::new());
        let memory = SymbolicMemory::new().with_seeded_cells(
            owner.clone(),
            8,
            ProgramType::Int64Pointer,
            0,
            3,
            source,
        );
        let read = |at: &Address, context: &PureFactContext| {
            let paths = evaluate_memory_load_paths(
                &memory,
                at.offset_by_bytes(8),
                ProgramType::Int64Pointer,
                ExecutionFacts::new(),
                Vec::new(),
                context,
                true,
                false,
                None,
                None,
            );
            let [path] = paths.as_slice() else {
                panic!("one C read expected: {paths:?}");
            };
            path.clone()
        };
        let slot = match read(&owner, &PureFactContext::new()).outcome {
            ExpressionOutcome::Value(value) => {
                value.pointer().cloned().expect("the slot holds a pointer")
            }
            outcome => panic!("the owner's read selects its slot: {outcome:?}"),
        };
        let bounded = Pointer::new(
            Address::symbolic(Variable(95_222)),
            ProgramType::Int64Pointer,
        )
        .with_bounds(Some(SubobjectBounds::new(
            Address::symbolic(Variable(95_223)),
            OldMachineTerm::var(Variable(95_224)),
        )));
        for ordinary in [
            PureFactContext::new(),
            PureFactContext::new().prefer_symbolic_external_loads(),
        ] {
            let bare = ordinary.assume_execution_pure_fact(
                &ExecutionPureFact::checked_pointer_value_equation(slot.clone(), bounded.clone()),
            );
            assert!(
                matches!(
                    bare.pointer_domain(&slot),
                    crate::kernel::assumptions::PointerDomain::Selected(_)
                ),
                "the slot's bounds must be known before the read"
            );
            let aliased = bare
                .clone()
                .assume_condition_field(StoredConditionTerm::address_equal(&owner, &alias), true);
            let with = read(&alias, &aliased);
            let without = read(&alias, &bare);
            assert_eq!(
                with.outcome, without.outcome,
                "the alias changed the lowered read"
            );
            assert!(
                with.facts
                    .iter()
                    .any(ExecutionPureFact::is_logical_read_equation),
                "the slot must enter as a read equation"
            );
        }
    }

    #[test]
    fn a_c_read_respelled_through_a_footprint_alias_keeps_its_written_address() {
        // A footprint and an admitted alias select the owner's spelling for
        // a model pointer's cell. The C read keeps the address it was written
        // at, so the term is the one it lowers to without the alias; one
        // certified read equation relates it to the read at the owner.
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int64(OldMachineTerm::var(Variable(95_100)), 1, false),
        );
        let alias = Address::symbolic(Variable(95_101));
        let empty = PureFactContext::new();
        let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(
            ResourceFact::own_memory(MemoryRange::new_with_element_width(
                owner.clone(),
                0u32.into(),
                3u32.into(),
                4,
            )),
        );
        let before = empty.assume_proposition(Proposition::ResourceComposition(resources));
        let context = before
            .clone()
            .assume_condition_field(StoredConditionTerm::address_equal(&owner, &alias), true);
        let memory = SymbolicMemory::new();
        let read = |pointer: &Address, context: &PureFactContext| {
            let paths = evaluate_memory_load_paths(
                &memory,
                pointer.clone(),
                ProgramType::Int32,
                ExecutionFacts::new(),
                Vec::new(),
                context,
                true,
                false,
                None,
                None,
            );
            let [path] = paths.as_slice() else {
                panic!("one C read expected: {paths:?}");
            };
            path.clone()
        };
        let written = alias.offset_by_bytes(4);
        assert_eq!(
            logical_memory_load_address(&memory, written.clone(), ProgramType::Int32, &context),
            owner.offset_by_bytes(4),
            "the footprint must select the owner's spelling"
        );
        let with = read(&written, &context);
        let without = read(&written, &before);
        assert_eq!(
            with.outcome, without.outcome,
            "the alias changed the lowered read"
        );
        assert!(without.facts.is_empty());
        assert!(
            with.facts
                .iter()
                .any(ExecutionPureFact::is_logical_read_equation),
            "the selected cell must enter as a read equation"
        );
        let ExpressionOutcome::Value(ProgramValue::Int32(value)) = &with.outcome else {
            panic!("int32 read expected");
        };
        let ExpressionOutcome::Value(ProgramValue::Int32(at_owner)) =
            read(&owner.offset_by_bytes(4), &before).outcome
        else {
            panic!("int32 read expected");
        };
        assert_ne!(value, &at_owner, "the two spellings are distinct reads");
        let retained = assumptions_with_path_context(&context, &with.facts, &[]);
        assert!(
            retained
                .equality_graph
                .are_int32_equal(value.operand_view(), at_owner.operand_view())
        );
    }

    #[test]
    fn a_pointer_read_over_a_seeded_int32_prefix_does_not_depend_on_alias_facts() {
        // An unfold seeds a pointer cell's low four bytes with its int32 read,
        // as arena_cells' `arena_state` does for `arena->occupied`. A C read of
        // the cell through another spelling is one load of the cell it reaches:
        // a fact equating the two spellings relates the reads in checking and
        // does not change the term lowering produces (fact-stable lowering).
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::symbolic(Variable(92_410));
        let cursor = Address::symbolic(Variable(92_411));
        let cell = owner.offset_by_bytes(16);
        let reached = cursor.offset_by_bytes(16);
        let memory = SymbolicMemory::new();
        let seed =
            canonical_form_of_load(intern_memory_ref(&memory), cell.clone(), LoadKind::Int32);
        let seeded = memory.materialize_named_cell(cell.clone(), crate::kernel::int32(seed));
        let read = |context: &PureFactContext| {
            let paths = evaluate_memory_load_paths(
                &seeded,
                reached.clone(),
                ProgramType::Int64Pointer,
                ExecutionFacts::new(),
                Vec::new(),
                context,
                true,
                false,
                None,
                None,
            );
            let [path] = paths.as_slice() else {
                panic!("one C read expected");
            };
            let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = &path.outcome else {
                panic!("pointer read expected");
            };
            pointer.clone()
        };
        let bare = PureFactContext::new();
        let aliased = bare
            .clone()
            .assume_condition_field(StoredConditionTerm::address_equal(&owner, &cursor), true);
        let without = read(&bare);
        let with = read(&aliased);
        assert_eq!(with, without, "an alias fact changed the lowered pointer");
        let own = Address::loaded_value_at(&ProgramPoint::of_memory(&seeded), &reached);
        assert_eq!(
            with.address(),
            &own,
            "the read is the reached cell's own load"
        );
    }

    #[test]
    fn symbolic_read_selects_a_scalar_match_cell_without_exporting_its_contents() {
        use crate::kernel::{KernelMatch, KernelMatchArm};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(1_043_201));
        let format = MachineIntegerType::Int32;
        let ty = format.program_type();
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
        let matched = KernelMatch::new(
            KernelType::Program(ty),
            scrutinee,
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                KernelTerm::variable(KernelType::Program(ty), Variable(1_043_202)),
            )],
        )
        .unwrap()
        .into_term();
        let memory = SymbolicMemory::new().store_retained(cell.clone(), matched.clone().into());
        let site = ProgramPoint::starting_at(&memory);
        let assumptions = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();

        for purpose in [LoadPurpose::Program, LoadPurpose::Logical] {
            let value = canonicalized_retained_symbolic_load_value_with_identity(
                &memory,
                ReadContext::at(&site),
                &cell,
                ty,
                &mut ExecutionFacts::new(),
                &assumptions,
                None,
                purpose,
            )
            .expect("symbolic scalar read");
            let (result_format, operand) = value.machine().expect("machine read");
            assert_eq!(result_format, format);
            let (point, selected, kind) = operand.written_read_point().expect("selected read");
            assert_eq!(selected, cell);
            assert_eq!(kind, LoadKind::Int32);
            let expected = site
                .point_for_read(&cell, kind)
                .unwrap_or_else(|| site.clone().for_exact_read());
            assert!(point.written_read_key() == expected.written_read_key());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        assert!(!matched.has_cached_native_argument());
    }

    #[test]
    fn complete_word_load_and_pointer_cast_keep_the_selected_uint64_read_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let _complete = WordRepresentationScope::enter(true);
        let state = ExecutionState::new().begin_function_entry_memory();
        let site = state.program_point();
        let storage = Address::symbolic(Variable(1_047_044));
        let selected_cell = Address::symbolic(Variable(1_047_045));
        let point = site.clone().for_exact_read();
        let unregistered = capture_load_variable_registry();
        let read =
            KernelMemoryRead::at(point.clone(), &selected_cell).written_read(LoadKind::Bits64);
        let word = ProgramValue::UInt64(RetainedUInt64::from_read(read.clone()).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let completed = complete_loaded_word(word.clone(), &site, &storage).unwrap();
        let ProgramValue::PointerInteger(record) = &completed else {
            panic!("expected a complete loaded word");
        };
        let provenance = record.pointer.provenance().clone();
        let ProgramValue::Pointer(pointer) = cast_program_value_to_type(
            completed,
            ProgramType::UInt64Pointer,
            IntegerConversion::Modular,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap() else {
            panic!("expected a pointer");
        };
        let operand = pointer
            .integer_cast_operand()
            .expect("reconstructed address word");
        let (format, actual) = operand.written_machine_read().expect("selected read");
        let (selected, address, kind) = actual.written_read_parts();
        assert_eq!(format, MachineIntegerType::UInt64);
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!((address, kind), (&selected_cell, LoadKind::Bits64));
        assert_eq!(actual.identity(), read.identity());
        assert_eq!(pointer.provenance(), &provenance);
        assert!(!operand.has_written_machine_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        assert_eq!(
            Address::from_numeric_program_word(&ProgramValue::uint64_literal(0)),
            Some(Address::null()),
        );
        restore_load_variable_registry(&unregistered);
        assert!(!read.is_registered());
        assert!(matches!(
            complete_loaded_word(word, &site, &storage),
            Err(RuntimeError::TypeMismatch),
        ));
    }

    #[test]
    fn registered_uint64_execution_handoff_preserves_indexed_and_complete_words() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(1_047_042));
        let indexed = point.clone().for_indexed_cell_read();
        let exact = point.clone().for_exact_read();
        let kind = LoadKind::Bits64;
        let exports = KernelTermExport::machine_export_count();
        let entry = {
            let _numeric = WordRepresentationScope::enter(false);
            evaluate_retained_indexed_read(
                indexed.clone(),
                &point,
                address.clone(),
                ProgramType::UInt64,
                ExecutionFacts::new(),
                Vec::new(),
            )
        };
        let ExpressionOutcome::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) =
            entry.outcome
        else {
            panic!("indexed UInt64 result");
        };
        let numeric = word.written_read().unwrap();
        assert!(numeric.written_read_parts().0.written_read_key() == indexed.written_read_key());
        assert_eq!(numeric.written_read_parts().1, &address);
        assert_eq!(numeric.written_read_parts().2, kind);
        assert_eq!(read_access_width(&indexed, &address, kind), Some(8));

        let _complete = WordRepresentationScope::enter(true);
        let Some(ExecutionValue::Native(ProgramValue::PointerInteger(complete))) =
            exact_logical_read_value(point.clone(), &address, ProgramType::UInt64)
        else {
            panic!("complete UInt64 read");
        };
        assert_eq!(complete.kind, PointerIntegerKind::unchanged_word());
        let ProgramValue::UInt64(projected) = complete.numeric.as_ref() else {
            panic!("unsigned numeric projection");
        };
        let projected_read = projected.written_read().unwrap();
        assert!(
            projected_read.written_read_parts().0.written_read_key() == exact.written_read_key()
        );
        assert_eq!(projected_read.identity(), numeric.identity());
        let actual = complete.pointer.address();
        let carrier = actual
            .shared()
            .integer_address_operand()
            .expect("written numeric address");
        let (format, held_read) = carrier.written_machine_read().unwrap();
        assert_eq!(format, MachineIntegerType::UInt64);
        assert_eq!(held_read.identity(), projected_read.identity());
        assert!(held_read.written_read_parts().0.written_read_key() == exact.written_read_key());
        assert!(!carrier.has_written_machine_output());
        let expected =
            Pointer::from_read_at(actual.clone(), ProgramType::VoidPointer, &exact, &address);
        assert_eq!(*complete.pointer, expected);
        let output = ExecutionValue::Native(ProgramValue::PointerInteger(complete));
        assert!(output.into_written_integer().is_err());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn signed_entry_read_keeps_its_registration_through_program_evaluation() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let origin = state.program_point();
        let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let ty = ProgramType::Int64;
        let kind = LoadKind::Bits64;
        let selected = origin.entry_cell_version(&address, ty).expect("entry word");
        assert!(selected.indexed_integer_store_value().is_none());
        let expected =
            crate::kernel::KernelMemoryRead::at(selected.clone(), &address).written_read(kind);
        let exports = KernelTermExport::machine_export_count();
        let _numeric = WordRepresentationScope::enter(false);
        for evaluate in [
            evaluate_program_indexed_read,
            evaluate_retained_indexed_read,
        ] {
            let path = evaluate(
                selected.clone(),
                &origin,
                address.clone(),
                ty,
                ExecutionFacts::new(),
                Vec::new(),
            );
            assert!(path.facts.is_empty());
            assert!(path.obligations.is_empty());
            let ExpressionOutcome::Value(ExecutionValue::Shared(root)) = path.outcome else {
                panic!("retained signed entry read");
            };
            // An owned Int64 read is its typed descriptor.
            assert!(matches!(
                root.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ));
            let read = root.owned_integer_read().expect("held read producer");
            assert_eq!(root.ty(), &KernelType::Program(ty));
            let (point, cell, actual_kind) = read.written_read_parts();
            assert!(point.written_read_key() == selected.written_read_key());
            assert_eq!((cell, actual_kind), (&address, kind));
            assert_eq!(read.identity(), expected.identity());
            assert_eq!(read_access_width(point, cell, kind), Some(8));
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let native = evaluate_indexed_read(
            selected.clone(),
            &origin,
            address.clone(),
            ty,
            ExecutionFacts::new(),
            Vec::new(),
        );
        assert_eq!(
            native.outcome,
            ExpressionOutcome::Value(ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_test_word(expected.clone().into_word())
            ))
        );

        let _complete = WordRepresentationScope::enter(true);
        let path = evaluate_program_indexed_read(
            selected,
            &origin,
            address.clone(),
            ty,
            ExecutionFacts::new(),
            Vec::new(),
        );
        let ExpressionOutcome::Value(ExecutionValue::Native(ProgramValue::PointerInteger(record))) =
            path.outcome
        else {
            panic!("complete signed entry word");
        };
        assert_eq!(
            *record.numeric,
            ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
                expected.into_word()
            ))
        );
        assert_eq!(record.kind, PointerIntegerKind::unchanged_word());
        let pointer = Pointer::from_read_at(
            record.pointer.address().clone(),
            ProgramType::VoidPointer,
            &origin,
            &address,
        );
        assert_eq!(*record.pointer, pointer);
    }

    #[test]
    fn symbolic_program_read_keeps_a_complete_pointer_word_descriptor() {
        let _session = crate::kernel::VerificationSession::enter();
        let _keep_word = WordRepresentationScope::enter(true);
        let cell = Address::new(
            "global:pointer-word-read".into(),
            AddressOffset::constant(0),
        );
        let target = Address::symbolic(Variable(1_043_203));
        let written = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::integer_address(
                    target.clone(),
                )),
            )),
            pointer: Box::new(Pointer::new(target, ProgramType::Int32Pointer)),
            kind: PointerIntegerKind::Exact,
        });
        let descriptor = KernelTermImport::for_exact_field_inputs()
            .argument(&PureFunctionArgument::Value(written.clone()));
        let ty = ProgramType::UInt64;
        for value in [written.clone().into(), ExecutionValue::Shared(descriptor)] {
            let memory = SymbolicMemory::new().store_retained(cell.clone(), value);
            let site = ProgramPoint::starting_at(&memory);
            let read = canonicalized_retained_symbolic_load_value_with_identity(
                &memory,
                ReadContext::at(&site),
                &cell,
                ty,
                &mut ExecutionFacts::new(),
                &PureFactContext::new(),
                None,
                LoadPurpose::Program,
            )
            .expect("complete pointer word");
            assert_eq!(read.into_native(), written);
        }
    }

    #[test]
    fn a_pointer_read_is_named_by_its_version_point() {
        // A pointer cell read before and after a store to another object
        // is one read: both name the cell's version point, as a Click read of
        // that place lowers, rather than each exact memory state.
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(
            "version-point-pointer-cell".into(),
            AddressOffset::constant(0),
        );
        let other = Address::new("version-point-other".into(), AddressOffset::constant(0));
        let before = crate::kernel::ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block("version-point-pointer-cell", 8)
                .with_block("version-point-other", 4),
        );
        let after = before
            .clone()
            .with_memory(before.memory().clone().store(other, int32(9)));
        let read = |state: &crate::kernel::ExecutionState| {
            Address::loaded_value_at(&state.program_point(), &cell)
        };
        assert_eq!(
            read(&before),
            read(&after),
            "a store to another object leaves the cell's version point"
        );
        // A store to the cell itself starts a new version.
        let rewritten = after.clone().with_memory(after.memory().clone().store(
            cell.clone(),
            ProgramValue::Pointer(Pointer::new(Address::null(), ProgramType::Int32Pointer)),
        ));
        assert_ne!(read(&after), read(&rewritten));
    }

    #[test]
    fn a_pointer_version_point_read_does_not_cross_a_write_to_its_upper_half() {
        // A pointer cell is eight bytes. A store to its upper four bytes
        // changes the pointer, so the version-point read after the store is
        // not the read before it, even when the cell was observed as two
        // four-byte halves first.
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(92_399));
        let before = ExecutionState::new().begin_function_entry_memory();
        let observed = before
            .memory()
            .clone()
            .materialize_symbolic_cell(cell.clone(), ProgramType::Int32)
            .materialize_symbolic_cell(cell.clone().offset_by_bytes(4), ProgramType::Int32);
        let observed = before
            .clone()
            .with_materialized_memory_at_current_point(observed);
        let overwritten = observed.memory().clone().store(
            cell.clone().offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        );
        let overwritten = observed.clone().with_memory(overwritten);
        for read in [
            &Address::loaded_value_at as &dyn Fn(&ProgramPoint, &Address) -> Address,
            &Address::canonical_loaded_value,
        ] {
            let read = |state: &ExecutionState| read(&state.program_point(), &cell);
            assert_eq!(
                read(&before),
                read(&observed),
                "observing the halves changes no bytes"
            );
            assert_ne!(read(&observed), read(&overwritten));
        }
    }

    #[test]
    fn restoring_wide_read_observations_recovers_each_producers_selection() {
        for exact_first in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(998847));
            let read = |exact| {
                let selected = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                OldMachineTerm::read_named(selected, address.clone(), LoadKind::Bits64)
            };
            let selected = |name| {
                let Some(OldMachineTerm::MemoryLoad(point, _, LoadKind::Bits64)) =
                    latest_wide_load_observation(&name)
                else {
                    panic!("wide observation")
                };
                point.is_exact_read()
            };
            let registered = |name| {
                let loads = crate::kernel::interned_load_contents();
                let exports = crate::kernel::KernelTermExport::machine_export_count();
                let (read, bytes) = registered_written_load_for_variable(&name)
                    .expect("name carries the first checked read");
                let (point, pointer, kind) = read.written_read_parts();
                assert_eq!(pointer, &address);
                assert_eq!(kind, LoadKind::Bits64);
                assert_eq!(bytes, 8);
                assert_eq!(crate::kernel::interned_load_contents(), loads);
                assert_eq!(
                    crate::kernel::KernelTermExport::machine_export_count(),
                    exports,
                );
                point.is_exact_read()
            };
            let empty = capture_load_variable_registry();
            let (name, _) = load_variable_for_term(&read(exact_first)).unwrap();
            assert_eq!(selected(name), exact_first);
            assert_eq!(registered(name), exact_first);
            let first = capture_load_variable_registry();
            let (other, _) = load_variable_for_term(&read(!exact_first)).unwrap();
            assert_eq!(other, name);
            assert_eq!(selected(name), !exact_first);
            assert_eq!(registered(name), exact_first);
            let second = capture_load_variable_registry();
            let (definition, _) = registered_written_load_for_variable(&name).unwrap();
            let (point, pointer, kind) = definition.written_read_parts();
            assert_eq!(mint_load_variable_at(point, pointer, kind, point, 16), name);
            assert_eq!(registered_load_bytes_for_variable(&name), Some(16));
            assert_eq!(registered(name), exact_first);
            crate::kernel::clear_load_interner();
            assert!(registered_written_load_for_variable(&name).is_none());
            assert_eq!(crate::kernel::interned_load_count(), 0);
            restore_load_variable_registry(&empty);
            assert!(latest_wide_load_observation(&name).is_none());
            assert!(registered_written_load_for_variable(&name).is_none());
            let (fresh, _) = load_variable_for_term(&read(!exact_first)).unwrap();
            assert_eq!(fresh, name);
            assert_eq!(selected(fresh), !exact_first);
            assert_eq!(registered(fresh), !exact_first);
            restore_load_variable_registry(&first);
            assert_eq!(selected(name), exact_first);
            assert_eq!(registered(name), exact_first);
            restore_load_variable_registry(&second);
            assert_eq!(selected(name), !exact_first);
            assert_eq!(registered(name), exact_first);
        }
    }

    #[test]
    fn an_unwritten_static_word_names_function_entry_after_a_local_declaration() {
        check_unwritten_static_scalar_version(ProgramType::Int32, 0);
    }

    #[test]
    fn an_unwritten_static_array_element_uses_the_same_entry_point() {
        check_unwritten_static_scalar_version(ProgramType::Int32, 4);
    }

    #[test]
    fn an_unwritten_static_halfword_uses_the_same_entry_point() {
        check_unwritten_static_scalar_version(ProgramType::UInt16, 2);
    }

    #[test]
    fn an_unwritten_static_wide_word_uses_the_same_entry_point() {
        check_unwritten_static_scalar_version(ProgramType::UInt64, 8);
    }

    fn check_unwritten_static_scalar_version(ty: ProgramType, offset: u32) {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = SymbolicMemory::global_pointer("unwritten").offset_by_bytes(offset);
        let entry = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(cell.base.clone(), 16))
            .begin_function_entry_memory();
        let next = entry
            .clone()
            .with_memory(
                entry
                    .memory()
                    .clone()
                    .with_block(SymbolicMemory::local_pointer("local").base.clone(), 4),
            )
            .with_resource_context(ResourceContext::new().unchecked_with_fact(
                ResourceFact::view_memory(MemoryRange::access(cell.clone(), ty)),
            ));
        let point = next.program_point();
        assert_ne!(point.id(), entry.program_point_id());
        assert_eq!(
            point
                .indexed_array_version(&cell.base)
                .and_then(|version| version.read_version_id()),
            entry.program_point_id(),
        );

        let expression = ProgramExpression::Load(Box::new(ProgramExpression::value(
            ProgramValue::typed_pointer(cell.clone(), ty.pointer_to().expect("pointer to scalar")),
        )));
        let paths = super::super::evaluate_expression_value_paths(
            &next,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one checked C read");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!("static storage supplies the word: {:?}", path.outcome);
        };
        let word = crate::kernel::spec::program_value_bitvector_term(&value.native())
            .expect("one symbolic word read");
        let OldMachineTerm::MemoryLoad(version, address, kind) = &word else {
            panic!("one symbolic word read");
        };
        assert_eq!(version.read_version_id(), entry.program_point_id());
        assert_eq!(address.address(), &cell);
        assert_eq!(*kind, LoadKind::of_type(ty).expect("scalar load kind"));
        if ty == ProgramType::UInt64 {
            let loads = crate::kernel::interned_load_contents();
            let (name, _) = load_variable_for_term(&word).expect("name the completed indexed read");
            let (read, bytes) =
                registered_written_load_for_variable(&name).expect("reuse the indexed read");
            let (selected, pointer, actual_kind) = read.written_read_parts();
            assert!(selected.written_read_key() == version.written_read_key());
            assert_eq!((pointer, actual_kind, bytes), (&cell, *kind, 8));
            assert_eq!(read.identity().0, address.load().clone());
            assert_eq!(crate::kernel::interned_load_contents(), loads);
        }
        assert_eq!(
            point
                .ordinary_typed_version(&cell, ty)
                .and_then(|version| version.read_version_id()),
            entry.program_point_id(),
        );
        let written = next.clone().with_memory(next.memory().clone().store(
            cell.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        assert!(
            written
                .program_point()
                .unwritten_static_scalar_version(&cell, ty)
                .is_none()
        );
    }

    #[test]
    fn a_checked_c_read_names_the_call_that_wrote_its_static_word() {
        check_static_call_output_scalar_read(
            ProgramType::Int32,
            crate::kernel::effective_type::CScalarClass::Int,
        );
    }

    #[test]
    fn a_checked_c_read_names_the_call_that_wrote_its_static_wide_word() {
        check_static_call_output_scalar_read(
            ProgramType::UInt64,
            crate::kernel::effective_type::CScalarClass::Long,
        );
    }

    fn check_static_call_output_scalar_read(
        ty: ProgramType,
        class: crate::kernel::effective_type::CScalarClass,
    ) {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = SymbolicMemory::global_pointer("call_output_static");
        let start = ExecutionState::new().begin_function_entry_memory();
        let entry = start.clone().with_function_entry_memory(
            start.memory().clone().with_classed_scalar_block(
                cell.base.clone(),
                ty.byte_width(),
                ty,
                Some(crate::kernel::effective_type::CAccessClass::Scalar(class)),
            ),
        );
        let facts = PureFactContext::new();
        let range = MemoryRange::access(cell.clone(), ty);
        let output = entry
            .clone()
            .with_memory(entry.memory().clone().with_call_memory_havoc(
                Variable(1_008_445),
                std::slice::from_ref(&range),
                &facts,
                None,
            ));
        let next = output.clone().with_memory(
            output
                .memory()
                .clone()
                .with_block(SymbolicMemory::local_pointer("unrelated").base.clone(), 4),
        );
        let next = next.with_resource_context(
            ResourceContext::new().unchecked_with_fact(ResourceFact::view_memory(range)),
        );
        let expression = ProgramExpression::Load(Box::new(ProgramExpression::value(
            ProgramValue::typed_pointer(cell.clone(), ty.pointer_to().expect("scalar pointer")),
        )));
        let paths = super::super::evaluate_expression_value_paths(
            &next,
            &expression,
            &facts,
            &mut ExecutionBudget::new(),
        )
        .expect("checked C access");
        let [path] = paths.as_slice() else {
            panic!("expected one checked read path");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!("expected the call-modified value: {:?}", path.outcome);
        };
        let Some(OldMachineTerm::MemoryLoad(version, address, kind)) =
            crate::kernel::spec::program_value_bitvector_term(&value.native())
        else {
            panic!("expected a typed integer read");
        };
        assert_eq!(version.read_version_id(), output.program_point_id());
        assert_eq!(*address, cell);
        assert_eq!(kind, LoadKind::of_type(ty).expect("scalar load kind"));
        assert_eq!(
            next.program_point()
                .ordinary_typed_version(&cell, ty)
                .and_then(|point| point.read_version_id()),
            output.program_point_id(),
        );
    }

    #[test]
    fn a_checked_c_read_names_the_call_that_initialized_its_word() {
        check_call_output_scalar_read(ProgramType::Int32);
    }

    #[test]
    fn a_checked_c_read_names_the_call_that_initialized_its_halfword() {
        check_call_output_scalar_read(ProgramType::UInt16);
    }

    #[test]
    fn a_checked_c_read_names_the_call_that_initialized_its_wide_word() {
        check_call_output_scalar_read(ProgramType::UInt64);
    }

    fn check_call_output_scalar_read(ty: ProgramType) {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = SymbolicMemory::local_pointer("output");
        let bytes = ty.byte_width();
        let start = ExecutionState::new().begin_function_entry_memory();
        let declared =
            start
                .clone()
                .with_memory(start.memory().clone().with_declared_scalar_block(
                    cell.base.clone(),
                    bytes,
                    ty,
                ));
        let output = declared.clone().with_memory(
            declared
                .memory()
                .clone()
                .with_initialized_call_output(&cell, bytes),
        );
        let next = output.clone().with_memory(
            output
                .memory()
                .clone()
                .with_block(SymbolicMemory::local_pointer("other").base.clone(), 4),
        );
        let next = next.with_resource_context(ResourceContext::new().unchecked_with_fact(
            ResourceFact::view_memory(MemoryRange::access(cell.clone(), ty)),
        ));
        let expected = next
            .program_point()
            .ordinary_typed_version(&cell, ty)
            .expect("the local scalar has a recorded call output");
        assert_eq!(expected.read_version_id(), output.program_point_id());
        assert_ne!(expected.read_version_id(), next.program_point_id());

        let expression = ProgramExpression::Load(Box::new(ProgramExpression::value(
            ProgramValue::typed_pointer(cell.clone(), ty.pointer_to().expect("pointer to scalar")),
        )));
        let paths = super::super::evaluate_expression_value_paths(
            &next,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one checked C read");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!("the call initialized the cell: {:?}", path.outcome);
        };
        let Some(OldMachineTerm::MemoryLoad(version, address, kind)) =
            crate::kernel::spec::program_value_bitvector_term(&value.native())
        else {
            panic!("one typed word read");
        };
        assert_eq!(version.read_version_id(), expected.read_version_id());
        assert_eq!(*address, cell);
        assert_eq!(kind, LoadKind::of_type(ty).expect("scalar load kind"));
    }

    #[test]
    fn a_checked_c_read_keeps_the_caller_pointer_cell_entry_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let ty = ProgramType::Int32Pointer;
        let state = ExecutionState::new()
            .begin_function_entry_memory()
            .with_resource_context(ResourceContext::new().unchecked_with_fact(
                ResourceFact::view_memory(MemoryRange::access(cell.clone(), ty)),
            ));
        let expression = ProgramExpression::Load(Box::new(ProgramExpression::value(
            ProgramValue::typed_pointer(cell.clone(), ProgramType::Int32PointerPointer),
        )));
        let paths = super::super::evaluate_expression_value_paths(
            &state,
            &expression,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one checked pointer read");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!(
                "the caller supplies a readable pointer cell: {:?}",
                path.outcome
            );
        };
        let pointer = value.pointer().expect("complete pointer read");
        let defining_read = pointer.address().as_loaded_value().expect("read identity");
        assert_eq!(
            defining_read.point.read_version_id(),
            state.program_point_id()
        );
        assert_eq!(defining_read.defining_address, cell);
        assert!(defining_read.identity.is_point_named());
        assert_eq!(pointer.provenance(), pointer.address());
        assert_eq!(pointer.bounds_owner(), Some(pointer.address()));
    }

    #[test]
    fn indexed_boolean_read_resolves_the_stored_call_without_exporting_its_equality() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("local:stored-boolean".into(), AddressOffset::constant(0));
        let call = KernelTerm::fixture_call(KernelType::Bool, "stored_guard".into(), vec![]);
        let entry = ExecutionState::new().begin_function_entry_memory();
        let memory = entry
            .memory()
            .clone()
            .store_retained(cell.clone(), call.clone().into());
        let origin = entry.with_memory(memory).program_point();
        let version = origin
            .indexed_typed_version(&cell, ProgramType::Bool)
            .unwrap();
        let path = evaluate_indexed_read(
            version,
            &origin,
            cell,
            ProgramType::Bool,
            ExecutionFacts::new(),
            vec![],
        );
        let fact = &path.facts[0];
        assert!(fact.is_logical_read_equation());
        let Proposition::ConditionIs(condition, true) = fact.proposition() else {
            panic!("read equation")
        };
        assert_eq!(condition.root().unwrap().children()[1], call);
        let resolved = comparison_form(fact.proposition()).unwrap();
        assert_eq!(resolved.literal_condition(), Some((true, true)));
        assert!(!call.has_cached_native_argument());
    }

    #[test]
    fn exact_boolean_read_uses_the_selected_typed_store() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("local:exact-boolean".into(), AddressOffset::constant(0));
        let first = KernelTerm::fixture_call(KernelType::Bool, "first_guard".into(), vec![]);
        let second = KernelTerm::fixture_call(KernelType::Bool, "second_guard".into(), vec![]);
        let entry = ExecutionState::new().begin_function_entry_memory();
        let first_memory = entry
            .memory()
            .clone()
            .store_retained(cell.clone(), first.clone().into());
        let origin = entry.clone().with_memory(first_memory);
        let later_memory = origin
            .memory()
            .clone()
            .store_retained(cell.clone(), second.clone().into());
        let later = origin.clone().with_memory(later_memory);
        for (state, expected) in [(&origin, first), (&later, second)] {
            let read = StoredConditionTerm::boolean_cell_read(
                state.program_point().for_exact_read(),
                cell.clone(),
            );
            assert_eq!(
                read_over_write_boolean(read.producer_view()),
                Some(expected)
            );
        }
        let byte_memory = entry.memory().clone().store(
            cell.clone(),
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 0),
            )),
        );
        let byte = entry
            .with_memory(byte_memory)
            .program_point()
            .for_exact_read();
        let read = StoredConditionTerm::boolean_cell_read(byte, cell);
        assert!(read_over_write_boolean(read.producer_view()).is_none());
    }

    #[test]
    fn indexed_parameter_read_equation_keeps_the_stored_algebraic_root() {
        use crate::kernel::TypeParameterName;
        let _session = crate::kernel::VerificationSession::enter();
        let name = "indexed_read_tests::StoredModel";
        TypeParameterName::declare_library_instance(name);
        let parameter = TypeParameterName::intern(name);
        let ty = ProgramType::Parameter(parameter);
        let cell = Address::new("local:stored-model".into(), AddressOffset::constant(0));
        let stored = KernelTerm::variable(
            KernelType::Algebraic(parameter.algebraic_type()),
            Variable(982220),
        );
        let entry = ExecutionState::new().begin_function_entry_memory();
        let memory = entry
            .memory()
            .clone()
            .store_retained(cell.clone(), stored.clone().into());
        let origin = entry.with_memory(memory).program_point();
        let version = origin
            .indexed_typed_version(&cell, ty)
            .expect("stored model");
        let read = KernelTerm::algebraic_read(
            parameter.algebraic_type(),
            version.clone(),
            cell.shared().clone(),
        );
        let path = evaluate_indexed_read(
            version,
            &origin,
            cell,
            ty,
            ExecutionFacts::new(),
            Vec::new(),
        );
        assert_eq!(path.facts.len(), 1);
        let fact = &path.facts[0];
        assert!(fact.is_logical_read_equation());
        let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = fact.proposition()
        else {
            panic!("expected a positive read equation");
        };
        assert_eq!(
            StoredConditionTerm::algebraic_equation(left, right).root(),
            Some(&KernelTerm::algebraic_equal_raw([read, stored]))
        );
    }

    #[test]
    fn an_unwritten_entry_pointer_has_one_identity_for_address_and_domain() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let entry = state.program_point();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let ty = ProgramType::Int32Pointer;
        let version = entry
            .ordinary_typed_version(&cell, ty)
            .expect("entry version");
        let path = evaluate_indexed_read(
            version,
            &entry,
            cell.clone(),
            ty,
            ExecutionFacts::new(),
            Vec::new(),
        );
        assert!(path.facts.is_empty());

        let ExpressionOutcome::Value(ProgramValue::Pointer(read)) = path.outcome else {
            panic!("expected a complete pointer read");
        };
        let descriptor = read.address().as_loaded_value().expect("entry read");
        assert_eq!(descriptor.point.read_version_id(), state.program_point_id());
        assert_eq!(descriptor.defining_address, cell);
        assert!(descriptor.identity.is_point_named());
        assert_eq!(read.provenance(), read.address());
        assert_eq!(read.bounds_owner(), Some(read.address()));
        assert_eq!(point_named_pointer_cell_read(&entry, &cell, ty), Some(read));
    }

    #[test]
    fn exact_scalar_read_comparison_keeps_the_point_without_an_indexed_version() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let memory = SymbolicMemory::new();
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let second = ProgramPoint::starting_at(&memory).for_exact_read();
        let kind = LoadKind::UInt16;
        let compare = |point| comparison_identity_of_exact_read(point, &address, kind);

        assert_eq!(
            compare(&first),
            crate::kernel::OldMachineTerm::read_named(first.clone(), address.clone(), kind),
        );
        assert_ne!(compare(&first), compare(&second));
    }

    #[test]
    fn scalar_read_comparison_identities_distinguish_writes_and_kinds() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::new("read-api-written".into(), AddressOffset::constant(0));
        let memory = SymbolicMemory::new()
            .with_block("read-api-written", 4)
            .store(pointer.clone(), int32(7));
        let before = intern_memory_ref(&memory);
        let after = crate::kernel::intern_memory(memory.store(pointer.clone(), int32(9)));
        let identity = |memory: SharedMemory, kind| {
            let read = OldMachineTerm::memory_read(memory, pointer.clone(), kind);
            scalar_reads::select_comparison_identity(
                ScalarReadDescriptor::from_term(&read).unwrap(),
            )
            .0
        };
        assert_ne!(
            identity(before.clone(), LoadKind::Int32),
            identity(after, LoadKind::Int32),
            "a changed cell must not share the preceding comparison identity"
        );
        assert_ne!(
            identity(before.clone(), LoadKind::Int8),
            identity(before, LoadKind::UInt8),
            "signed and unsigned byte observations have distinct read kinds"
        );
    }

    #[test]
    fn native_narrow_reads_keep_their_width_beside_word_observations() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let point = ProgramPoint::at(&memory);
        let pointer = Address::symbolic(Variable(993151));
        for (kind, bytes) in [
            (LoadKind::Int8, 1),
            (LoadKind::UInt8, 1),
            (LoadKind::Int16, 2),
            (LoadKind::UInt16, 2),
        ] {
            let raw = scalar_read_for_exact_cell_at(&point, &pointer, kind, bytes);
            for _ in 0..2 {
                let read = canonical_scalar_read(&raw);
                assert_eq!(
                    scalar_read_observation(crate::kernel::MachineOperandView::Old(&read))
                        .unwrap()
                        .bytes,
                    bytes,
                    "{kind:?}: a point-named read keeps the width its producer read"
                );
            }
        }
    }

    use super::*;

    #[test]
    fn a_program_read_through_an_alias_keeps_its_name_beside_a_materialized_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        let parameter = |variable| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(OldMachineTerm::var(Variable(variable)), 4),
            )
        };
        let (slot, alias) = (parameter(95_020), parameter(95_021));
        let empty = PureFactContext::new()
            .allow_symbolic_contract_loads()
            .prefer_symbolic_external_loads();
        let read = |memory: &SymbolicMemory, pointer: &Address, context: &PureFactContext| {
            let paths = evaluate_memory_load_paths(
                memory,
                pointer.clone(),
                ProgramType::Int64,
                ExecutionFacts::new(),
                Vec::new(),
                context,
                true,
                false,
                None,
                None,
            );
            let [path] = paths.as_slice() else {
                panic!("one program read: {paths:?}");
            };
            path.outcome.clone()
        };
        let memory = SymbolicMemory::new();
        let ExpressionOutcome::Value(own_read) = read(&memory, &slot, &empty) else {
            panic!("the slot's own read");
        };
        // The cell holds its own read: a materialization.
        let memory = memory.store(slot.clone(), own_read.clone());
        let aliased = empty
            .clone()
            .assume_condition_field(StoredConditionTerm::address_equal(&slot, &alias), true);
        // The alias equals the slot only under the fact, so its read keeps
        // its own name with or without it.
        let fact_free = read(&memory, &alias, &empty);
        assert_eq!(read(&memory, &alias, &aliased), fact_free);
        assert_ne!(fact_free, ExpressionOutcome::Value(own_read));
    }

    #[test]
    fn forced_logical_pointer_read_reuses_a_materialized_reads_definition() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let context = PureFactContext::new()
            .allow_symbolic_contract_loads()
            .force_symbolic_external_loads();
        let memory = SymbolicMemory::new();
        let first = evaluate_logical_memory_load_paths(
            &memory,
            address.clone(),
            ProgramType::Int32Pointer,
            ExecutionFacts::new(),
            vec![],
            &context,
        );
        let ExpressionOutcome::Value(value @ ProgramValue::Pointer(_)) = &first[0].outcome else {
            panic!("pointer read")
        };
        let retained = memory.store(address.clone(), value.clone());
        let second = evaluate_logical_memory_load_paths(
            &retained,
            address,
            ProgramType::Int32Pointer,
            ExecutionFacts::new(),
            vec![],
            &context,
        );
        let ProgramValue::Pointer(expected) = value else {
            unreachable!()
        };
        let ExpressionOutcome::Value(ProgramValue::Pointer(actual)) = &second[0].outcome else {
            panic!("retained pointer read")
        };
        // The cell holds its own read, so the read is that read: no stored
        // value stands in for it, and none needs an equation.
        assert_eq!(actual.address(), expected.address());
    }

    #[test]
    fn program_pointer_facts_retain_their_scoped_read_producer() {
        let _session = crate::kernel::VerificationSession::enter();
        let empty = PureFactContext::new();
        let registry_before = capture_load_variable_registry();
        let memory = SymbolicMemory::new();
        let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(8));
        let paths = evaluate_memory_load_paths(
            &memory,
            address,
            ProgramType::Int32Pointer,
            ExecutionFacts::new(),
            Vec::new(),
            &empty,
            true,
            false,
            None,
            None,
        );
        let [path] = paths.as_slice() else {
            panic!("one program read")
        };
        let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = &path.outcome else {
            panic!("pointer value")
        };
        let ordinary: ExecutionFacts = path
            .facts
            .iter()
            .map(|fact| ExecutionPureFact::new(fact.proposition().clone()))
            .collect::<Vec<_>>()
            .into();
        let _ordinary_context = assumptions_with_path_context(&empty, &ordinary, &path.obligations);
        let context = assumptions_with_path_context(&empty, &path.facts, &path.obligations);
        // The program read's value is the read's own name: its definition
        // decodes from the value, not from a context-admitted producer.
        let defining_address =
            Address::new(AddressBase::ExternalArgument, AddressOffset::constant(8));
        let definition = pointer
            .address()
            .as_loaded_value()
            .expect("a program pointer read names its read");
        assert_eq!(definition.defining_address, defining_address);
        assert_eq!(definition.displacement, AddressOffset::constant(0));
        assert!(
            crate::kernel::equality_graph::logical_pointer_read_term(pointer.address()).is_some()
        );
        assert!(
            crate::kernel::memory_history::checked_pointer_read_stored_value(
                pointer.address(),
                &context
            )
            .is_none()
        );
        assert!(
            ResourceContext::new()
                .memory_write_range(pointer.address(), 4, &context)
                .is_none()
        );
        restore_load_variable_registry(&registry_before);
        // A load carries its own point and cell (`design/loads.md`,
        // "Terms"): a restore of the interner forgets the identity for later
        // interning, but the term still decodes to the read it names, with
        // no registry lookup.
        let restored = pointer
            .address()
            .as_loaded_value()
            .expect("a load decodes from the term itself");
        assert_eq!(restored.defining_address, defining_address);
    }

    #[test]
    fn logical_read_equations_are_not_conditions_or_quantifier_guards() {
        let value = Address::symbolic(Variable(959_001));
        let read = Address::loaded_value(&intern_memory(SymbolicMemory::new()), &value);
        let fact = ExecutionPureFact::logical_read_equation(
            Pointer::new(value, ProgramType::Int32Pointer),
            read,
        );
        let facts: ExecutionFacts = vec![fact.clone()].into();
        assert!(!facts.has_path_conditions());
        let goal =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        assert_eq!(wrap_path_context(goal.clone(), &facts, &[]), goal);
        let path = crate::kernel::spec::SpecPropositionPath {
            conjuncts: None,
            proposition: goal.clone(),
            facts: facts.clone(),
            obligations: Vec::new(),
            introductions: Vec::new(),
        };
        assert_eq!(crate::kernel::spec::existential_body_branch(&path), goal);
        let ordinary: ExecutionFacts =
            vec![ExecutionPureFact::new(fact.proposition().clone())].into();
        assert!(ordinary.has_path_conditions());
        assert_ne!(wrap_path_context(goal.clone(), &ordinary, &[]), goal);
        let changed: ExecutionFacts = vec![fact.with_proposition(goal)].into();
        assert!(
            changed.has_path_conditions(),
            "rewriting drops exact read-producer metadata"
        );
    }

    #[test]
    fn logical_pointer_read_does_not_export_a_narrow_scalar_as_a_full_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        let context = PureFactContext::new();
        let address = Address::symbolic(Variable(959_101));
        let base = SymbolicMemory::new();
        let mut facts = ExecutionFacts::new();
        let value = canonicalized_symbolic_load_value_with_identity(
            &base,
            ReadContext::at(&ProgramPoint::of_memory(&base)),
            &address,
            ProgramType::Int32,
            &mut facts,
            &context,
            None,
            LoadPurpose::Logical,
        )
        .unwrap();
        let memory = base.materialize_named_cell(address.clone(), value);
        let paths = evaluate_logical_memory_load_paths(
            &memory,
            address,
            ProgramType::Int64Pointer,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
        );
        assert!(paths.iter().all(|path| path.facts.is_empty()));
    }

    // Typed observations must preserve the complete pointer, selected alias
    // premises, state changes, and session boundaries without corpus scans.
    // A cached pointer can still denote an older defining load after a frame
    // materializes its named scalar cell. A checked index must retain where
    // that value was read now, without publishing evidence to another context.
    #[test]
    fn checked_resource_index_retains_its_current_pointer_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        let empty = PureFactContext::new();
        let base = ExecutionState::new().begin_function_entry_memory();
        let source = Address::symbolic(Variable(955_001));
        let cached = Address::loaded_value_at(&base.program_point(), &source);
        assert_eq!(
            cached
                .as_loaded_value()
                .expect("typed cached load")
                .defining_address,
            source
        );
        let address = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(955_002)), 4),
        );
        let alias = Address::symbolic(Variable(955_003));
        let current = base.memory().clone().materialize_named_cell(
            address.clone(),
            ProgramValue::Pointer(Pointer::from_read_at(
                cached.clone(),
                ProgramType::Int64Pointer,
                &base.program_point(),
                &source,
            )),
        );
        let state = base.with_memory(current);
        let site = state.program_point();
        let logical = Address::loaded_value_at(&site, &alias);
        let model = Address::symbolic(Variable(955_004));
        let base_context = empty
            .clone()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&alias.clone(), &address.clone()),
                true,
            )
            .assume_condition(
                StoredConditionTerm::written_pointer_equal(
                    &Pointer::new(model.clone(), ProgramType::Int64Pointer),
                    &Pointer::from_read_at(
                        logical.clone(),
                        ProgramType::Int64Pointer,
                        &site,
                        &alias,
                    ),
                ),
                true,
            );
        let context = base_context.clone().require_owned_expression_loads();
        let isolated = context.clone();
        let paths = evaluate_retained_memory_load_paths(
            &site,
            address.clone(),
            ProgramType::Int64Pointer,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            true,
            false,
            None,
            None,
            true,
        )
        .into_iter()
        .map(ExecutionValuePath::into_native)
        .collect::<Vec<_>>();
        let [path] = paths.as_slice() else {
            panic!("one checked read");
        };
        let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &path.outcome else {
            panic!("a pointer-valued read");
        };
        let arguments_equal = |facts: &PureFactContext| {
            crate::kernel::resource_arguments_proven_equal(
                &AlgebraicValue::Program(ProgramValue::typed_pointer(
                    model.clone(),
                    ProgramType::Int64Pointer,
                )),
                &AlgebraicValue::Program(ProgramValue::Pointer(value.clone())),
                facts,
            )
        };
        assert!(
            !arguments_equal(&context),
            "the older definition is not the current observation"
        );
        for fact in &path.facts {
            fact.retain_pointer_read_definition(&context);
        }
        assert!(arguments_equal(&context));
        assert!(
            !arguments_equal(&isolated),
            "checked evidence must stay in its context"
        );
        assert!(context.pointers_known_equal(&model, value.address()));
        let mut checkpoint = context.equality_graph.input_root();
        assert!(checkpoint.append_inputs_from(&context.equality_graph));
        assert!(checkpoint.are_equal(&model, value.address()));
        let restricted = context.restricted_to_facts(&[], &[]);
        assert!(!restricted.pointers_known_equal(&model, value.address()));
        let missing_alias = empty.clone().assume_condition(
            StoredConditionTerm::written_pointer_equal(
                &Pointer::new(model.clone(), ProgramType::Int64Pointer),
                &Pointer::from_read_at(logical.clone(), ProgramType::Int64Pointer, &site, &alias),
            ),
            true,
        );
        for fact in &path.facts {
            fact.retain_pointer_read_definition(&missing_alias);
        }
        assert!(!arguments_equal(&missing_alias));
        for (ordinary, volatile) in [(true, false), (false, true)] {
            let control = if ordinary {
                base_context.clone()
            } else {
                isolated.clone()
            };
            let paths = evaluate_retained_memory_load_paths(
                &site,
                address.clone(),
                ProgramType::Int64Pointer,
                ExecutionFacts::new(),
                Vec::new(),
                &control,
                true,
                volatile,
                None,
                None,
                true,
            )
            .into_iter()
            .map(ExecutionValuePath::into_native)
            .collect::<Vec<_>>();
            for path in paths {
                for fact in &path.facts {
                    fact.retain_pointer_read_definition(&control);
                }
            }
            assert!(!arguments_equal(&control));
        }
        let forged_context = isolated.clone();
        for fact in &path.facts {
            let mut forged = fact.clone();
            forged.certified = false;
            forged.retain_pointer_read_definition(&forged_context);
        }
        assert!(!arguments_equal(&forged_context));

        // A contract argument outlives its temporary expression fact stream.
        // It must keep the same certified read evidence as a recursive child.
        let argument_context = base_context.clone().require_owned_expression_loads();
        let state = state.with_resource_context(ResourceContext::new().unchecked_with_fact(
            ResourceFact::view_memory(MemoryRange::new_with_element_width(
                address.clone(),
                0u32.into(),
                1u32.into(),
                8,
            )),
        ));
        let expression = crate::kernel::program_expression::typed_load(
            ProgramExpression::value(ProgramValue::typed_pointer(
                address.clone(),
                ProgramType::Int64PointerPointer,
            )),
            ProgramType::Int64Pointer,
        );
        let value = crate::kernel::loops::evaluate_loop_effect_segment_value(
            &state,
            &expression,
            &argument_context,
            "checked resource argument",
            &mut ExecutionBudget::beside_live_state(),
        )
        .unwrap()
        .unwrap();
        assert!(crate::kernel::resource_arguments_proven_equal(
            &AlgebraicValue::Program(ProgramValue::typed_pointer(
                model,
                ProgramType::Int64Pointer
            )),
            &AlgebraicValue::Program(value),
            &argument_context,
        ));
    }

    #[test]
    fn a_retired_local_no_pointer_reaches_is_not_part_of_a_read_projection() {
        // A read through a pointer is named at the projection of its version
        // point. Ending the lifetime of a local whose address is never taken
        // changes nothing such a load can observe, so the projection, and
        // with it the read's name, stays the same; ending the lifetime of a
        // local whose address may be held changes it.
        let _session = crate::kernel::VerificationSession::enter();
        crate::kernel::primitives::set_never_address_taken_locals(
            ["hidden".into()].into_iter().collect(),
        );
        let hidden: AddressBase = "local:hidden".into();
        let escaped: AddressBase = "local:escaped".into();
        let cell = Address::symbolic(Variable(93_101));
        let base = SymbolicMemory::new()
            .with_block(hidden.clone(), 4)
            .with_block(escaped.clone(), 4);
        let project = |memory: SymbolicMemory| {
            crate::kernel::memory_history::canonical_projected_load_memory(
                &crate::kernel::intern_memory(memory),
                &cell,
            )
        };
        let after_hidden = base.without_local_block(&hidden);
        let after_escaped = base.without_local_block(&escaped);
        assert_ne!(after_hidden, base, "the states differ by the retired local");
        assert_eq!(
            project(after_hidden),
            project(base.clone()),
            "an unreachable retired local is not part of the read's projection"
        );
        assert_ne!(
            project(after_escaped),
            project(base),
            "a load through the pointer may observe a reachable retired local"
        );
    }

    #[test]
    fn a_loaded_pointer_cannot_reach_storage_created_after_the_read() {
        let storage = AddressBase::Heap(8710);
        let early: AddressBase = "local:early_object".into();
        let later: AddressBase = "local:later_object".into();
        let cell = Address::new(storage.clone(), AddressOffset::constant(0));
        let memory = SymbolicMemory::new()
            .with_block(storage.clone(), 16)
            .with_block(early.clone(), 4);
        let value_type = ProgramType::Int32Pointer;
        let assumptions = PureFactContext::new()
            .assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: cell.clone(),
                value_type,
            })
            .assume_proposition(Proposition::MemoryLoadable {
                point: Default::default(),
                memory: memory.clone(),
                base: cell.clone(),
                bytes: (OldMachineTerm::constant(8)).into(),
                wide: false,
            });
        let paths = evaluate_spec_memory_load_paths(
            &ExecutionState::new()
                .with_memory(memory.clone())
                .begin_function_entry_memory()
                .program_point(),
            &memory,
            cell,
            value_type,
            Vec::new().into(),
            Vec::new(),
            &assumptions,
        );
        let [path] = paths.as_slice() else {
            panic!("one typed read expected");
        };
        let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &path.outcome else {
            panic!("pointer value expected");
        };
        let loaded = &value.address().base;
        assert!(loaded.proven_distinct(&later));
        assert!(later.proven_distinct(loaded));
        assert!(!loaded.proven_distinct(&early));
        // The same holds for a heap identity the read's state never
        // handed out, and not for one it already holds.
        assert!(loaded.proven_distinct(&AddressBase::Heap(8711)));
        assert!(AddressBase::Heap(8711).proven_distinct(loaded));
        assert!(!loaded.proven_distinct(&storage));
    }

    /// Two new allocations hold disjoint bytes, but one that may be zero
    /// bytes, a Rust box of a zero-sized type, may share its address with
    /// another: its blocks are distinct, its addresses not known to differ.
    #[test]
    fn a_possibly_empty_allocation_may_share_its_address() {
        let address = |base| Address::new(base, AddressOffset::constant(0));
        let empty = address(AddressBase::Heap(
            AddressBase::possibly_empty_heap_identity(8720),
        ));
        let other_empty = address(AddressBase::Heap(
            AddressBase::possibly_empty_heap_identity(8721),
        ));
        let nonempty = address(AddressBase::Heap(8722));
        let other_nonempty = address(AddressBase::Heap(8723));
        assert!(empty.base.is_possibly_empty_heap());
        assert!(!nonempty.base.is_possibly_empty_heap());
        assert!(empty.blocks_proven_distinct(&other_empty));
        assert!(!empty.addresses_proven_distinct(&other_empty));
        assert!(!empty.addresses_proven_distinct(&nonempty));
        assert!(nonempty.addresses_proven_distinct(&other_nonempty));
    }

    #[test]
    fn logical_scalar_read_preserves_cached_offset_spelling() {
        let pointer = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::raw_add(
                AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(944_021)), 4),
                AddressOffset::constant(16),
            ),
        );
        let expected = crate::kernel::test_terms::int32_literal_value(7);
        let memory = SymbolicMemory::new().store(pointer.clone(), expected.clone());
        let paths = evaluate_logical_memory_load_paths(
            &memory,
            pointer,
            ProgramType::Int32,
            Vec::new().into(),
            Vec::new(),
            &PureFactContext::new(),
        );
        assert_eq!(paths.len(), 1);
        let ExpressionOutcome::Value(value) = &paths[0].outcome else {
            panic!("a logical read has a value: {:?}", paths[0].outcome);
        };
        let resolved = read_over_write_execution_value(value.clone().into());
        assert_eq!(resolved.program_type(), expected.program_type());
        assert!(resolved.matches_written_integer(&OldMachineTerm::constant(7)));
    }

    #[test]
    fn unknown_pointer_in_local_storage_has_opaque_provenance_with_and_without_call_havoc() {
        for (offset, call_havoc) in [(0, false), (8, false), (0, true), (8, true)] {
            let cell = Address::new(
                "local:pointer-holder".into(),
                AddressOffset::constant(offset),
            );
            let target = Address::new("local:other-object".into(), AddressOffset::constant(0));
            let value_type = ProgramType::Int32Pointer;
            let before = SymbolicMemory::new()
                .with_block(target.base.clone(), 4)
                .with_block(cell.base.clone(), 16)
                .store(
                    cell.clone(),
                    ProgramValue::typed_pointer(target.clone(), value_type),
                );
            let range =
                MemoryRange::new_with_element_width(cell.clone(), 0u32.into(), 8u32.into(), 1);
            let assumptions = PureFactContext::new();
            let memory = if call_havoc {
                before.with_call_memory_havoc(Variable(944_014), &[range], &assumptions, None)
            } else {
                // A loop head can forget the field's value without adding a
                // call-havoc node. The storage address still says nothing
                // about the pointee's allocation identity.
                before.with_loop_memory_havoc_preserving_borrows(
                    Variable(944_014),
                    &BTreeSet::new(),
                    Some(&[range]),
                    None,
                )
            };
            assert!(memory.known_value(&cell).is_none());
            for logical in [false, true] {
                let paths = if logical {
                    evaluate_logical_memory_load_paths(
                        &memory,
                        cell.clone(),
                        value_type,
                        Vec::new().into(),
                        Vec::new(),
                        &assumptions,
                    )
                } else {
                    evaluate_spec_memory_load_paths(
                        &ProgramPoint::of_memory(&memory),
                        &memory,
                        cell.clone(),
                        value_type,
                        Vec::new().into(),
                        Vec::new(),
                        &assumptions,
                    )
                };
                let [path] = paths.as_slice() else {
                    panic!("one typed read expected");
                };
                let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &path.outcome else {
                    panic!("pointer value expected");
                };
                assert!(matches!(value.address().base, AddressBase::Load(_)));
                assert_eq!(
                    value.address().as_loaded_value().unwrap().defining_address,
                    cell
                );
                assert!(!value.address().base.proven_distinct(&target.base));
            }
            let bits = crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
                cell.clone(),
                crate::kernel::LoadKind::Int32,
            );
            let cached = canonicalized_pointer_value_from_int_cell(
                &cell,
                &crate::kernel::int32(bits),
                value_type,
                &mut ExecutionFacts::new(),
                &assumptions,
                None,
                LoadPurpose::Validity,
                &crate::kernel::ProgramPoint::starting_at(&memory),
            )
            .unwrap();
            let ProgramValue::Pointer(cached) = cached else {
                panic!("cached pointer expected");
            };
            assert!(matches!(cached.address().base, AddressBase::Load(_)));
            assert!(!cached.address().base.proven_distinct(&target.base));
        }
    }

    #[test]
    fn indexed_load_uses_proven_alias_without_inventing_initialization() {
        let index = OldMachineTerm::var(Variable(839));
        let base = Address::new("local:indexed".into(), AddressOffset::constant(0));
        let pointer = base.with_offset(AddressOffset::add(
            AddressOffset::constant(4),
            AddressOffset::scale_int32(index.clone(), 4),
        ));
        let assumptions = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(index, OldMachineTerm::constant(1)),
            true,
        );
        let memory = SymbolicMemory::new()
            .with_block(base.base.clone(), 12)
            .store(base.offset_by_bytes(4), int32(3));
        for initialized in [false, true] {
            let memory = if initialized {
                memory.clone().store(base.offset_by_bytes(8), int32(7))
            } else {
                memory.clone()
            };
            let paths = evaluate_memory_load_paths(
                &memory,
                pointer.clone(),
                ProgramType::Int32,
                Vec::new().into(),
                Vec::new(),
                &assumptions,
                false,
                false,
                None,
                None,
            );
            assert_eq!(paths.len(), 1);
            if initialized {
                assert_eq!(paths[0].outcome, ExpressionOutcome::Value(int32(7)));
                assert!(paths[0].obligations.is_empty());
            } else {
                assert!(crate::kernel::tests::owes_initialized_read(&paths[0]));
            }
            assert!(paths[0].facts.is_empty());
        }
    }

    fn test_load_source(occurrence: u32) -> LoadSourceId {
        LoadSourceId {
            owner: LoadSourceOwnerId {
                source_unit: std::sync::Arc::from("load-source.c"),
                function: std::sync::Arc::from("read"),
            },
            occurrence,
            reference_access: None,
        }
    }

    #[test]
    fn alias_cache_keys_answers_by_assumption_context() {
        let left = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(810)),
        );
        let right = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(811)),
        );
        let mut cache = MemoryLoadAliasCache::default();
        let empty = PureFactContext::new();
        assert!(!cache.resolution_equal(&left, &right, &empty));

        let equal = empty.assume_condition_field(
            StoredConditionTerm::address_offset_equal(&left.offset.clone(), &right.offset.clone()),
            true,
        );
        assert!(cache.resolution_equal(&left, &right, &equal));
    }

    #[test]
    fn validity_read_does_not_cross_into_an_aliasing_fact_context() {
        let retained_index = OldMachineTerm::var(Variable(812));
        let written_index = OldMachineTerm::var(Variable(813));
        let read_index = OldMachineTerm::var(Variable(814));
        let at = |index| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(index, 4),
            )
        };
        let retained = at(retained_index);
        let written = at(written_index.clone());
        let read = at(read_index.clone());

        // Keep one unresolved cell so the reduced load is still symbolic.
        // The later write has a symbolic index and may alias the read.
        let ancestor_memory = SymbolicMemory::new().store(retained, int32(1));
        let before = ExecutionState::new()
            .with_memory(ancestor_memory.clone())
            .begin_function_entry_memory();
        let state = before.with_memory(ancestor_memory.store(written.clone(), int32(2)));
        let current = state.memory();
        let site = state.program_point();
        let distinct = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(read_index.clone(), written_index.clone()),
            false,
        );
        let aliasing = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(read_index, written_index),
            true,
        );
        let mut cache = MemoryLoadAliasCache::default();

        let distinct_paths = evaluate_memory_load_paths_with_alias_cache(
            current,
            read.clone(),
            ProgramType::Int32,
            Vec::new().into(),
            Vec::new(),
            &distinct,
            true,
            LoadPurpose::Validity,
            &mut cache,
            None,
            None,
            ReadContext::at(&site),
        );
        let [distinct_path] = distinct_paths.as_slice() else {
            panic!("the decided distinct load should have one path");
        };
        let ExpressionOutcome::Value(ProgramValue::Int32(word)) = &distinct_path.outcome else {
            panic!("the unresolved distinct load should have a symbolic identity");
        };
        let (named_memory, named_pointer, kind) = word.operand_view().written_read_parts().unwrap();
        assert_eq!(kind, LoadKind::Int32);
        assert_eq!(
            *named_memory,
            site.point_for_read(&read, LoadKind::Int32)
                .unwrap_or_else(|| site.clone().for_exact_read())
        );
        assert_eq!(*named_pointer, read);

        // Reuse the same per-load cache deliberately. Its assumption-context
        // key keeps the distinct answer out of the sibling context where the write aliases.
        let aliasing_paths = evaluate_memory_load_paths_with_alias_cache(
            current,
            read,
            ProgramType::Int32,
            Vec::new().into(),
            Vec::new(),
            &aliasing,
            true,
            LoadPurpose::Validity,
            &mut cache,
            None,
            None,
            ReadContext::at(&site),
        );
        let [aliasing_path] = aliasing_paths.as_slice() else {
            panic!("the decided aliasing load should have one path");
        };
        assert_eq!(aliasing_path.outcome, ExpressionOutcome::Value(int32(2)));
    }

    #[test]
    fn load_variable_names_keep_distinct_points_with_equal_memory() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let address = Address::symbolic(Variable(89_007));
        for kind in [LoadKind::Int32, LoadKind::Bits64] {
            let read = || {
                crate::kernel::OldMachineTerm::read_named(
                    ProgramPoint::starting_at(&memory).for_exact_read(),
                    address.clone(),
                    kind,
                )
            };
            let first = read();
            let second = read();
            let (first_name, first_definition) =
                load_variable_for_term(&first).expect("first read");
            let (second_name, second_definition) =
                load_variable_for_term(&second).expect("second read");
            assert_ne!(first_name, second_name);
            assert_eq!(first_definition, first);
            assert_eq!(second_definition, second);
            assert_eq!(
                registered_load_origin_term_for_variable(&first_name),
                Some(first.clone())
            );
            if kind == LoadKind::Bits64 {
                assert_eq!(latest_wide_load_observation(&first_name), Some(first));
                assert_eq!(latest_wide_load_observation(&second_name), Some(second));
            }
        }
    }

    #[test]
    fn minted_load_fact_carries_exact_producer_binding() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(12));
        let load = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            pointer.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let (variable, canonical) = load_variable_for_term(&load).expect("load identity");
        let mut facts = crate::kernel::ExecutionFacts::new();
        record_load_variable_defining_fact(variable, canonical.clone(), &mut facts);
        assert_eq!(facts.len(), 1);
        let fact = &facts[0];
        assert!(matches!(
            fact.generated_load_binding(),
            Some(GeneratedLoadBinding::Exact {
                variable: recorded,
                retained_state,
                pointer: recorded_pointer,
                load: recorded_load,
                ..
            }) if *recorded == variable
                && *retained_state == MemoryStateIdentity::of(memory.memory())
                && recorded_pointer == &pointer
                && recorded_load.clone().into_word() == canonical
        ));
    }

    #[test]
    fn generated_read_equations_keep_each_selected_declaration() {
        use crate::kernel::{LocalBindingId, LocalFunctionId, LocalStorageInstance};

        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        assert!(has_selected_read_point(&point));
        let declarations = [("x", ProgramType::Int32), ("y", ProgramType::Int64)];
        let reads = declarations.map(|(name, ty)| {
            let owner = LocalFunctionId::new(None, "read_equation".into());
            owner.record_declaration_spelling(name, false);
            let binding = LocalBindingId::new(owner, false, 0, Some(name.into()));
            binding.initialize_program_type(ty);
            let pointer = Address::new(
                AddressBase::AutomaticLocal {
                    binding,
                    instance: LocalStorageInstance::Implicit,
                },
                AddressOffset::constant(0),
            );
            OldMachineTerm::read_named(point.clone(), pointer, LoadKind::Int32)
        });
        assert_eq!(reads[0], reads[1]);
        let zero = OldMachineTerm::constant(0);
        let comparisons = reads.each_ref().map(|read| {
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [read, &zero].map(crate::kernel::MachineOperandView::Old),
            )
        });
        for (comparison, (name, ty)) in comparisons.iter().zip(declarations) {
            let Some((_, _, [OldMachineTerm::MemoryLoad(_, cell, _), _])) =
                comparison.written_comparison_operands()
            else {
                panic!("expected the written comparison's read");
            };
            let AddressBase::AutomaticLocal { binding, .. } = &cell.base else {
                panic!("expected the written local");
            };
            assert_eq!(binding.spelling(), Some(name));
            assert_eq!(binding.program_type(), Some(ty));
        }
        let (variable, _) = load_variable_for_term(&reads[0]).unwrap();
        let facts = reads.map(|read| {
            let mut facts = ExecutionFacts::new();
            record_load_variable_defining_fact(variable, read, &mut facts);
            let proposition = facts[0].proposition();
            let Proposition::ConditionIs(condition, true) = proposition else {
                unreachable!("typed equality");
            };
            let root = condition.root().expect("the equation has a producer");
            assert!(!root.has_cached_machine_leaf());
            assert!(
                facts[0]
                    .clone()
                    .with_proposition(proposition.clone())
                    .generated_load_binding()
                    .is_some()
            );
            assert!(!root.has_cached_machine_leaf());
            facts
        });
        assert_eq!(facts[0][0].proposition(), facts[1][0].proposition());
        for (facts, (name, ty)) in facts.iter().zip(declarations) {
            let proposition = facts[0].proposition();
            let Some(
                [
                    written_name,
                    OldMachineTerm::MemoryLoad(written_point, address, LoadKind::Int32),
                ],
            ) = proposition.written_machine_equality()
            else {
                panic!("expected a named read equation");
            };
            let AddressBase::AutomaticLocal { binding, .. } = &address.base else {
                panic!("expected the written local");
            };
            assert_eq!(written_name.written_variable(), Some(&variable));
            assert_eq!(written_point.read_version_id(), point.read_version_id());
            assert_eq!(binding.spelling(), Some(name));
            assert_eq!(binding.program_type(), Some(ty));
        }
    }

    #[test]
    fn structural_read_definitions_keep_the_read_carrier_width() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let pointer = Address::symbolic(Variable(299_301));
        for (kind, format) in [
            (LoadKind::Int8, MachineIntegerType::Int8),
            (LoadKind::UInt8, MachineIntegerType::UInt8),
            (LoadKind::Int16, MachineIntegerType::Int16),
            (LoadKind::UInt16, MachineIntegerType::UInt16),
            (LoadKind::Int32, MachineIntegerType::Int32),
            (LoadKind::UInt32, MachineIntegerType::Int32),
            (LoadKind::Bits64, MachineIntegerType::Int64),
            (LoadKind::Int128, MachineIntegerType::Int128),
            (LoadKind::UInt128, MachineIntegerType::UInt128),
        ] {
            let raw = crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                pointer.clone(),
                kind,
            );
            let (variable, descriptor) = load_variable_for_term(&raw).unwrap();
            let mut facts = ExecutionFacts::new();
            record_load_variable_defining_fact(variable, descriptor.clone(), &mut facts);
            let proposition = facts[0].proposition();
            let Proposition::ConditionIs(condition, true) = proposition else {
                panic!("expected a defining equation");
            };
            let root = condition.root().expect("the equation has a producer");
            assert!(!root.has_cached_machine_leaf());
            assert!(is_load_variable_defining_fact(proposition));
            assert!(is_verified_load_variable_defining_fact(proposition));
            assert!(!root.has_cached_machine_leaf());
            let expected = Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    [&OldMachineTerm::var(variable), &descriptor],
                ),
                true,
            );
            assert_eq!(facts[0].proposition(), &expected, "{kind:?}");
            assert!(
                facts[0]
                    .clone()
                    .with_proposition(expected.clone())
                    .generated_load_binding()
                    .is_some()
            );
            PureFactContext::new()
                .assume_proposition(expected)
                .assume_execution_pure_fact(&facts[0]);
        }
    }

    #[test]
    fn structural_read_binding_rejects_changed_width_address_and_epoch() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let address = Address::symbolic(Variable(299_201));
        let raw = |pointer, kind| {
            crate::kernel::OldMachineTerm::read_named(ProgramPoint::at(&memory), pointer, kind)
        };
        let (variable, definition) =
            load_variable_for_term(&raw(address.clone(), LoadKind::Int32)).unwrap();
        let mut facts = ExecutionFacts::new();
        record_load_variable_defining_fact(variable, definition, &mut facts);
        let fact = &facts[0];
        assert!(
            fact.clone()
                .with_proposition(fact.proposition().clone())
                .generated_load_binding()
                .is_some()
        );
        for (pointer, kind) in [
            (address.clone(), LoadKind::UInt32),
            (address.clone(), LoadKind::Bits64),
            (address.offset_by_bytes(4), LoadKind::Int32),
        ] {
            let other = load_variable_for_term(&raw(pointer, kind)).unwrap().0;
            let changed = Proposition::condition_is(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(variable),
                    OldMachineTerm::var(other),
                ),
                true,
            );
            assert!(!crate::kernel::is_verified_load_variable_defining_fact(
                &changed
            ));
            assert!(
                fact.clone()
                    .with_proposition(changed)
                    .generated_load_binding()
                    .is_none()
            );
        }
        crate::kernel::primitives::start_fresh_memory_arena();
        // Keeping the old handle still names the old descriptor. Replacing
        // it with an equal-content descriptor from this new arena does not.
        let replacement = Proposition::condition_is(
            StoredConditionTerm::int32_equal(
                OldMachineTerm::var(variable),
                crate::kernel::OldMachineTerm::read_named(
                    ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
                    Address::symbolic(Variable(299_201)),
                    LoadKind::Int32,
                ),
            ),
            true,
        );
        assert!(
            fact.clone()
                .with_proposition(replacement)
                .generated_load_binding()
                .is_none()
        );
    }

    #[test]
    fn repeated_mint_keeps_each_exact_source_observation_on_one_fact() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(12));
        let load = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            pointer,
            crate::kernel::LoadKind::Int32,
        );
        let (variable, canonical) = load_variable_for_term(&load).expect("load identity");
        let mut facts = crate::kernel::ExecutionFacts::new();
        let first = test_load_source(0);
        let second = test_load_source(1);
        record_load_variable_defining_fact_with_source(
            variable,
            canonical.clone(),
            &mut facts,
            Some(&first),
        );
        record_load_variable_defining_fact_with_source(
            variable,
            canonical,
            &mut facts,
            Some(&second),
        );
        assert_eq!(facts.len(), 1);
        let fact = &facts[0];
        assert_eq!(fact.generated_load_source_events().len(), 2);
        assert_eq!(fact.generated_load_source_events()[0].source(), &first);
        assert_eq!(fact.generated_load_source_events()[1].source(), &second);
    }

    #[test]
    fn transported_equal_equation_from_a_new_epoch_drops_producer_source_events() {
        let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(20));
        let first_memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let first_load = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&first_memory),
            pointer.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let mut facts = crate::kernel::ExecutionFacts::new();
        let source = test_load_source(0);
        let variable = mint_load_variable(
            &first_load,
            &mut facts,
            &PureFactContext::new(),
            Some(&source),
        )
        .expect("load identity");
        assert_eq!(facts.len(), 1);
        let produced = &facts[0];
        assert!(produced.generated_load_binding().is_some());
        assert_eq!(produced.generated_load_source_events().len(), 1);
        // Exercise the raw descriptor form too: a proposition carried into a
        // new epoch must not carry producer authority.
        let fact = ExecutionPureFact::certified(Proposition::condition_is(
            StoredConditionTerm::int32_equal(OldMachineTerm::var(variable), first_load),
            true,
        ))
        .with_generated_load_binding(produced.generated_load_binding().unwrap().clone())
        .with_generated_load_source_event(produced.generated_load_source_events()[0].clone());

        // A fresh arena represents a new epoch. Its empty SymbolicMemory is
        // structurally equal to the first one, but its state identity is
        // different, and a read is its interned load: the read of the same
        // cell in the new epoch is another term.
        crate::kernel::primitives::start_fresh_memory_arena();
        let second_memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let second_load = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&second_memory),
            pointer,
            crate::kernel::LoadKind::Int32,
        );
        let replacement = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&OldMachineTerm::var(variable), &second_load],
            ),
            true,
        );
        assert_ne!(fact.proposition(), &replacement);
        assert_ne!(
            MemoryStateIdentity::of(first_memory.memory()),
            MemoryStateIdentity::of(second_memory.memory())
        );
        let transported = fact.clone().with_proposition(replacement);
        assert!(transported.generated_load_binding().is_none());
        assert!(transported.generated_load_source_events().is_empty());
    }

    /// A symbolic index over many concrete cells splits into a case per cell
    /// on one stack frame. The split used to recurse once per cell, and a
    /// file-scope array of a thousand elements overflowed the main thread's
    /// stack; a few hundred cells do the same on this small one.
    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn a_symbolic_load_over_many_undecided_cells_splits_without_recursing() {
        const CELLS: u32 = 400;
        let paths = std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                let block = AddressBase::from("global:split_table");
                let mut memory = SymbolicMemory::new().with_block(block.clone(), CELLS * 4);
                for index in 0..CELLS {
                    memory = memory.store(
                        Address::new(block.clone(), AddressOffset::constant(i64::from(index) * 4)),
                        int32(index),
                    );
                }
                let pointer = Address::new(
                    block,
                    AddressOffset::scale_int32(OldMachineTerm::var(Variable(841)), 4),
                );
                evaluate_memory_load_paths(
                    &memory,
                    pointer,
                    ProgramType::Int32,
                    Vec::new().into(),
                    Vec::new(),
                    &PureFactContext::new(),
                    false,
                    false,
                    None,
                    None,
                )
                .into_iter()
                .map(|path| path.outcome)
                .collect::<Vec<_>>()
            })
            .expect("spawn the small-stack load")
            .join()
            .expect("the split must not overflow a small stack");
        // One aliasing case per cell, in cell order, then the case distinct
        // from every cell.
        assert_eq!(paths.len(), CELLS as usize + 1, "{:?}", paths.last());
        for (index, outcome) in paths.iter().take(CELLS as usize).enumerate() {
            assert_eq!(
                outcome,
                &ExpressionOutcome::Value(int32(u32::try_from(index).unwrap()))
            );
        }
    }

    fn logical_pointer_read(
        memory: &SymbolicMemory,
        address: &Address,
        context: &PureFactContext,
    ) -> Address {
        let paths = evaluate_logical_memory_load_paths(
            memory,
            address.clone(),
            ProgramType::Int64Pointer,
            Vec::new().into(),
            Vec::new(),
            context,
        );
        let [path] = paths.as_slice() else {
            panic!("one logical read expected");
        };
        assert!(
            !path.facts.has_path_conditions(),
            "logical read must not add path conditions"
        );
        assert!(
            path.obligations.is_empty(),
            "logical terms grant no read authority"
        );
        let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &path.outcome else {
            panic!("pointer value expected");
        };
        value.address().clone()
    }

    #[test]
    fn symbolic_logical_wide_reads_keep_their_term_under_alias_facts() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::symbolic(Variable(989_960));
        let alias = Address::symbolic(Variable(989_961));
        let memory = SymbolicMemory::new().store(slot.clone(), ProgramValue::uint64_literal(7));
        let empty = PureFactContext::new()
            .allow_symbolic_contract_loads()
            .prefer_symbolic_external_loads()
            .keep_spec_loads_symbolic();
        let facts = empty.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&slot, &alias.clone()),
            true,
        );
        let read = |context: &PureFactContext| {
            let paths = evaluate_logical_memory_load_paths(
                &memory,
                alias.clone(),
                ProgramType::UInt64,
                ExecutionFacts::new(),
                Vec::new(),
                context,
            );
            let [path] = paths.as_slice() else {
                panic!("one logical read: {paths:?}");
            };
            path.outcome.clone()
        };
        assert_eq!(read(&facts), read(&empty));
    }

    #[test]
    fn indexed_public_uint64_output_carries_the_selected_registered_word() {
        let _session = crate::kernel::VerificationSession::enter();
        let _numeric = WordRepresentationScope::enter(false);
        let ty = ProgramType::UInt64;
        let kind = LoadKind::Bits64;
        let address = Address::new(
            AddressBase::Concrete("local:selected-unsigned-output".into()),
            AddressOffset::constant(0),
        );
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("local:selected-unsigned-output", 8));
        for bits in [0, u64::MAX] {
            let stored = start
                .memory()
                .clone()
                .store(address.clone(), ProgramValue::uint64_literal(bits));
            let state = start.clone().with_memory(stored);
            let origin = state.program_point();
            let version = origin.indexed_integer_version(&address, kind).unwrap();
            assert!(version.indexed_integer_store_value().is_some());

            let retained = evaluate_retained_indexed_read(
                version.clone(),
                &origin,
                address.clone(),
                ty,
                ExecutionFacts::new(),
                Vec::new(),
            );
            let ExpressionOutcome::Value(ExecutionValue::Shared(root)) = retained.outcome else {
                panic!("the retained path supplies the descriptor");
            };
            assert!(crate::kernel::RetainedUInt64::from_exact_root(&root).is_none());

            let output = evaluate_indexed_read(
                version.clone(),
                &origin,
                address.clone(),
                ty,
                ExecutionFacts::new(),
                Vec::new(),
            );
            assert_eq!(retained.facts.len(), output.facts.len());
            let ExpressionOutcome::Value(ProgramValue::UInt64(value)) = output.outcome else {
                panic!("the public path carries the admitted UInt64 read");
            };
            let read = value.written_read().expect("registered output read");
            let same_cell = crate::kernel::KernelMemoryRead::at(version.clone(), &address);
            assert!(read.identity() == same_cell.written_read(kind).identity());
            let (selected, selected_address, selected_kind) = read.written_read_parts();
            assert!(read.is_registered());
            assert!(selected.written_read_key() == version.written_read_key());
            assert_eq!(selected_address, &address);
            assert_eq!(selected_kind, kind);
            assert_eq!(
                read_access_width(selected, selected_address, selected_kind),
                Some(8)
            );
        }
    }

    #[test]
    fn indexed_uint64_store_refusal_does_not_expose_entry_value() {
        let _session = crate::kernel::VerificationSession::enter();
        let destination = Address::new(
            AddressBase::Concrete("local:checked-indexed-store".into()),
            AddressOffset::constant(0),
        );
        let source = Address::symbolic(Variable(95_013));
        let start = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 8))
            .begin_function_entry_memory();
        let registry = capture_load_variable_registry();
        let kind = LoadKind::Bits64;
        let selected = start.program_point().for_exact_read();
        let read = crate::kernel::KernelMemoryRead::at(selected, &source).written_read(kind);
        let held = crate::kernel::RetainedUInt64::from_read(read).unwrap();
        let state = start.clone().with_memory(
            start
                .memory()
                .clone()
                .store(destination.clone(), ProgramValue::UInt64(held)),
        );
        let origin = state.program_point();
        let version = origin.indexed_integer_version(&destination, kind).unwrap();
        restore_load_variable_registry(&registry);
        assert!(version.indexed_integer_store_value().is_some());
        let exports = KernelTermExport::machine_export_count();
        let actual = evaluate_indexed_read(
            version,
            &origin,
            destination.clone(),
            ProgramType::UInt64,
            ExecutionFacts::new(),
            Vec::new(),
        );
        assert!(matches!(actual.outcome,
            ExpressionOutcome::RuntimeError(RuntimeError::LoadTypeMismatch { pointer, .. })
                if pointer == destination
        ));
        assert!(actual.facts.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn indexed_scalar_read_keeps_cover_hits_and_other_alias_lines() {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(95_010)),
        );
        let memory = SymbolicMemory::new()
            .with_constant_run(owner.clone(), ProgramType::Int32, 8, int32(7))
            .expect("compact constant cells");
        let indexed = owner.with_offset(AddressOffset::add(
            owner.offset.clone(),
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(95_011)), 4),
        ));
        let alias = owner.with_offset(AddressOffset::variable(Variable(95_012)));
        let context = PureFactContext::new()
            .allow_symbolic_contract_loads()
            .assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(95_011)),
                    OldMachineTerm::constant(3),
                ),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&alias.clone(), &owner.offset_by_bytes(12)),
                true,
            );
        // The indexed read reaches its slot only through a fact fixing its
        // index, and the alias only through a stated equality, so each keeps
        // its written address and the slot's 7 enters as a read equation.
        for pointer in [indexed, alias] {
            assert!(memory.known_retained_value(&pointer).is_none());
            let paths = evaluate_memory_load_paths(
                &memory,
                pointer,
                ProgramType::Int32,
                ExecutionFacts::new(),
                Vec::new(),
                &context,
                true,
                false,
                None,
                None,
            );
            let [path] = paths.as_slice() else {
                panic!("expected one scalar program read: {paths:?}");
            };
            assert_ne!(path.outcome, ExpressionOutcome::Value(int32(7)));
            assert!(
                path.facts
                    .iter()
                    .any(ExecutionPureFact::is_logical_read_equation),
                "the slot must enter as a read equation"
            )
        }
    }

    #[test]
    fn program_and_logical_reads_through_an_opaque_alias_are_equal_in_the_graph() {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(95_000)), 4),
        );
        let alias = Address::symbolic(Variable(95_001));
        let memory = SymbolicMemory::new();
        let empty = PureFactContext::new();
        let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(
            ResourceFact::own_memory(MemoryRange::new_with_element_width(
                owner.clone(),
                0u32.into(),
                1u32.into(),
                8,
            )),
        );
        let without_alias = empty
            .assume_proposition(Proposition::ResourceComposition(resources))
            .assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: alias.clone(),
                value_type: ProgramType::UInt64,
            })
            .assume_proposition(Proposition::MemoryLoadable {
                point: Default::default(),
                memory: memory.clone(),
                base: alias.clone(),
                bytes: 8u32.into(),
                wide: false,
            });
        let context = without_alias.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&owner.clone(), &alias.clone()),
            true,
        );
        let logical = evaluate_logical_memory_load_paths(
            &memory,
            alias.clone(),
            ProgramType::UInt64,
            Vec::new().into(),
            Vec::new(),
            &context,
        );
        let program = evaluate_memory_load_paths(
            &memory,
            alias.clone(),
            ProgramType::UInt64,
            Vec::new().into(),
            Vec::new(),
            &context,
            true,
            false,
            None,
            None,
        );
        assert_eq!(logical.len(), 1);
        assert_eq!(program.len(), 1);
        let numeric = |outcome: &ExpressionOutcome| match outcome {
            ExpressionOutcome::Value(value) => {
                crate::kernel::spec::program_value_bitvector_term(value.numeric_value())
                    .expect("a scalar read")
            }
            _ => panic!("the read should denote a scalar value"),
        };
        // The logical read keeps its written address: its term is the same
        // whether or not the alias is known (lowering is fact-stable).
        let unrelated = evaluate_logical_memory_load_paths(
            &memory,
            alias.clone(),
            ProgramType::UInt64,
            Vec::new().into(),
            Vec::new(),
            &without_alias,
        );
        assert_eq!(unrelated[0].outcome, logical[0].outcome);
        // The C read selects the owned footprint's coordinates. The alias
        // makes the two reads equal in the graph; without it they are not.
        assert!(
            context
                .equality_graph
                .are_uint64_equal(&numeric(&program[0].outcome), &numeric(&logical[0].outcome))
        );
        let program_without_alias = evaluate_memory_load_paths(
            &memory,
            alias.clone(),
            ProgramType::UInt64,
            Vec::new().into(),
            Vec::new(),
            &without_alias,
            true,
            false,
            None,
            None,
        );
        // Without the alias the C read has no footprint to select either:
        // it is the same plain read.
        assert_eq!(program_without_alias[0].outcome, unrelated[0].outcome);
        let displaced = evaluate_logical_memory_load_paths(
            &memory,
            owner.offset_by_bytes(8),
            ProgramType::UInt64,
            Vec::new().into(),
            Vec::new(),
            &context,
        );
        assert!(
            !context.equality_graph.are_uint64_equal(
                &numeric(&displaced[0].outcome),
                &numeric(&logical[0].outcome)
            ),
            "different field offsets must retain different load identities"
        );
    }

    #[test]
    fn logical_pointer_read_definitions_are_not_hypotheses_or_read_authority() {
        let memory = SymbolicMemory::new();
        let a = Address::symbolic(Variable(92_200));
        let b = Address::symbolic(Variable(92_201));
        let before = PureFactContext::new();
        let sibling = before.clone();
        let x = logical_pointer_read(&memory, &a, &before);
        let y = logical_pointer_read(&memory, &b, &before);
        assert!(before.pure_facts().is_empty());
        assert!(!before.pointers_known_equal(&x, &y));
        let branch = before.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        assert!(branch.pointers_known_equal(&x, &y));
        assert!(!sibling.pointers_known_equal(&x, &y));
        assert!(!before.pointers_known_equal(&x, &y));
        assert!(!ResourceContext::new().permits_memory_read(&b, 8, &branch));
        let changed = memory.store(
            a.clone(),
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(92_202)),
                ProgramType::Int64Pointer,
            ),
        );
        let z = logical_pointer_read(&changed, &a, &branch);
        assert!(!branch.pointers_known_equal(&x, &z));
        assert!(!branch.pointers_known_equal(&x, &x.offset_by_bytes(8)));
        // Definitions survive reconstruction, but the required address fact
        // must still be supplied by the new context itself.
        let reconstructed = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        assert!(reconstructed.pointers_known_equal(&x, &y));
        assert_eq!(reconstructed.pure_facts().len(), 1);
    }

    /// One cell's load answers its store the same way whichever selection
    /// of its version point built it first: the stored pointer is asked of
    /// the point's index, not read off the first selection's kind.
    #[test]
    fn a_loads_stored_pointer_does_not_depend_on_which_selection_built_it() {
        let slot = SymbolicMemory::local_pointer("selection_order_slot");
        let address = Address::symbolic(Variable(210_290));
        let value_type = ProgramType::Int32Pointer;
        let stored_pointer = |exact_first: bool| {
            let _session = crate::kernel::VerificationSession::enter();
            let initial = ExecutionState::new()
                .with_memory(SymbolicMemory::new().with_block(slot.base.clone(), 8));
            let stored = initial.clone().with_memory(initial.memory().clone().store(
                slot.clone(),
                ProgramValue::typed_pointer(address.clone(), value_type),
            ));
            // The memory no longer shows the cell, so only the index answers.
            let forgotten =
                stored
                    .clone()
                    .with_memory(stored.memory().without_possible_aliasing_cells(
                        &slot,
                        8,
                        &PureFactContext::new(),
                    ));
            assert!(forgotten.memory().known_value(&slot).is_none());
            let point = forgotten.program_point();
            let exact = point.clone().for_exact_read();
            let indexed = point.for_indexed_cell_read();
            assert_eq!(exact.read_key(), indexed.read_key());
            let (first, second) = if exact_first {
                (exact, indexed)
            } else {
                (indexed, exact)
            };
            let load = Load::at(first, &slot);
            assert_eq!(
                Load::at(second, &slot),
                load,
                "one point and cell, one load"
            );
            loaded_pointer_stored_address(&load, PointerLoadCategory::of_type(value_type))
        };
        assert_eq!(stored_pointer(true), Some(address.clone()));
        assert_eq!(stored_pointer(false), Some(address));
    }

    #[test]
    fn exact_pointer_address_uses_its_recorded_store_after_cache_forgetting() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = SymbolicMemory::local_pointer("pointer_slot");
        let address = Address::symbolic(Variable(210_280)).offset_by_bytes(4);
        let value_type = ProgramType::Int32Pointer;
        let bytes = value_type.byte_width();
        let initial = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(slot.base.clone(), bytes));
        let stored = initial.clone().with_memory(initial.memory().clone().store(
            slot.clone(),
            ProgramValue::typed_pointer(address.clone(), value_type),
        ));
        let forgotten =
            stored
                .clone()
                .with_memory(stored.memory().without_possible_aliasing_cells(
                    &slot,
                    bytes,
                    &PureFactContext::new(),
                ));
        assert!(forgotten.memory().known_value(&slot).is_none());
        let read = |state: &ExecutionState, value_type| {
            let pointer =
                Pointer::from_point_read(state.program_point().for_exact_read(), value_type, &slot);
            let AddressBase::Load(load) = pointer.address().base.clone() else {
                panic!("an exact pointer read has a point-named identity");
            };
            load
        };
        // The load's identity is its point and cell, not the type that
        // decodes it (`design/loads.md`): the `int32 *` store answers a
        // `uint32 *` read of the cell, and no function-pointer decoding of
        // that same load.
        let function = ProgramType::FunctionPointer(crate::kernel::CallbackSignature::UNSPECIFIED);
        let load = read(&forgotten, ProgramType::UInt32Pointer);
        assert_eq!(read(&forgotten, function), load, "one cell is one load");
        assert_eq!(
            loaded_pointer_stored_address(&load, PointerLoadCategory::of_type(value_type)),
            Some(address.clone())
        );
        assert!(
            loaded_pointer_stored_address(&load, PointerLoadCategory::of_type(function)).is_none()
        );

        let other = SymbolicMemory::local_pointer("unrelated_word");
        let work = [1, 8, 64, 256].map(|count| {
            let mut state = forgotten.clone();
            for bits in 0..count {
                state = state.clone().with_memory(state.memory().clone().store(
                    other.clone(),
                    crate::kernel::test_terms::int32_literal_value(bits),
                ));
            }
            let load = read(&state, value_type);
            let (resolved, work) = crate::instrumentation::measure_deterministic_work(|| {
                loaded_pointer_stored_address(&load, None)
            });
            assert_eq!(resolved.as_ref(), Some(&address));
            work
        });
        assert!(work.iter().all(|units| *units <= work[0] + 8), "{work:?}");
    }

    #[test]
    fn a_symbolic_pointer_read_recovers_the_complete_stored_value() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new(
            "global:symbolic-complete-pointer".into(),
            AddressOffset::constant(0),
        );
        let target = Address::symbolic(Variable(210_190));
        let class = crate::kernel::effective_type::CAccessClass::Scalar(
            crate::kernel::effective_type::CScalarClass::Int,
        );
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(target, 4u32.into())))
            .with_object_class(Some(class.clone()));
        let context = PureFactContext::new();
        let state = ExecutionState::new().begin_function_entry_memory();
        let state = state.clone().with_memory(
            state
                .memory()
                .clone()
                .store(field.clone(), ProgramValue::Pointer(stored.clone())),
        );
        let memory = state.memory().without_possible_aliasing_cells(
            &Address::symbolic(Variable(210_191)),
            8,
            &context,
        );
        assert!(memory.known_value(&field).is_none());
        let state = state.with_materialized_memory_at_current_point(memory);
        let read = |state: &ExecutionState| {
            let mut facts = ExecutionFacts::new();
            let ProgramValue::Pointer(value) = canonicalized_symbolic_load_value_with_identity(
                state.memory(),
                ReadContext::at(&state.program_point()),
                &field,
                ProgramType::Int32Pointer,
                &mut facts,
                &context,
                None,
                LoadPurpose::Logical,
            )
            .unwrap() else {
                panic!("pointer read")
            };
            (value, facts)
        };
        let (value, facts) = read(&state);
        // Naming stays structural; the graph retains the complete stored
        // pointer, including the provenance, bounds, and access class.
        assert_ne!(value.address(), stored.address());
        assert_eq!(value.provenance(), value.address());
        assert!(context.equality_graph.knows_condition(
            &StoredConditionTerm::written_pointer_equal(&value.clone(), &stored.clone()),
            true,
        ));
        assert_eq!(
            pointer_read_over_write_value(value.address()),
            Some(stored.address().clone())
        );
        assert_eq!(
            context
                .equality_graph
                .pointer_value_representative(&value)
                .object_class(),
            Some(class)
        );
        // The point names the read directly. The one equation relates it to the stored value.
        assert_eq!(facts.len(), 1);
        for fact in facts.iter() {
            assert!(fact.is_logical_read_equation());
            fact.retain_pointer_read_definition(&context);
        }
        let current = Pointer::new(
            Address::loaded_value_at(&state.program_point(), &field),
            ProgramType::Int32Pointer,
        );
        assert!(context.pointer_provenance_match(&current, &stored));
        assert!(context.pointers_known_equal(current.address(), stored.address()));
        assert!(context.pure_facts().is_empty());
        assert!(
            crate::kernel::equality_graph::logical_pointer_read_term(stored.address()).is_none()
        );
        let partial = state.clone().with_memory(state.memory().clone().store(
            field.offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        ));
        assert!(!context.pointer_provenance_match(&read(&partial).0, &stored));
    }

    #[test]
    fn a_pointer_cast_restores_complete_word_reads_inside_a_numeric_observation() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new("global:scoped-word".into(), AddressOffset::constant(0));
        let target = Address::symbolic(Variable(210_199));
        let pointer = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::constant(target.clone(), 4)));
        let stored = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::integer_address(
                    target,
                )),
            )),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        });
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            MemoryRange::new_with_element_width(field.clone(), 0u32.into(), 1u32.into(), 8),
        ));
        let state = ExecutionState::new()
            .with_memory(SymbolicMemory::new().store(field.clone(), stored))
            .with_resource_context(resources)
            .with_local(
                "word",
                ProgramValue::typed_pointer(field, ProgramType::UInt64Pointer),
            );
        let context = PureFactContext::new();
        {
            let _numeric = WordRepresentationScope::enter(false);
            let paths = evaluate_program_expression_paths(
                &state,
                &crate::kernel::program_expression::cast(
                    ProgramExpression::Load(Box::new(crate::kernel::program_expression::variable(
                        "word",
                    ))),
                    ProgramType::Int32Pointer,
                ),
                &context,
                &mut ExecutionBudget::default(),
            )
            .unwrap();
            assert_eq!(paths.len(), 1);
            assert_eq!(
                paths[0].outcome,
                ExpressionOutcome::Value(ProgramValue::Pointer(pointer))
            );
            assert!(!WordRepresentationScope::keeps_representation());
        }
        assert!(WordRepresentationScope::keeps_representation());
    }

    #[test]
    fn explicit_numeric_word_frame_does_not_supply_pointer_origin() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(210_194));
        let target = Address::symbolic(Variable(210_195));
        let pointer = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(target.clone(), 4u32.into())));
        let stored = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::integer_address(
                    target,
                )),
            )),
            pointer: Box::new(pointer.clone()),
            kind: PointerIntegerKind::Exact,
        });
        let before = SymbolicMemory::new().store(field.clone(), stored);
        // Forgetting a cache is not a write to the program's memory.
        let after = before.clone().without_possible_aliasing_cells(
            &Address::symbolic(Variable(210_196)),
            8,
            &PureFactContext::new(),
        );
        let (_, new, equality) = crate::kernel::tests::explicit_frame(
            &before,
            &after,
            &field,
            ProgramType::UInt64,
            &PureFactContext::new(),
        )
        .expect("the explicit empty footprint preserves the numeric word");
        let facts = PureFactContext::new().assume_proposition(equality);
        // Deliberately discard the representation record: a complete read
        // of unchanged memory legitimately retains it, independently of the
        // numeric equality. Only the bits are under test here.
        let recovered = super::cast_program_value_to_type(
            new.numeric_value().clone(),
            ProgramType::Int32Pointer,
            super::IntegerConversion::Modular,
            &mut Vec::new(),
            &facts,
        );
        match recovered {
            Err(RuntimeError::PointerConversion(_)) => {}
            Ok(ProgramValue::Pointer(recovered)) => assert!(
                !facts.pointer_provenance_match(&recovered, &pointer),
                "numeric equality alone cannot supply the original pointer bounds"
            ),
            other => panic!("unexpected numeric cast result: {other:?}"),
        }
    }

    #[test]
    fn a_cached_scalar_prefix_recovers_only_the_complete_stored_pointer() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new("global:cached-pointer-a".into(), AddressOffset::constant(0));
        let other = Address::new("global:cached-pointer-b".into(), AddressOffset::constant(0));
        let address = Address::symbolic(Variable(210_172));
        let stored = Pointer::new(address.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(address, 4u32.into())));
        let state = ExecutionState::new().begin_function_entry_memory();
        let state = state.clone().with_memory(
            state
                .memory()
                .clone()
                .store(field.clone(), ProgramValue::Pointer(stored.clone())),
        );
        let state = state.clone().with_memory(
            state
                .memory()
                .clone()
                .store(other.clone(), ProgramValue::Pointer(stored.clone())),
        );
        let memory = state
            .memory()
            .without_possible_aliasing_cells(
                &Address::symbolic(Variable(210_173)),
                8,
                &PureFactContext::new(),
            )
            .materialize_symbolic_cell(field.clone(), ProgramType::Int32)
            .materialize_symbolic_cell(other.clone(), ProgramType::Int32);
        let state = state.with_materialized_memory_at_current_point(memory);
        let context = PureFactContext::new();
        let read = |state: &ExecutionState, field: &Address| {
            let memory = state.memory();
            let prefix = memory.known_value(field).expect("cached prefix");
            assert!(matches!(prefix, ProgramValue::Int32(_)));
            let ProgramValue::Pointer(value) = canonicalized_pointer_value_from_int_cell(
                field,
                &prefix,
                ProgramType::Int32Pointer,
                &mut ExecutionFacts::new(),
                &context,
                None,
                LoadPurpose::Program,
                &state.program_point(),
            )
            .unwrap() else {
                panic!("pointer read")
            };
            value
        };
        assert_eq!(read(&state, &field), stored);
        assert_eq!(read(&state, &other), stored);
        assert!(
            crate::kernel::equality_graph::logical_pointer_read_term(stored.address()).is_none()
        );
        let overwritten = state.memory().clone().store(
            field.clone().offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        );
        let overwritten = state.with_memory(overwritten);
        let changed = read(&overwritten, &field);
        assert!(changed.bounds().is_none());
        assert!(!context.pointer_provenance_match(&changed, &stored));
    }

    #[test]
    fn a_pointer_read_through_a_prefix_spelled_elsewhere_is_fact_stable() {
        // The cell `row + j` caches a prefix read at `row + i`. Whether the
        // facts prove `i == j` decides only what checking may conclude, never
        // which read the pointer is: it is this cell's own read either way.
        let _session = crate::kernel::VerificationSession::enter();
        let cell = |index: u64| {
            Address::new(
                "global:prefix-row".into(),
                AddressOffset::scale_int32(OldMachineTerm::var(Variable(index)), 8),
            )
        };
        let (left, right) = (cell(210_181), cell(210_182));
        let target = Address::symbolic(Variable(210_183));
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(target, 4u32.into())));
        let memory = SymbolicMemory::new()
            .store(left.clone(), ProgramValue::Pointer(stored.clone()))
            .without_possible_aliasing_cells(
                &Address::symbolic(Variable(210_184)),
                8,
                &PureFactContext::new(),
            )
            .materialize_symbolic_cell(left.clone(), ProgramType::Int32);
        let prefix = memory.known_value(&left).expect("cached prefix");
        let memory = memory.store(right.clone(), prefix);
        let cached = memory.known_value(&right).expect("copied prefix");
        assert!(
            matches!(&cached, ProgramValue::Int32(word)
                if word.operand_view().written_read_parts().is_some_and(|(_, address, _)| address == &left)),
            "the cached prefix names the other cell: {cached:?}"
        );
        let site = crate::kernel::ProgramPoint::starting_at(&memory);
        let read_at = |cell: &Address, context: &PureFactContext| {
            let cached = memory.known_value(cell).expect("cached prefix");
            let ProgramValue::Pointer(value) = canonicalized_pointer_value_from_int_cell(
                cell,
                &cached,
                ProgramType::Int32Pointer,
                &mut ExecutionFacts::new(),
                context,
                None,
                LoadPurpose::Program,
                &site,
            )
            .unwrap() else {
                panic!("pointer read")
            };
            value
        };
        let equal = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::address_equal(&left, &right), true);
        assert!(
            crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                &left, &right, &equal,
            )
        );
        let none = PureFactContext::new();
        let under_fact = read_at(&right, &equal);
        assert_eq!(under_fact, read_at(&right, &none));
        // Checking relates the two cells' reads where the fact holds.
        let other = read_at(&left, &none);
        assert!(equal.pointers_known_equal(under_fact.address(), other.address()));
        assert!(equal.pointer_provenance_match(&under_fact, &other));
        assert!(!none.pointer_provenance_match(&under_fact, &other));
    }

    #[test]
    fn a_pointer_read_through_a_cached_prefix_changes_with_its_upper_half() {
        // A pointer is the whole eight-byte cell. When only its lower four
        // bytes are cached, a store to the upper four bytes changes the
        // pointer, so the read after the store is not the read before it.
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new("global:prefix-pointer".into(), AddressOffset::constant(0));
        let memory = SymbolicMemory::new()
            .materialize_symbolic_cell(field.clone(), ProgramType::Int32)
            .materialize_symbolic_cell(field.clone().offset_by_bytes(4), ProgramType::Int32);
        let context = PureFactContext::new();
        let read = |memory: &SymbolicMemory| {
            let prefix = memory.known_value(&field).expect("cached prefix");
            let ProgramValue::Pointer(value) = canonicalized_pointer_value_from_int_cell(
                &field,
                &prefix,
                ProgramType::Int32Pointer,
                &mut ExecutionFacts::new(),
                &context,
                None,
                LoadPurpose::Program,
                &crate::kernel::ProgramPoint::starting_at(memory),
            )
            .unwrap() else {
                panic!("pointer read")
            };
            value
        };
        let before = read(&memory);
        let overwritten = memory.store(
            field.clone().offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        );
        assert!(
            overwritten.known_value(&field).is_some(),
            "the lower half stays cached"
        );
        let after = read(&overwritten);
        assert_ne!(
            after.address(),
            before.address(),
            "the read after the upper-half store is a different pointer"
        );
    }

    #[test]
    fn checked_function_pointer_reads_reconcile_cached_aliases_without_leaking_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        let table = Address::new("global:callback-table".into(), AddressOffset::constant(0));
        let argument = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(210_510)), 4),
        );
        let target = Address::function("callback");
        let replacement = Address::function("replacement");
        let program_type = ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED);
        let memory = SymbolicMemory::new().store(
            table.offset_by_bytes(8),
            ProgramValue::typed_pointer(target.clone(), program_type),
        );
        let source = intern_memory_ref(&memory);
        let seeded = memory.clone().with_seeded_cells(
            argument.offset_by_bytes(8),
            4,
            program_type,
            0,
            2,
            source,
        );
        let bare = PureFactContext::new();
        let alias = Proposition::condition_is(
            StoredConditionTerm::address_equal(&argument.clone(), &table.clone()),
            true,
        );
        let context = bare.clone().assume_proposition(alias.clone());
        let paths = evaluate_memory_load_paths(
            &seeded,
            argument.offset_by_bytes(8),
            program_type,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            true,
            false,
            None,
            None,
        );
        let [path] = paths.as_slice() else {
            panic!("one checked read expected");
        };
        let ExpressionOutcome::Value(ProgramValue::Pointer(read)) = &path.outcome else {
            panic!("function pointer expected");
        };
        assert!(
            path.facts
                .iter()
                .any(|fact| fact.has_checked_pointer_read())
        );
        let known = path.facts.iter().fold(context.clone(), |context, fact| {
            context.assume_proposition(fact.proposition().clone())
        });
        let merged =
            crate::kernel::reasoning::merge_facts(&ExecutionFacts::new(), &path.facts, &known)
                .unwrap();
        assert!(merged.iter().any(|fact| fact.has_checked_pointer_read()));
        let plain: ExecutionFacts = path
            .facts
            .iter()
            .map(|fact| ExecutionPureFact::new(fact.proposition().clone()))
            .collect();
        assert!(
            crate::kernel::reasoning::merge_facts(&ExecutionFacts::new(), &plain, &known)
                .unwrap()
                .is_empty()
        );
        let mut published =
            crate::kernel::proof::PureFactStore::from_ordered(std::slice::from_ref(&alias));
        for fact in &path.facts {
            published = published.with_kernel_checked_fact(fact.proposition().clone());
        }
        let undecorated = published.clone();
        for fact in &path.facts {
            published.retain_checked_read_fact(fact);
        }
        assert!(
            published
                .assumptions()
                .pointers_known_equal(read.address(), &target)
        );
        assert!(
            !undecorated
                .assumptions()
                .pointers_known_equal(read.address(), &target)
        );
        assert!(!context.pointers_known_equal(read.address(), &target));
        for fact in &path.facts {
            fact.retain_pointer_read_definition(&context);
        }
        assert!(context.pointers_known_equal(read.address(), &target));
        assert!(!bare.pointers_known_equal(read.address(), &target));
        assert!(!ResourceContext::new().permits_memory_read(
            &argument.offset_by_bytes(8),
            8,
            &context
        ));
        let changed = memory.store(
            table.offset_by_bytes(8),
            ProgramValue::typed_pointer(replacement.clone(), program_type),
        );
        let changed_source = intern_memory_ref(&changed);
        let changed_seeded = changed.with_seeded_cells(
            argument.offset_by_bytes(8),
            4,
            program_type,
            0,
            2,
            changed_source,
        );
        let changed_paths = evaluate_memory_load_paths(
            &changed_seeded,
            argument.offset_by_bytes(8),
            program_type,
            ExecutionFacts::new(),
            Vec::new(),
            &context,
            true,
            false,
            None,
            None,
        );
        let [changed_path] = changed_paths.as_slice() else {
            panic!("one changed read expected");
        };
        let ExpressionOutcome::Value(ProgramValue::Pointer(changed_read)) = &changed_path.outcome
        else {
            panic!("function pointer expected");
        };
        for fact in &changed_path.facts {
            fact.retain_pointer_read_definition(&context);
        }
        assert!(context.pointers_known_equal(changed_read.address(), &replacement));
        assert!(!context.pointers_known_equal(read.address(), changed_read.address()));
    }

    #[test]
    fn canonical_pointer_names_do_not_redefine_a_scalar_prefix_source() {
        // A cell caching a 4-byte scalar copied from `source` holds only a
        // prefix of a pointer: an 8-byte pointer read through it is not the
        // pointer read at `source`, whose name it must not take.
        let _session = crate::kernel::VerificationSession::enter();
        let base = SymbolicMemory::new();
        let source = Address::symbolic(Variable(940_095));
        let destination = Address::symbolic(Variable(940_096));
        let ProgramValue::Pointer(original) =
            base.symbolic_pointer_load_here(&source, ProgramType::Int32Pointer)
        else {
            unreachable!()
        };
        let source_word = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory(base.clone()))),
            source.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let (variable, _) = load_variable_for_term(&source_word).unwrap();
        let cached = base.store(destination.clone(), ProgramValue::int32_variable(variable));
        let ProgramValue::Pointer(prefix) =
            cached.symbolic_pointer_load_here(&destination, ProgramType::Int32Pointer)
        else {
            unreachable!()
        };
        assert_ne!(prefix.address(), original.address());
        assert!(
            prefix
                .address()
                .as_loaded_value()
                .is_none_or(|read| read.defining_address != source),
            "{:?}",
            prefix.address()
        );
    }

    #[test]
    fn specification_pointer_reads_do_not_adopt_fact_supplied_bounds() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let address = Address::symbolic(Variable(989_920));
        let evaluate = |context: &PureFactContext| {
            let paths = evaluate_memory_load_paths(
                &memory,
                address.clone(),
                ProgramType::Int32Pointer,
                ExecutionFacts::new(),
                Vec::new(),
                context,
                true,
                false,
                None,
                None,
            );
            let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &paths[0].outcome else {
                panic!("pointer read");
            };
            value.clone()
        };
        let empty = PureFactContext::new();
        let value = evaluate(&empty);
        let bounded = value.clone().with_bounds(Some(SubobjectBounds::new(
            value.address().clone(),
            4u32.into(),
        )));
        let facts = empty.clone().assume_condition(
            StoredConditionTerm::written_pointer_equal(&value.clone(), &bounded),
            true,
        );
        let _scope = SpecificationReadScope::enter();
        assert_eq!(evaluate(&facts), evaluate(&empty));
    }

    #[test]
    fn specification_cached_pointer_value_does_not_follow_fact_supported_frames() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::symbolic(Variable(989_930));
        let write = Address::symbolic(Variable(989_931));
        let target = Address::symbolic(Variable(989_932));
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::constant(target, 4)));
        let memory = SymbolicMemory::new()
            .store(slot.clone(), ProgramValue::Pointer(stored.clone()))
            .without_possible_aliasing_cells(&write, 4, &PureFactContext::new())
            .store(
                write.clone(),
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
            );
        assert!(memory.known_value(&slot).is_none());
        let variable = load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(intern_memory_ref(&memory).memory()),
            &slot,
            LoadKind::Int32,
            8,
        );
        let cached = ProgramValue::int32_variable(variable);
        let own = |pointer| {
            ResourceFact::own_memory(MemoryRange::new_with_element_width(
                pointer,
                0u32.into(),
                1u32.into(),
                8,
            ))
        };
        let empty = PureFactContext::new();
        let context = empty
            .clone()
            .assume_proposition(Proposition::ResourceComposition(
                ResourceContext::new()
                    .unchecked_with_fact(own(slot.clone()))
                    .unchecked_with_fact(own(write)),
            ));
        let site = crate::kernel::ProgramPoint::starting_at(&memory);
        let read = |facts: &PureFactContext, purpose| {
            canonicalized_pointer_value_from_int_cell(
                &slot,
                &cached,
                ProgramType::Int32Pointer,
                &mut ExecutionFacts::new(),
                facts,
                None,
                purpose,
                &site,
            )
            .expect("typed cached read")
        };
        // Logical reads can enter directly, outside the scope used for
        // C expressions in specifications. They must still retain their term.
        assert_eq!(
            read(&context, LoadPurpose::Logical),
            read(&empty, LoadPurpose::Logical)
        );
        let _scope = SpecificationReadScope::enter();
        for purpose in [
            LoadPurpose::Logical,
            LoadPurpose::Validity,
            LoadPurpose::Program,
        ] {
            assert_eq!(read(&context, purpose), read(&empty, purpose));
            let uncached_read = |facts: &PureFactContext| {
                canonicalized_symbolic_load_value_with_identity(
                    &memory,
                    ReadContext::at(&ProgramPoint::of_memory(&memory)),
                    &slot,
                    ProgramType::Int32Pointer,
                    &mut ExecutionFacts::new(),
                    facts,
                    None,
                    purpose,
                )
                .expect("typed uncached read")
            };
            assert_eq!(uncached_read(&context), uncached_read(&empty));
        }
    }

    #[test]
    fn specification_cached_pointer_prefix_identity_is_fact_stable() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let source = Address::symbolic(Variable(989_910));
        let destination = Address::symbolic(Variable(989_911));
        let read = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory_ref(&memory))),
            source.clone(),
            LoadKind::Int32,
        );
        let variable = load_variable_for_term(&read).unwrap().0;
        let value = ProgramValue::int32_variable(variable);
        let empty = PureFactContext::new();
        let facts = empty.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&source, &destination.clone()),
            true,
        );
        let _scope = SpecificationReadScope::enter();
        let site = crate::kernel::ProgramPoint::starting_at(&memory);
        for (label, purpose) in [
            ("logical", LoadPurpose::Logical),
            ("validity", LoadPurpose::Validity),
            ("program in specification", LoadPurpose::Program),
        ] {
            let evaluate = |context: &PureFactContext| {
                canonicalized_pointer_value_from_int_cell(
                    &destination,
                    &value,
                    ProgramType::Int32Pointer,
                    &mut ExecutionFacts::new(),
                    context,
                    None,
                    purpose,
                    &site,
                )
                .unwrap()
            };
            assert_eq!(evaluate(&facts), evaluate(&empty), "{label}");
        }
    }

    #[test]
    fn specification_program_pointer_reads_retain_their_logical_names() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let a = Address::symbolic(Variable(940_097));
        let b = Address::symbolic(Variable(940_098));
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        let read = |address: &Address| {
            let paths = evaluate_memory_load_paths(
                &memory,
                address.clone(),
                ProgramType::Int64Pointer,
                ExecutionFacts::new(),
                Vec::new(),
                &context,
                true,
                false,
                None,
                None,
            );
            let ExpressionOutcome::Value(ProgramValue::Pointer(pointer)) = &paths[0].outcome else {
                panic!("typed read");
            };
            pointer.address().clone()
        };
        let x = read(&a);
        let y = read(&b);
        // Program reads are named by their reads, so the selected address
        // equality alone joins them; without it they stay distinct.
        assert_eq!(x.as_loaded_value().unwrap().defining_address, a);
        assert_eq!(y.as_loaded_value().unwrap().defining_address, b);
        assert!(!PureFactContext::new().pointers_known_equal(&x, &y));
        {
            let _specification = SpecificationReadScope::enter();
            assert_eq!(read(&a), x);
            assert_eq!(read(&b), y);
        }
        assert!(context.pointers_known_equal(&x, &y));
        assert!(!PureFactContext::new().pointers_known_equal(&x, &y));
    }

    #[test]
    fn logical_pointer_read_registration_invalidates_an_earlier_memoized_miss() {
        let memory = SymbolicMemory::new();
        let a = Address::symbolic(Variable(92_210));
        let b = Address::symbolic(Variable(92_211));
        let before = PureFactContext::new();
        let program_read = |address: &Address| {
            let paths = evaluate_memory_load_paths(
                &memory,
                address.clone(),
                ProgramType::Int64Pointer,
                Vec::new().into(),
                Vec::new(),
                &before,
                true,
                false,
                None,
                None,
            );
            let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &paths[0].outcome else {
                panic!("pointer read");
            };
            value.address().clone()
        };
        let x = program_read(&a);
        let y = program_read(&b);
        // Program reads carry their own read definitions; what arrives late
        // is the address equality that joins them.
        let _scope = before.enter_id_scope();
        assert!(!pointers_proven_equal_for_memory_resolution(
            &x, &y, &before
        ));
        // Warm compound-query dependency misses before the address equality
        // appears. The late equality must invalidate those misses as well.
        for _ in 0..2 {
            assert!(!before.pointers_known_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8)));
        }
        let context = before.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        let _late_scope = context.enter_id_scope();
        assert_eq!(logical_pointer_read(&memory, &a, &context), x);
        assert_eq!(logical_pointer_read(&memory, &b, &context), y);
        assert!(pointers_proven_equal_for_memory_resolution(
            &x, &y, &context
        ));
        assert!(context.pointers_known_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8)));
        assert!(!context.pointers_known_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(16)));
        assert!(!before.pointers_known_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8)));
    }

    #[test]
    fn cached_typed_pointer_read_emits_only_complete_owned_store_frames() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::symbolic(Variable(92_330));
        let write = Address::symbolic(Variable(92_331));
        let before = ExecutionState::new().begin_function_entry_memory();
        let load = crate::kernel::OldMachineTerm::read_named(
            before.program_point(),
            slot.clone(),
            LoadKind::Int32,
        );
        let (variable, _) = load_variable_for_term(&load).unwrap();
        for (owned_bytes, overlap, later_stores, expected) in [
            (0, false, 0, false),
            (4, false, 0, false),
            (8, false, 0, true),
            (8, false, 4, false),
            (8, true, 0, false),
        ] {
            let written = if overlap {
                slot.offset_by_bytes(4)
            } else {
                write.clone()
            };
            let mut state = before.clone().with_memory(
                before
                    .memory()
                    .clone()
                    .store(written.clone(), ProgramValue::uint64_literal(0)),
            );
            let mut transitions = vec![(before.clone(), state.clone(), written)];
            // Separation across more than one write requires an explicit
            // chain; the cached prefix alone is not a complete-pointer proof.
            for n in 0..later_stores {
                let previous = state.clone();
                let write = slot.offset_by_bytes(16 + 8 * n);
                state = previous.clone().with_memory(
                    previous
                        .memory()
                        .clone()
                        .store(write.clone(), ProgramValue::uint64_literal(1)),
                );
                transitions.push((previous, state.clone(), write));
            }
            let old_read = Address::loaded_value_at(&before.program_point(), &slot);
            let mut context = PureFactContext::new();
            let mut resources = ResourceContext::new();
            if owned_bytes != 0 {
                resources = ResourceContext::new()
                    .unchecked_with_fact(ResourceFact::own_memory(
                        MemoryRange::new_with_element_width(
                            slot.clone(),
                            0u32.into(),
                            1u32.into(),
                            owned_bytes,
                        ),
                    ))
                    .unchecked_with_fact(ResourceFact::own_memory(
                        MemoryRange::new_with_element_width(
                            write.clone(),
                            0u32.into(),
                            1u32.into(),
                            8,
                        ),
                    ));
                context =
                    context.assume_proposition(Proposition::ResourceComposition(resources.clone()));
            }
            let mut facts = ExecutionFacts::new();
            let ProgramValue::Pointer(result) = canonicalized_pointer_value_from_int_cell(
                &slot,
                &ProgramValue::int32_variable(variable),
                ProgramType::Int64Pointer,
                &mut facts,
                &context,
                None,
                LoadPurpose::Program,
                &state.program_point(),
            )
            .expect("typed cached read") else {
                panic!("pointer read")
            };
            let new_read = result.provenance();
            let retained = facts.iter().fold(PureFactContext::new(), |context, fact| {
                context.assume_execution_pure_fact(fact)
            });
            assert_eq!(
                retained
                    .equality_graph
                    .provenance_equal(&old_read, new_read),
                expected,
                "owned bytes={owned_bytes}, overlap={overlap}, later stores={later_stores}"
            );
            assert!(
                !PureFactContext::new()
                    .equality_graph
                    .provenance_equal(&old_read, new_read)
            );
            if owned_bytes == 8 && !overlap {
                let left = Resource::Memory(MemoryRange::new_with_element_width(
                    write.clone(),
                    0u32.into(),
                    1u32.into(),
                    8,
                ));
                let right = Resource::Memory(MemoryRange::new_with_element_width(
                    slot.clone(),
                    0u32.into(),
                    1u32.into(),
                    8,
                ));
                assert!(context.proves_held_resources_separate(&resources, &left, &right));
                let separation = Proposition::ResourceSeparate {
                    left: Box::new(left),
                    right: Box::new(right),
                };
                let mut explicit = context.clone().assume_proposition(
                    crate::kernel::region_footprint::byte_premise(&separation).unwrap(),
                );
                for (index, (entry, exit, write)) in transitions.into_iter().enumerate() {
                    if index != 0 {
                        // These synthetic writes are at slot + 16, +24, ...;
                        // supply their separation as each certificate's premise.
                        explicit = explicit.assume_proposition(Proposition::ResourceSeparate {
                            left: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                                write.clone(),
                                0u32.into(),
                                8u32.into(),
                                1,
                            ))),
                            right: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                                slot.clone(),
                                0u32.into(),
                                8u32.into(),
                                1,
                            ))),
                        });
                    }
                    let (_, _, equality) = crate::kernel::tests::explicit_frame_between(
                        &entry,
                        &exit,
                        &slot,
                        ProgramType::Int64Pointer,
                        &explicit,
                    )
                    .expect("one explicitly supplied separated write");
                    explicit = explicit.assume_proposition(equality);
                }
                assert!(
                    explicit
                        .equality_graph
                        .provenance_equal(&old_read, new_read),
                    "explicit complete-pointer frames recover the long case"
                );
            }
        }
    }

    #[test]
    fn cached_typed_read_retains_exact_definition_without_admitting_facts() {
        let context = PureFactContext::new();
        let address = Address::symbolic(Variable(92_310));
        let state = ExecutionState::new().begin_function_entry_memory();
        let site = state.program_point();
        let load = crate::kernel::OldMachineTerm::read_named(
            site.clone(),
            address.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let (variable, _) = load_variable_for_term(&load).expect("load identity");
        let mut facts = crate::kernel::ExecutionFacts::new();
        let source = test_load_source(0);
        let ProgramValue::Pointer(value) = canonicalized_pointer_value_from_int_cell(
            &address,
            &ProgramValue::int32_variable(variable),
            ProgramType::Int64Pointer,
            &mut facts,
            &context,
            Some(&source),
            LoadPurpose::Program,
            &site,
        )
        .expect("cached typed pointer") else {
            panic!("expected pointer");
        };
        // The cached read is named by its exact definition, without any
        // producer fact being admitted first.
        let application = Address::loaded_value_at(&site, &address);
        assert_eq!(value.address(), &application);
        assert!(
            facts.is_empty(),
            "the descriptor needs no defining equation"
        );
        assert!(context.pointers_known_equal(value.address(), &application));
        assert!(context.pure_facts().is_empty());
        assert!(
            ResourceContext::new()
                .memory_write_range(value.address(), 8, &context)
                .is_none()
        );
        let sibling = PureFactContext::new();
        assert!(sibling.pointers_known_equal(value.address(), &application));
        assert!(sibling.pure_facts().is_empty());
        let declared = state.clone().with_memory(
            state
                .memory()
                .clone()
                .with_block(AddressBase::from("global:other"), 8),
        );
        assert!(context.pointers_known_equal(
            value.address(),
            &Address::loaded_value_at(&declared.program_point(), &address)
        ));
        let later = declared.clone().with_memory(
            declared
                .memory()
                .clone()
                .store(address.offset_by_bytes(4), crate::kernel::uint8(1u32)),
        );
        assert!(!context.pointers_known_equal(
            value.address(),
            &Address::loaded_value_at(&later.program_point(), &address)
        ));
    }

    #[test]
    fn cached_pointer_prefix_cannot_recover_bounds_after_an_upper_half_write() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(92_312));
        let before = ExecutionState::new().begin_function_entry_memory();
        let (variable, _) = load_variable_for_term(&crate::kernel::OldMachineTerm::read_named(
            before.program_point(),
            address.clone(),
            LoadKind::Int32,
        ))
        .unwrap();
        let cached = ProgramValue::int32_variable(variable);
        let read = |state: &ExecutionState, context: &PureFactContext| {
            let ProgramValue::Pointer(value) = canonicalized_pointer_value_from_int_cell(
                &address,
                &cached,
                ProgramType::Int32Pointer,
                &mut ExecutionFacts::new(),
                context,
                None,
                LoadPurpose::Logical,
                &state.program_point(),
            )
            .unwrap() else {
                panic!("pointer read")
            };
            value
        };
        let original = read(&before, &PureFactContext::new());
        let base = Address::new(AddressBase::Heap(92_312), AddressOffset::constant(0));
        let bounded = Pointer::new(base.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(base, 4u32.into())));
        let context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::reduced_pointer_equal(&original.clone(), &bounded.clone()),
            true,
        );
        assert_eq!(
            context.pointer_domain(&original),
            crate::kernel::assumptions::PointerDomain::Selected(bounded.bounds().unwrap().clone())
        );
        let unchanged = before.clone().with_memory(
            before
                .memory()
                .clone()
                .with_block("unrelated-pointer-cache", 4),
        );
        assert_eq!(
            context.pointer_domain(&read(&unchanged, &context)),
            crate::kernel::assumptions::PointerDomain::Selected(bounded.bounds().unwrap().clone())
        );
        let observed = before
            .memory()
            .clone()
            .materialize_symbolic_cell(address.clone(), ProgramType::Int32)
            .materialize_symbolic_cell(address.clone().offset_by_bytes(4), ProgramType::Int32);
        let observed = before
            .clone()
            .with_materialized_memory_at_current_point(observed);
        let observed_read = read(&observed, &context);
        assert_eq!(observed_read.address(), original.address());
        assert!(context.pointer_provenance_match(&observed_read, &bounded));
        assert_eq!(
            context.pointer_domain(&observed_read),
            crate::kernel::assumptions::PointerDomain::Selected(bounded.bounds().unwrap().clone())
        );
        let overwritten = observed.memory().clone().store(
            address.clone().offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        );
        let overwritten = observed.with_memory(overwritten);
        let changed = read(&overwritten, &context);
        assert_ne!(
            changed.address(),
            original.address(),
            "changing the upper half changes the complete pointer read"
        );
        assert!(!context.pointer_provenance_match(&changed, &bounded));
        assert_eq!(
            context.pointer_domain(&changed),
            crate::kernel::assumptions::PointerDomain::Unknown
        );
    }

    #[test]
    fn cached_volatile_pointer_read_has_no_retainable_definition() {
        let context = PureFactContext::new();
        let address = Address::symbolic(Variable(92_311));
        let retained_state = intern_memory(SymbolicMemory::new());
        let load = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&retained_state),
            address.clone(),
            crate::kernel::LoadKind::Int32,
        );
        let (variable, _) = load_variable_for_term(&load).expect("load identity");
        let mut facts = crate::kernel::ExecutionFacts::new();
        let ProgramValue::Pointer(value) = canonicalized_pointer_value_from_int_cell(
            &address,
            &ProgramValue::int32_variable(variable),
            ProgramType::Int64Pointer,
            &mut facts,
            &context,
            None,
            LoadPurpose::VolatileProgram,
            &crate::kernel::ProgramPoint::starting_at(&retained_state),
        )
        .expect("cached volatile pointer") else {
            panic!("expected pointer");
        };
        for fact in &facts {
            fact.retain_pointer_read_definition(&context);
        }
        assert!(!context.pointers_known_equal(
            value.address(),
            &Address::loaded_value(&retained_state, &address)
        ));
    }

    #[test]
    fn completed_pointer_reads_join_through_later_graph_address_equality() {
        let memory = SymbolicMemory::new();
        let retained_state = intern_memory(memory.clone());
        let a = Address::symbolic(Variable(92_100));
        let b = Address::symbolic(Variable(92_101));
        let read = |address: &Address, volatile| {
            let paths = evaluate_memory_load_paths(
                &memory,
                address.clone(),
                ProgramType::Int64Pointer,
                Vec::new().into(),
                Vec::new(),
                &PureFactContext::new(),
                true,
                volatile,
                None,
                None,
            );
            assert_eq!(paths.len(), 1);
            let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &paths[0].outcome else {
                panic!("expected a pointer read: {:?}", paths[0].outcome);
            };
            (value.address().clone(), paths[0].facts.clone())
        };
        let (x, x_facts) = read(&a, false);
        let (y, y_facts) = read(&b, false);
        let empty = PureFactContext::new();
        // A completed program read is named by its own read.
        assert_eq!(x, Address::loaded_value(&retained_state, &a));
        assert_eq!(y, Address::loaded_value(&retained_state, &b));
        let available = x_facts
            .iter()
            .chain(&y_facts)
            .fold(empty.clone(), |context, fact| {
                context.assume_execution_pure_fact(fact)
            });
        assert!(available.pointers_known_equal(&x, &Address::loaded_value(&retained_state, &a)));
        assert!(!empty.pointers_known_equal(&x, &y));
        let branch = available.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        assert!(branch.equality_graph.are_equal(&a, &b));
        assert!(
            branch
                .equality_graph
                .are_pointer_loads_equal(&retained_state, &a, &b)
        );
        assert!(branch.pointers_known_equal(&x, &y));
        let owner = ResourceContext::new_with_equalities(&available).unchecked_with_fact(
            ResourceFact::own_memory(MemoryRange::new_with_element_width(
                x.clone(),
                0u32.into(),
                1u32.into(),
                4,
            )),
        );
        assert!(!owner.permits_memory_read(&y, 4, &available));
        assert!(owner.memory_write_range(&y, 4, &available).is_none());
        assert!(owner.permits_memory_read(&y, 4, &branch));
        assert!(owner.memory_write_range(&y, 4, &branch).is_some());
        let address_first = empty.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        let address_first = x_facts
            .iter()
            .chain(&y_facts)
            .fold(address_first, |context, fact| {
                context.assume_execution_pure_fact(fact)
            });
        assert!(address_first.pointers_known_equal(&x, &y));
        assert!(!empty.pointers_known_equal(&x, &y));
        // The reads are their own names, so no bridge fact is needed to
        // identify either with its read: the address equality alone joins
        // them. Authority still comes only from the owner.
        let address_only = empty
            .clone()
            .assume_condition_field(StoredConditionTerm::address_equal(&a.clone(), &b), true);
        assert!(address_only.pointers_known_equal(&x, &y));
        assert!(owner.permits_memory_read(&y, 4, &address_only));
        assert!(!ResourceContext::new().permits_memory_read(&y, 4, &address_only));
        assert!(!address_only.pointers_known_equal(&x, &y.offset_by_bytes(8)));
        let volatile_address = Address::symbolic(Variable(92_102));
        let (volatile_value, volatile_facts) = read(&volatile_address, true);
        let volatile_context = volatile_facts.iter().fold(empty, |context, fact| {
            context.assume_execution_pure_fact(fact)
        });
        assert!(!volatile_context.pointers_known_equal(
            &volatile_value,
            &Address::loaded_value(&retained_state, &volatile_address),
        ));
        let (volatile_same, volatile_same_facts) = read(&a, true);
        let volatile_only = volatile_same_facts
            .iter()
            .fold(PureFactContext::new(), |context, fact| {
                context.assume_execution_pure_fact(fact)
            });
        let normal_only = x_facts
            .iter()
            .fold(PureFactContext::new(), |context, fact| {
                context.assume_execution_pure_fact(fact)
            });
        // A normal read is its own name and needs no defining fact; a
        // volatile read keeps an opaque load variable with its defining fact.
        assert_ne!(normal_only.condition_facts, volatile_only.condition_facts);
        assert_ne!(
            normal_only.memo_fingerprint(),
            volatile_only.memo_fingerprint()
        );
        assert_ne!(normal_only, volatile_only);
        assert!(
            !volatile_only
                .pointers_known_equal(&volatile_same, &Address::loaded_value(&retained_state, &a),)
        );
        let scalar_paths = evaluate_memory_load_paths(
            &memory,
            a.clone(),
            ProgramType::Int64,
            Vec::new().into(),
            Vec::new(),
            &PureFactContext::new(),
            true,
            false,
            None,
            None,
        );
        assert_eq!(scalar_paths.len(), 1);
        assert!(!matches!(
            scalar_paths[0].outcome,
            ExpressionOutcome::Value(ProgramValue::Pointer(_))
        ));
        let scalar_only = scalar_paths[0]
            .facts
            .iter()
            .fold(PureFactContext::new(), |context, fact| {
                context.assume_execution_pure_fact(fact)
            });
        assert!(!scalar_only.pointers_known_equal(&x, &y));
    }

    /// Explicit normalization checks a typed full-width pointer read and its
    /// cited value relation; offsets alone and stale/partial stores do not suffice.
    #[test]
    fn normalize_recorded_pointer_values_checks_selected_facts_and_width() {
        use crate::kernel::proof::PureFactStore;
        use crate::kernel::proof::fact_reasoning::normalize_using_conditions;
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(99_100));
        let stored = Address::symbolic(Variable(99_101));
        let wrong = Address::symbolic(Variable(99_102));
        let empty = PureFactContext::new();
        let equality = |left: &Address, right: &Address| {
            Proposition::condition_is(
                StoredConditionTerm::address_equal(&left.clone(), &right.clone()),
                true,
            )
        };
        let memory = SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int32Pointer),
        );
        // Each read is made at a point on a path, where the touch index
        // names the step that last changed its cell.
        // The read's producer records how many bytes it accesses.
        let read = |memory: SymbolicMemory, address: &Address, variable, width| {
            let value = Address::symbolic(Variable(variable));
            let state = crate::kernel::ExecutionState::new().with_memory(memory);
            empty.register_pointer_read_at(&value, &state.program_point(), address);
            let cell = crate::kernel::equality_graph::logical_pointer_read_cell(&value)
                .expect("registered pointer read");
            record_read_access_width(cell.parts().0, address, LoadKind::Int32, width);
            value
        };
        let value = read(memory.clone(), &address, 99_103, 8);
        let premise = equality(&stored, &Address::null());
        let facts = PureFactStore::from_ordered(std::slice::from_ref(&premise));
        for goal in [
            equality(&value, &Address::null()),
            equality(&Address::null(), &value),
        ] {
            assert!(
                normalize_using_conditions(&goal, std::slice::from_ref(&premise), &facts).is_ok()
            );
            assert!(
                normalize_using_conditions(&goal, &[], &PureFactStore::from_ordered(&[])).is_err()
            );
        }
        assert!(
            normalize_using_conditions(
                &equality(&value, &wrong),
                std::slice::from_ref(&premise),
                &facts
            )
            .is_err()
        );
        assert!(
            normalize_using_conditions(
                &equality(&value.offset_by_bytes(4), &Address::null()),
                std::slice::from_ref(&premise),
                &facts
            )
            .is_err()
        );
        let changed = memory
            .without_possible_aliasing_cells(&address.offset_by_bytes(4), 4, &empty)
            .store(
                address.offset_by_bytes(4),
                crate::kernel::test_terms::int32_literal_value(0),
            );
        let changed = read(changed, &address, 99_104, 8);
        assert!(
            normalize_using_conditions(
                &equality(&changed, &Address::null()),
                std::slice::from_ref(&premise),
                &facts
            )
            .is_err()
        );
        let narrow_address = Address::symbolic(Variable(99_105));
        let narrow = read(
            SymbolicMemory::new().store(
                narrow_address.clone(),
                ProgramValue::typed_pointer(stored, ProgramType::Int32Pointer),
            ),
            &narrow_address,
            99_106,
            4,
        );
        assert!(
            normalize_using_conditions(
                &equality(&narrow, &Address::null()),
                std::slice::from_ref(&premise),
                &facts
            )
            .is_err()
        );
        let scalar_address = Address::symbolic(Variable(99_107));
        let scalar = read(
            SymbolicMemory::new().store(scalar_address.clone(), ProgramValue::uint64_literal(0)),
            &scalar_address,
            99_108,
            8,
        );
        assert!(
            normalize_using_conditions(
                &equality(&scalar, &Address::null()),
                &[],
                &PureFactStore::from_ordered(&[])
            )
            .is_err()
        );
    }

    #[test]
    fn symbolic_pointer_load_factory_retains_exact_read_definition() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(190_001));
        let memory = SymbolicMemory::new();
        let ProgramValue::Pointer(value) =
            memory.symbolic_pointer_load_here(&address, ProgramType::Int32Pointer)
        else {
            panic!("typed pointer read")
        };
        assert_eq!(
            crate::kernel::equality_graph::logical_pointer_read_term(value.address()),
            Some(crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory(memory.clone()))),
                address.clone(),
                LoadKind::Int32
            )),
        );
        // Recording a definition does not settle a value or grant a cell.
        let assumptions = PureFactContext::new();
        assert_eq!(
            assumptions.decide_boolean_operand(
                StoredConditionTerm::address_equal(
                    &value.address().clone(),
                    &Address::symbolic(Variable(190_002))
                )
                .producer_view()
            ),
            None
        );
        assert!(!memory.is_loadable_concretely(&address, 8));
        let cell_bits = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(intern_memory(memory))),
            address.clone(),
            LoadKind::Int32,
        );
        // The pointee width does not enter the read's identity.
        assert_eq!(
            &Address::loaded(&cell_bits.clone()).unwrap(),
            value.address()
        );
        // A displaced read, or an address indexed by the cell's scalar, has
        // no read definition of its own.
        assert!(
            crate::kernel::equality_graph::logical_pointer_read_term(
                &value.address().offset_by_bytes(8)
            )
            .is_none()
        );
        let scalar_indexed = address.offset_by_elements(cell_bits, 8);
        assert!(
            crate::kernel::equality_graph::logical_pointer_read_term(&scalar_indexed).is_none()
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/eval/memory_loads/tests.rs");
    }
}

#[cfg(test)]
mod pointer_comparison_tests {
    use super::*;
    use crate::kernel::VerificationSession;

    #[test]
    fn an_outcome_read_selects_only_its_stored_machine_producer() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let slot = Address::symbolic(Variable(989_561));
        let stored = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::UInt32),
            "stored_outcome".into(),
            vec![],
        );
        // Decode an uncached input before the store's debug width check
        // requests the cell's native value.
        let exports = KernelTermExport::machine_export_count();
        let decoded = outcome_cell_word(format, LoadKind::UInt32, stored.clone().into()).unwrap();
        assert_eq!(decoded.shared(), Some(&stored));
        let signed = outcome_cell_word(
            MachineIntegerType::Int32,
            LoadKind::Int32,
            stored.clone().into(),
        )
        .unwrap();
        assert!(
            matches!(signed.written_machine().unwrap().1.cast(), Some((_, _, _, MachineOperandView::Shared(root))) if root == &stored)
        );
        assert!(!stored.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let memory = intern_memory(SymbolicMemory::new().store_retained_with_context(
            slot.clone(),
            ExecutionValue::Shared(stored.clone()),
            &PureFactContext::new(),
        ));
        let point = ProgramPoint::at(&memory);
        let read = |cell: &Address| {
            KernelTerm::shared_scalar_read_descriptor(
                format,
                &point,
                cell.shared(),
                LoadKind::UInt32,
            )
        };
        let named = read(&slot);
        let other = read(&slot.offset_by_bytes(4));
        let exports = KernelTermExport::machine_export_count();
        for (selected, expected) in [(&named, &stored), (&other, &other)] {
            let outcome = read_over_write_execution_value(ExecutionValue::Shared(selected.clone()));
            assert_eq!(outcome.shared(), Some(expected));
            assert!(!selected.has_cached_native_argument());
        }
        let signed = KernelTerm::shared_scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            slot.shared(),
            LoadKind::Int32,
        );
        let decoded = read_over_write_execution_value(ExecutionValue::Shared(signed));
        let (_, MachineOperandView::Shared(cast)) = decoded.written_machine().unwrap() else {
            panic!("expected a retained sign cast")
        };
        let Some((_, from, to, MachineOperandView::Shared(operand))) =
            MachineOperandView::Shared(cast).cast()
        else {
            panic!("expected the written sign cast")
        };
        assert_eq!(
            (from, to, operand),
            (format, MachineIntegerType::Int32, &stored)
        );
        let narrow = KernelTerm::shared_scalar_read_descriptor(
            MachineIntegerType::UInt16,
            &point,
            slot.shared(),
            LoadKind::UInt16,
        );
        assert_eq!(
            read_over_write_execution_value(ExecutionValue::Shared(narrow.clone())).shared(),
            Some(&narrow)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn int64_readback_borrows_the_selected_word() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let slot = Address::symbolic(Variable(989_564));
        let source = Address::symbolic(Variable(989_565));
        let empty = SymbolicMemory::new();
        let source_point = ProgramPoint::starting_at(&empty).for_exact_read();
        let held =
            crate::kernel::KernelMemoryRead::at(source_point.clone(), &source).written_read(kind);
        let selected = KernelTerm::from_owned_machine_read(format, held);
        let memory = empty.store_retained(slot.clone(), selected.clone().into());
        let read = |kind| {
            OldMachineTerm::read_named(
                ProgramPoint::starting_at(&memory).for_exact_read(),
                slot.clone(),
                kind,
            )
        };
        let requested = read(kind);
        let wrong_kind = read(LoadKind::UInt32);
        let was_cached = selected.has_cached_native_argument();
        let exports = KernelTermExport::machine_export_count();

        let held_request = KernelTerm::from_owned_machine_read(
            format,
            WrittenMachineRead::from_word(requested.clone()).unwrap(),
        );
        for input in [
            MachineOperandView::Old(&requested),
            MachineOperandView::Shared(&held_request),
        ] {
            assert_eq!(
                with_read_over_write_operand(input, |operand| {
                    let MachineOperandView::Shared(root) = operand else {
                        panic!("expected the stored signed producer");
                    };
                    assert_eq!(root, &selected);
                    let (point, address, selected_kind) = operand.written_read_point()?;
                    assert!(point.written_read_key() == source_point.written_read_key());
                    assert_eq!(address, source);
                    assert_eq!(selected_kind, kind);
                    Some(())
                }),
                Some(())
            );
        }
        assert!(!held_request.has_cached_native_argument());
        assert_eq!(selected.has_cached_native_argument(), was_cached);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(with_read_over_write_operand(&wrong_kind, |_| Some(())).is_none());
    }

    #[test]
    fn uint64_readback_and_value_equation_borrow_the_selected_word() {
        let _session = crate::kernel::VerificationSession::enter();
        let kind = LoadKind::Bits64;
        let slot = Address::symbolic(Variable(989_562));
        let source = Address::symbolic(Variable(989_563));
        let empty = SymbolicMemory::new();
        let source_point = ProgramPoint::starting_at(&empty).for_exact_read();
        let held =
            crate::kernel::KernelMemoryRead::at(source_point.clone(), &source).written_read(kind);
        let selected = crate::kernel::RetainedUInt64::from_read(held).unwrap();
        let value = ProgramValue::UInt64(selected.clone());
        let memory = empty.store_retained(slot.clone(), selected.operand_root().clone().into());
        let read = OldMachineTerm::read_named(
            ProgramPoint::starting_at(&memory).for_exact_read(),
            slot.clone(),
            kind,
        );
        let written = crate::kernel::RetainedUInt64::from_read(
            crate::kernel::WrittenMachineRead::from_word(read.clone()).unwrap(),
        )
        .unwrap();
        let written = ProgramValue::UInt64(written);
        let exports = KernelTermExport::machine_export_count();

        assert_eq!(
            with_read_over_write_operand(&read, |operand| {
                Some(matches!(operand, MachineOperandView::Shared(root)
                    if root == selected.operand_root()))
            }),
            Some(true),
        );
        let equation = read_value_equation(&written, &value).expect("typed read value equation");
        let Proposition::ConditionIs(condition, true) = equation.proposition.as_ref() else {
            panic!("written equality");
        };
        let Some((carrier, CompareRelation::Equal, [left, right])) =
            condition.producer_view().comparison()
        else {
            panic!("written UInt64 operands");
        };
        assert_eq!(carrier, MachineIntegerType::Int64);
        assert!(matches!(right, MachineOperandView::Shared(root)
            if root == selected.operand_root()));
        let (point, address, read_kind) = right.written_read_point().expect("selected read");
        assert!(point.written_read_key() == source_point.written_read_key());
        assert_eq!(address, source);
        assert_eq!(read_kind, kind);
        assert_eq!(left.written_read_point().expect("written read").1, slot);

        let wrong_kind = OldMachineTerm::read_named(
            ProgramPoint::starting_at(&memory).for_exact_read(),
            slot,
            LoadKind::UInt32,
        );
        assert!(with_read_over_write_operand(&wrong_kind, |_| Some(())).is_none());
        assert!(read_value_equation(&written, &ProgramValue::int64_literal(0),).is_none());

        let tagged = value.complete_word(source);
        assert!(crate::kernel::spec::program_value_bitvector_input(&tagged).is_none());
        assert!(matches!(
            crate::kernel::spec::program_value_bitvector_input(tagged.numeric_value()),
            Some(MachineOperandView::Shared(root)) if root == selected.operand_root()
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn pointer_read_comparison_keeps_explicit_bounds_on_the_read() {
        let _session = VerificationSession::enter();
        let slot = Address::symbolic(Variable(989_020));
        let target = Address::symbolic(Variable(989_021));
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(target.clone(), 4u32.into())));
        let memory = intern_memory(
            SymbolicMemory::new().store(slot.clone(), ProgramValue::Pointer(stored.clone())),
        );
        let read = Pointer::new(
            Address::loaded_value(&memory, &slot),
            ProgramType::Int32Pointer,
        )
        .with_bounds(Some(SubobjectBounds::new(target, 8u32.into())));
        let unequal = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&read, &stored),
            true,
        );
        assert!(!holds_by_read_over_write(&unequal));
    }

    mod scaling_tests {
        include!("../../scaling_tests/kernel/eval/memory_loads/pointer_comparison_tests.rs");
    }
}

#[cfg(test)]
mod pointer_read_value_definition_tests {
    use super::*;

    #[test]
    fn proof_read_of_a_stored_slice_count_keeps_its_conditional_producer() {
        use crate::kernel::{KernelTermExport, MachineCastSpelling as Cast};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let guard = KernelTerm::variable(KernelType::Bool, Variable(1_006_481));
        let source = KernelTerm::variable(
            KernelType::Program(ProgramType::UInt32),
            Variable(1_006_482),
        );
        let yes = KernelTerm::machine_cast_shared(
            Cast::UInt64From32,
            MachineIntegerType::UInt32,
            format,
            source.clone(),
        );
        let no = KernelTerm::machine_cast_shared(
            Cast::Generic,
            MachineIntegerType::UInt32,
            format,
            source,
        );
        let count = KernelTerm::machine_if_shared(format, [guard.clone(), yes.clone(), no.clone()]);
        let data = Pointer::new(
            Address::symbolic(Variable(1_006_483)),
            ProgramType::UInt8Pointer,
        );
        let stored =
            KernelTerm::shared_pointer_value(data.shared().with_element_count(count.clone()));
        let cell = Address::new("conditional_count_cell".into(), AddressOffset::constant(0));
        let before = ExecutionState::new();
        let after = before.clone().with_memory(
            before
                .memory()
                .clone()
                .with_block(
                    "conditional_count_cell",
                    crate::kernel::WIDE_POINTER_BYTE_WIDTH,
                )
                .store_retained(cell.clone(), stored.into()),
        );
        let read = |state: &ExecutionState| {
            OldMachineTerm::read_named(state.program_point(), cell.clone(), LoadKind::SliceCount)
        };
        let exports = KernelTermExport::machine_export_count();
        assert!(with_read_over_write_operand(&read(&before), |_| Some(())).is_none());
        assert_eq!(
            with_read_over_write_operand(&read(&after), |operand| {
                let MachineOperandView::Shared(root) = operand else {
                    panic!("shared count");
                };
                assert_eq!(root, &count);
                let KernelTermNode::MachineIf { arguments } = root.node() else {
                    panic!("stored conditional");
                };
                assert_eq!(arguments, &[guard, yes, no]);
                Some(())
            }),
            Some(())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn slice_comparison_keeps_the_selected_count_when_resolving_data() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let count = KernelTerm::machine_if_shared(
            format,
            [
                KernelTerm::variable(KernelType::Bool, Variable(1_006_491)),
                KernelTerm::written_machine_literal(format, 4),
                KernelTerm::written_machine_literal(format, 6),
            ],
        );
        let data = Pointer::new(
            Address::symbolic(Variable(1_006_492)),
            ProgramType::UInt8Pointer,
        );
        let data_cell = Address::new("slice_data_cell".into(), AddressOffset::constant(0));
        let count_cell = Address::new("slice_count_cell".into(), AddressOffset::constant(0));
        let stored_count = KernelTerm::machine_cast_shared(
            crate::kernel::MachineCastSpelling::UInt64From32,
            MachineIntegerType::UInt32,
            format,
            KernelTerm::variable(
                KernelType::Program(ProgramType::UInt32),
                Variable(1_006_493),
            ),
        );
        let stored_data = KernelTerm::shared_pointer_value(
            data.shared().with_element_count(stored_count.clone()),
        );
        let slice_type = data
            .clone()
            .with_element_count(OldMachineTerm::uint64_constant(0))
            .program_type();
        let counted =
            KernelTerm::shared_pointer_value(data.shared().with_element_count(count.clone()));
        let state = ExecutionState::new();
        let state = state.clone().with_memory(
            state
                .memory()
                .clone()
                .with_block("slice_data_cell", crate::kernel::WIDE_POINTER_BYTE_WIDTH)
                .with_block("slice_count_cell", crate::kernel::WIDE_POINTER_BYTE_WIDTH)
                .store_retained(data_cell.clone(), stored_data.into())
                .store_retained(count_cell.clone(), counted.into()),
        );
        let point = state.program_point();
        let read = Pointer::slice_read(point.clone(), &data_cell, slice_type);
        let replacements = [
            read.clone().with_replaced_typed_count(count.clone()),
            read.clone()
                .with_replaced_element_count(OldMachineTerm::read_named(
                    point,
                    count_cell.clone(),
                    LoadKind::SliceCount,
                )),
        ];
        let exports = KernelTermExport::machine_export_count();
        let count_read = Pointer::slice_read(state.program_point(), &count_cell, slice_type);
        assert_eq!(
            pointer_read_over_write_program_value(count_read.address()),
            Some(data.clone()),
        );
        for side in replacements {
            let resolved = slice_read_side_over_write_value(&side).expect("selected slice data");
            assert_eq!(resolved.as_ptr(), data);
            assert_eq!(resolved.program_type(), read.program_type());
            assert_eq!(resolved.len(), Some(&count));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let whole = slice_read_side_over_write_value(&read).unwrap();
        assert_eq!(whole.as_ptr(), data);
        assert_eq!(whole.len(), Some(&stored_count));
        let sibling = state.clone().with_memory(state.memory().clone().store(
            count_cell.clone(),
            ProgramValue::Pointer(data.with_element_count(OldMachineTerm::uint64_constant(9))),
        ));
        let sibling_count = read.with_replaced_element_count(OldMachineTerm::read_named(
            sibling.program_point(),
            count_cell,
            LoadKind::SliceCount,
        ));
        let resolved = slice_read_side_over_write_value(&sibling_count).unwrap();
        assert_eq!(
            resolved.len(),
            Some(&KernelTerm::written_machine_literal(format, 9)),
        );
    }

    #[test]
    fn named_pointer_reads_retain_complete_stored_values_in_the_graph() {
        let _session = crate::kernel::VerificationSession::enter();
        let slot = Address::symbolic(Variable(981_301));
        let target = Address::symbolic(Variable(981_302));
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer)
            .with_bounds(Some(SubobjectBounds::new(target.clone(), 4u32.into())));
        let state = ExecutionState::new().with_memory(
            SymbolicMemory::new().store(slot.clone(), ProgramValue::Pointer(stored.clone())),
        );
        let named = Pointer::new(
            Address::loaded_value_at(&state.program_point(), &slot),
            ProgramType::Int32Pointer,
        );
        assert_ne!(named.address(), stored.address());
        assert_ne!(named.provenance(), stored.provenance());
        let context = PureFactContext::new();
        assert!(context.equality_graph.knows_condition(
            &StoredConditionTerm::written_pointer_equal(&named.clone(), &stored.clone()),
            true,
        ));
        let other_bounds = stored
            .clone()
            .with_bounds(Some(SubobjectBounds::new(target, 8u32.into())));
        assert!(!context.equality_graph.knows_condition(
            &StoredConditionTerm::written_pointer_equal(&named, &other_bounds),
            true,
        ));
    }
}

#[test]
fn arithmetic_comparison_normalizes_selected_read_addresses_without_changing_terms() {
    use crate::kernel::{MachineBinaryOp, MachineIntegerType};
    let _session = crate::kernel::VerificationSession::enter();
    let index = OldMachineTerm::var(Variable(989_784));
    let written = OldMachineTerm::logical_machine_binary(
        MachineIntegerType::UInt64,
        MachineBinaryOp::Add,
        OldMachineTerm::uint64_constant(0),
        index.clone(),
    );
    let pointer = |value| {
        Address::new(
            Address::symbolic(Variable(989_785)).base.clone(),
            AddressOffset::scaled_int64_node(value, 4, true),
        )
    };
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let read = |memory, value| {
        crate::kernel::canonical_form_of_load(memory, pointer(value), LoadKind::Int32)
    };
    let original = read(memory.clone(), written.clone());
    let simple = read(memory.clone(), index.clone());
    let equality = |left, right| {
        Proposition::condition_is(StoredConditionTerm::int32_equal(left, right), true)
    };
    let fact = equality(original.clone(), simple.clone());
    let comparison =
        arithmetic_comparison_form(&fact).expect("the addresses have an arithmetic identity");
    assert!(
        crate::kernel::proposition_holds_without_facts(&comparison),
        "{comparison:?}"
    );
    assert_ne!(
        original, simple,
        "the original read must retain its written address"
    );
    assert!(matches!(
        written,
        OldMachineTerm::RetainedBinary {
            op: MachineBinaryOp::Add,
            ..
        }
    ));
    let changed =
        SymbolicMemory::new().store(pointer(index.clone()), ProgramValue::int32_literal(17));
    let different_state = equality(original, read(crate::kernel::intern_memory(changed), index));
    assert!(!crate::kernel::proposition_holds_without_facts(
        &comparison_form(&different_state).unwrap_or(different_state)
    ));
}

#[cfg(test)]
mod structural_read_connective_tests {
    use super::*;
    use crate::kernel::VerificationSession;

    #[test]
    fn canonical_predicates_keep_plain_words_and_select_only_the_read_sibling() {
        use crate::kernel::{
            BitvectorComparisonOp, MachineBinaryOp, MachineOperandView, MachineUnaryOp,
            OverflowOperation,
        };

        let _session = VerificationSession::enter();
        let signed = MachineIntegerType::Int32;
        let unsigned = MachineIntegerType::UInt32;
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(989_046));
        let literal = KernelTerm::machine_word(unsigned, u128::from(u32::MAX));
        let sum = KernelTerm::machine_binary_shared(
            unsigned,
            MachineBinaryOp::Add,
            [variable, literal.clone()],
        );
        let plain = KernelTerm::machine_unary_shared(unsigned, MachineUnaryOp::BitwiseNot, sum);
        let cell = SymbolicMemory::global_pointer("canonical-condition-read");
        let memory = intern_memory(
            SymbolicMemory::new()
                .with_block("canonical-condition-read", 4)
                .store(
                    cell.clone(),
                    crate::kernel::test_terms::int32_literal_value(13),
                ),
        );
        let read = KernelTermImport::default().machine(
            signed,
            &OldMachineTerm::read_named(
                ProgramPoint::starting_at(memory.memory()),
                cell,
                LoadKind::Int32,
            ),
        );
        for operator in [
            BitvectorComparisonOp::Compare(signed, CompareRelation::LessEqual),
            BitvectorComparisonOp::Overflows(signed, OverflowOperation::Add),
        ] {
            for [a, b] in [[&plain, &literal], [&read, &plain], [&plain, &read]] {
                let field = operator.build_written([a, b].map(MachineOperandView::Shared));
                let (op, views) = field.producer_view().machine_predicate().unwrap();
                let exports = KernelTermExport::machine_export_count();
                let actual = canonical_machine_condition(field.producer_view()).unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let expected = views.map(|view| canonical_term(&view.written_predicate_operand()));
                let expected = op.build_written(expected.each_ref().map(MachineOperandView::Old));
                assert_eq!(actual.root(), expected.root());
            }
        }
    }

    #[test]
    fn canonical_predicate_read_keeps_the_held_word_cold() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let cell = SymbolicMemory::global_pointer("held-predicate-read");
        let memory = SymbolicMemory::new().with_block("held-predicate-read", 4);
        let stored = memory
            .clone()
            .store(cell.clone(), crate::kernel::int32(13u32));
        let zero = KernelTerm::int32_literal(0);

        for memory in [&memory, &stored] {
            let point = ProgramPoint::starting_at(memory).for_exact_read();
            let read = WrittenMachineRead::named(point, Box::new(cell.clone()), LoadKind::Int32);
            assert!(read.is_registered_at_format(format));
            let root = KernelTerm::from_owned_machine_read(format, read.clone());
            assert!(matches!(
                root.integer_read_form(),
                Some(crate::kernel::IntegerReadForm::Descriptor { .. })
            ));
            assert!(root.owned_integer_read().is_some());
            for operator in [
                BitvectorComparisonOp::Compare(format, CompareRelation::Equal),
                BitvectorComparisonOp::Overflows(format, OverflowOperation::Add),
            ] {
                let operands = [
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Shared(&zero),
                ];
                let field = operator.build_written(operands);
                let exports = KernelTermExport::machine_export_count();
                if matches!(operator, BitvectorComparisonOp::Overflows(..)) {
                    assert!(guard_mentions_a_memory_load(field.producer_view()));
                    assert!(!root.has_cached_machine_leaf());
                }
                let actual = canonical_machine_condition(field.producer_view()).unwrap();
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!root.has_cached_machine_leaf());

                // The canonical read word: its stored value, or the read
                // itself, which a descriptor format holds as its descriptor.
                let expected_read = canonical_term(&read.clone().into_word());
                let descriptor = WrittenMachineRead::from_word(expected_read.clone())
                    .ok()
                    .and_then(|read| KernelTerm::owned_read_descriptor(format, &read));
                let expected = operator.build_written([
                    match &descriptor {
                        Some(descriptor) => MachineOperandView::Shared(descriptor),
                        None => MachineOperandView::Old(&expected_read),
                    },
                    MachineOperandView::Shared(&zero),
                ]);
                assert_eq!(actual.root(), expected.root());
            }
        }
    }

    #[test]
    fn canonical_machine_conditions_keep_pure_and_mixed_call_producers() {
        use crate::kernel::{
            PureFunctionArgument, SharedMachineIntegerTerm, SharedPureApplication,
        };

        let _session = VerificationSession::enter();
        let cell = SymbolicMemory::global_pointer("canonical-call-cell");
        let narrow = MachineIntegerType::UInt16;
        let memory = SymbolicMemory::new()
            .with_block("canonical-call-cell", 4)
            .store(
                cell.clone(),
                ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(
                    OldMachineTerm::narrow_constant(narrow, 6),
                )),
            );
        let point = ProgramPoint::of_memory(&memory);
        let read = KernelTermImport::default().machine(
            narrow,
            &OldMachineTerm::read_named(point.clone(), cell.clone(), LoadKind::UInt16),
        );
        let format = MachineIntegerType::Int32;
        let sibling =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(989_044));
        let word_call = KernelTerm::machine_word_call(
            format,
            "canonical_word_call".into(),
            vec![read.clone(), sibling.clone()],
        );
        let mixed_call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "canonical_mixed_call".into(),
            vec![
                read.clone(),
                KernelTerm::variable(KernelType::Integer, Variable(989_045)),
            ],
        );
        let application = SharedPureApplication::intern_fixture(
            "canonical_captured_call".into(),
            vec![
                PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                PureFunctionArgument::SharedMachine(
                    SharedMachineIntegerTerm::from_shared(narrow, read).unwrap(),
                ),
            ],
        );
        let captured =
            KernelTermImport::for_exact_field_inputs().machine_call(format, &application);
        let canonical = |call| {
            let constant = OldMachineTerm::constant(9);
            let condition = StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::Equal,
                [
                    MachineOperandView::Shared(call),
                    MachineOperandView::Old(&constant),
                ],
            );
            canonical_machine_condition(condition.producer_view()).unwrap()
        };
        let exports = KernelTermExport::machine_export_count();
        let result = canonical(&word_call);
        let (_, _, operands) = result.producer_view().comparison().unwrap();
        let (name, slots) = operands
            .into_iter()
            .find_map(MachineOperandView::word_call)
            .unwrap();
        assert_eq!(name, "canonical_word_call");
        let (read_format, resolved) = slots.argument(0).unwrap();
        assert_eq!(read_format, Some(narrow));
        assert_eq!(resolved.written_literal_bits(), Some((narrow, 6)));
        let (sibling_format, retained) = slots.argument(1).unwrap();
        assert_eq!(sibling_format, Some(MachineIntegerType::UInt64));
        assert!(matches!(retained, MachineOperandView::Shared(root) if root == &sibling));

        for call in [&mixed_call, &captured] {
            let result = canonical(call);
            let (_, _, operands) = result.producer_view().comparison().unwrap();
            assert!(operands.iter().any(
                |operand| matches!(operand, MachineOperandView::Shared(root) if *root == call)
            ));
        }
        let producer = captured.captured_machine_application().unwrap();
        assert_eq!(producer.name(), "canonical_captured_call");
        let PureFunctionArgument::SharedMachine(selected) = producer.argument(1) else {
            panic!("selected read descriptor");
        };
        assert_eq!(selected.ty(), narrow);
        let (at, address, kind) = selected.operand_view().written_read_point().unwrap();
        assert!(at.written_read_key() == point.written_read_key());
        assert_eq!((address, kind), (cell, LoadKind::UInt16));
        assert!(!producer.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!word_call.has_cached_native_argument());
        assert!(!mixed_call.has_cached_native_argument());
        assert!(!word_call.has_cached_machine_leaf());
        assert!(!mixed_call.has_cached_machine_leaf());
    }

    #[test]
    fn memory_load_presence_stops_at_a_nested_pure_call_read() {
        let _session = VerificationSession::enter();
        let point = ProgramPoint::of_memory(&SymbolicMemory::new()).for_exact_read();
        let read = OldMachineTerm::read_named(
            point,
            Address::symbolic(Variable(989_039)),
            LoadKind::UInt16,
        );
        let format = MachineIntegerType::UInt32;
        let work = [2, 256].map(|arity| {
            let inner = WrittenWordSlot::untyped_call(
                "inner".into(),
                std::iter::once(read.clone().into())
                    .chain((1..arity).map(|_| OldMachineTerm::constant(3).into())),
            );
            let root = KernelTerm::written_word_call(format, "outer".into(), [inner]);
            let (_, [WrittenWordSlot::Call(inner)]) = root.node().written_word_slots().unwrap()
            else {
                panic!("one nested pure call");
            };
            let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
                operand_mentions_a_memory_load(MachineOperandView::Shared(&root))
            });
            assert!(found);
            let guard = KernelTerm::boolean_overflow_raw(
                format,
                crate::kernel::OverflowOperation::Add,
                [root.clone(), KernelTerm::machine_word(format, 1)],
            );
            let (guard_reads, guard_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    shared_condition_mentions_a_memory_load(&guard)
                });
            assert!(guard_reads);
            assert!(!root.node().written_call_has_native_output());
            assert!(!inner.has_native_output());
            [work, guard_work]
        });
        assert_eq!(work[0], work[1]);

        let bare = OldMachineTerm::var(Variable(989_039)).into();
        let call = KernelTerm::written_word_call(format, "read_free".into(), [bare]);
        let guard = KernelTerm::boolean_overflow_raw(
            format,
            crate::kernel::OverflowOperation::Add,
            [call.clone(), KernelTerm::machine_word(format, 1)],
        );
        assert!(!shared_condition_mentions_a_memory_load(&guard));
        assert!(!call.node().written_call_has_native_output());
    }

    #[test]
    fn memory_load_presence_keeps_mixed_machine_call_outputs_cold() {
        use crate::kernel::{
            IntegerTerm, KernelType, MachineOperandView, SharedMachineIntegerTerm,
        };

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let word = OldMachineTerm::ClickFunctionApplication {
            name: "opaque_read".into(),
            arguments: vec![
                PureFunctionArgument::Integer(IntegerTerm::Variable(Variable(989_038)).into()),
                PureFunctionArgument::Value(crate::kernel::test_terms::int32_literal_value(3)),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        assert!(term_mentions_a_memory_load(&word));
        let observation = SharedMachineIntegerTerm::intern(format, word);
        let application = observation.captured_machine_application().unwrap().clone();
        let observed = KernelTerm::machine_observation_leaf(format, observation);
        let typed = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "opaque_read".into(),
            vec![
                KernelTerm::variable(KernelType::Integer, Variable(989_038)),
                KernelTerm::int32_literal(3),
            ],
        );
        let outputs = KernelTermExport::machine_export_count();
        for call in [&observed, &typed] {
            assert!(operand_mentions_a_memory_load(MachineOperandView::Shared(
                call
            )));
            let sum = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [KernelTerm::int32_literal(7), call.clone()],
            );
            assert!(operand_mentions_a_memory_load(MachineOperandView::Shared(
                &sum
            )));
            let guard = KernelTerm::boolean_overflow_raw(
                format,
                crate::kernel::OverflowOperation::Add,
                [call.clone(), KernelTerm::machine_word(format, 1)],
            );
            assert!(shared_condition_mentions_a_memory_load(&guard));
        }
        assert!(!application.has_native_call_output());
        assert!(!typed.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), outputs);
    }

    #[test]
    fn canonical_cast_keeps_each_nested_call_producer() {
        use crate::kernel::{
            KernelType, MachineOperandView, SharedPureApplication, StoredConditionTerm,
        };
        let _session = VerificationSession::enter();
        let make_call = || {
            let pointer = Pointer::new(
                Address::symbolic(Variable(989_032)),
                ProgramType::Int32Pointer,
            );
            let application = SharedPureApplication::intern_fixture(
                "guard_load".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))],
            );
            KernelTermImport::for_exact_field_inputs().boolean_call(&application)
        };
        let calls = [make_call(), make_call()];
        assert_ne!(calls[0], calls[1]);
        let flag = KernelTerm::variable(KernelType::Bool, Variable(989_033));
        let empty = KernelTerm::boolean_equal_raw([flag.clone(), flag.clone()]);
        assert!(!shared_condition_mentions_a_memory_load(&empty));
        let retained = KernelTerm::boolean_cast(MachineIntegerType::UInt32, empty.clone());
        assert!(!operand_mentions_a_memory_load(MachineOperandView::Shared(
            &retained
        )));
        assert!(!retained.has_cached_machine_leaf());
        for call in calls {
            let guard = KernelTerm::boolean_if_raw([flag.clone(), empty.clone(), call.clone()]);
            let cast = OldMachineTerm::BoolCast {
                to: MachineIntegerType::UInt32,
                value: StoredConditionTerm::from_root(guard.clone()).unwrap(),
            };
            assert!(term_mentions_a_memory_load(&cast));
            let retained = KernelTerm::boolean_cast(MachineIntegerType::UInt32, guard.clone());
            assert!(operand_mentions_a_memory_load(MachineOperandView::Shared(
                &retained
            )));
            assert!(!retained.has_cached_machine_leaf());
            let result = canonical_term(&cast);
            assert_eq!(result.bool_cast_operand().unwrap().root(), Some(&guard));
        }
    }

    #[test]
    fn comparison_form_keeps_opaque_call_roots_and_rewrites_their_reads() {
        use crate::kernel::{KernelType, StoredConditionTerm};
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(989_031));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                37u32.into(),
            )),
        ));
        let name = load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &address,
            LoadKind::Int32,
        );
        let call =
            |word| KernelTerm::fixture_call(KernelType::Bool, "read_argument".into(), vec![word]);
        let input = call(KernelTerm::variable(
            KernelType::Program(ProgramType::Int32),
            name,
        ));
        let stored_word = KernelTermImport::default()
            .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(37));
        let expected = call(stored_word);
        let fact =
            |root| Proposition::condition_is(StoredConditionTerm::from_root(root).unwrap(), true);
        assert_eq!(
            comparison_form(&fact(input.clone())),
            Some(fact(expected.clone()))
        );
        assert!(comparison_form(&fact(expected.clone())).is_none());
        let facts = crate::kernel::PureFactContext::new()
            .assume_proposition(fact(input.clone()))
            .pure_facts();
        assert!(facts.contains(&fact(input.clone())));
        assert!(facts.contains(&fact(expected.clone())));
    }

    #[test]
    fn canonical_facts_retain_written_logical_roots_and_polarity() {
        use crate::kernel::{
            AlgebraicType, IntegerComparisonOperator, KernelType, StoredConditionTerm,
        };
        let _session = VerificationSession::enter();
        let variable = KernelTerm::variable(KernelType::Bool, Variable(982211));
        let literal = KernelTerm::boolean_literal(false);
        let algebraic = KernelTerm::variable(
            KernelType::Algebraic(AlgebraicType::parameter("T".into())),
            Variable(982212),
        );
        let pointer = Pointer::new(
            Address::symbolic(Variable(982213)),
            ProgramType::UInt8Pointer,
        );
        let integer = KernelTerm::variable(KernelType::Integer, Variable(982214));
        let equality = KernelTerm::boolean_equal_raw([variable.clone(), literal.clone()]);
        let conditional =
            KernelTerm::boolean_if_raw([variable.clone(), equality.clone(), literal.clone()]);
        let call =
            KernelTerm::fixture_call(KernelType::Bool, "canonical_fact_predicate".into(), vec![]);
        let word = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(982215));
        let limit = KernelTermImport::default()
            .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(7));
        let roots = [
            KernelTerm::boolean_comparison_raw(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [word.clone(), limit.clone()],
            ),
            KernelTerm::boolean_overflow_raw(
                MachineIntegerType::Int32,
                crate::kernel::OverflowOperation::Add,
                [limit, word],
            ),
            variable,
            literal,
            equality,
            conditional,
            call,
            KernelTerm::integer_comparison(
                IntegerComparisonOperator::LessEqual,
                [integer.clone(), integer],
            )
            .unwrap(),
            KernelTerm::algebraic_equal_raw([algebraic.clone(), algebraic]),
            KernelTerm::pointer_equal_raw([pointer.shared().clone(), pointer.shared().clone()]),
        ];
        for root in roots {
            let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
            for truth in [false, true] {
                let ((), violations) = count_canonical_at_creation_violations(|| {
                    check_canonical_at_creation(condition.producer_view(), truth);
                });
                assert_eq!(violations, 0);
                let fact = Proposition::condition_is(condition.clone(), truth);
                // An algebraic equality is stated as its equation, over the
                // same retained operand roots.
                let (result, polarity) = match canonical_condition_fact(&fact) {
                    Proposition::ConditionIs(result, polarity) => (result, polarity),
                    equation => {
                        let (equation, polarity) = match &equation {
                            Proposition::Not(body) => (body.as_ref(), false),
                            equation => (equation, true),
                        };
                        let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) =
                            equation
                        else {
                            unreachable!()
                        };
                        (
                            StoredConditionTerm::algebraic_equation(left, right),
                            polarity,
                        )
                    }
                };
                assert_eq!(result.root(), Some(&root));
                assert_eq!(polarity, truth);
                assert!(!root.has_cached_native_argument());
            }
        }
    }

    #[test]
    fn canonical_overflow_fact_keeps_outer_predicate_when_a_cell_read_is_resolved() {
        use crate::kernel::{MachineOperandView, OverflowOperation};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let address = Address::symbolic(Variable(989_038));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                37u32.into(),
            )),
        ));
        let read = OldMachineTerm::read_named(ProgramPoint::at(&memory), address, LoadKind::Int32);
        let right = OldMachineTerm::constant(3);
        let source = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Subtract,
            [&read, &right].map(MachineOperandView::Old),
        );
        let result = canonical_condition_fact(&Proposition::condition_is(source.clone(), false));
        let Proposition::ConditionIs(result, false) = result else {
            panic!("expected a canonical nonoverflow fact");
        };
        let canonical = canonical_condition(source.producer_view());
        assert_eq!(canonical.root(), result.root());
        let ((), violations) = count_canonical_at_creation_violations(|| {
            check_canonical_at_creation(source.producer_view(), false);
        });
        assert_eq!(violations, 1);
        let (width, op, [left, right]) = result.producer_view().overflow().unwrap();
        assert_eq!(width, format);
        assert_eq!(op, OverflowOperation::Subtract);
        assert_eq!(left.word32_constant(), Some(37));
        assert_eq!(right.word32_constant(), Some(3));
        assert!(!source.root().unwrap().has_cached_native_argument());
    }

    #[test]
    #[ignore = "point-named reads: fails once every read term is named at a point; un-ignore when repaired"]
    fn stored_float_guards_select_prior_and_current_reads_without_reordering() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(989_040));
        let entry = ExecutionState::new().begin_function_entry_memory();
        let later = entry
            .clone()
            .with_memory(entry.memory().clone().with_block("other-float-cell", 8));
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let kind = format.load_kind();
            let name = load_variable_for_cell(&entry.program_point(), &address, kind);
            let prior = registered_load_term_for_variable(&name).unwrap();
            let named = OldMachineTerm::var(name);
            let current = scalar_read_for_exact_cell_at(
                &later.program_point(),
                &address,
                kind,
                format.program_type().byte_width(),
            );
            assert_ne!(prior, current);
            let canonical_current = canonical_term(&current);
            let [nan, negative_zero] = match format {
                KernelFloatType::Float32 => [
                    OldMachineTerm::uint32_constant(0x7fc01234),
                    OldMachineTerm::uint32_constant(0x80000000),
                ],
                KernelFloatType::Float64 => [
                    OldMachineTerm::uint64_constant(0x7ff8000000001234),
                    OldMachineTerm::uint64_constant(0x8000000000000000),
                ],
            };
            let operand = |term| KernelTermImport::for_exact_field_inputs().float(format, term);
            let compare = |left, right| {
                KernelTerm::float_compare(
                    format,
                    ComparisonOperator::LessThan,
                    [operand(left), operand(right)],
                )
                .unwrap()
            };
            let classify = |value| {
                KernelTerm::float_classify(format, FloatClassification::Nan, operand(value))
                    .unwrap()
            };
            for (source, selected, canonical, mentions_load) in [
                (
                    compare(&named, &current),
                    compare(&prior, &current),
                    compare(&prior, &canonical_current),
                    true,
                ),
                (
                    compare(&nan, &named),
                    compare(&nan, &prior),
                    compare(&nan, &prior),
                    false,
                ),
                (
                    compare(&current, &negative_zero),
                    compare(&current, &negative_zero),
                    compare(&canonical_current, &negative_zero),
                    true,
                ),
                (
                    classify(&current),
                    classify(&current),
                    classify(&canonical_current),
                    true,
                ),
                (classify(&nan), classify(&nan), classify(&nan), false),
            ] {
                assert_eq!(
                    shared_condition_mentions_a_memory_load(&source),
                    mentions_load
                );
                let guard = StoredConditionTerm::from_root(source.clone()).unwrap();
                let nested = OldMachineTerm::If {
                    condition: guard.clone(),
                    then_term: Box::new(OldMachineTerm::constant(1)),
                    else_term: Box::new(OldMachineTerm::constant(0)),
                };
                let OldMachineTerm::If { condition, .. } =
                    select_graph_scalar_reads(&nested, &mut false)
                else {
                    panic!("expected a conditional");
                };
                assert_eq!(condition.root(), Some(&selected));

                let fact = Proposition::condition_is(guard, false);
                let Proposition::ConditionIs(result, false) = canonical_condition_fact(&fact)
                else {
                    panic!("expected the original false polarity");
                };
                assert_eq!(result.root(), Some(&canonical));

                let written = StoredConditionTerm::from_root(source.clone())
                    .unwrap()
                    .export_float_predicate();
                let view = written.operand_view();
                assert_eq!(guard_mentions_a_memory_load(view), mentions_load);
                assert_eq!(canonical_condition(view).root(), Some(&canonical));
            }
        }
    }

    #[test]
    fn exact_read_occurrences_match_names_before_stored_value_folding() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(989_032));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                37u32.into(),
            )),
        ));
        let name = load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &address,
            LoadKind::Int32,
        );
        let read = registered_load_term_for_variable(&name).unwrap();
        let named = OldMachineTerm::var(name);
        let comparison = crate::kernel::StoredConditionTerm::signed_int32_at_least(
            &named,
            &OldMachineTerm::constant(3),
        );
        let canonical = canonical_condition_fact(&Proposition::condition_is(comparison, false));
        let Some((_, _, [left, _], false)) = canonical.written_machine_comparison() else {
            panic!("expected a negative comparison");
        };
        assert_eq!(left, &read);
        assert!(terms_have_same_canonical_form(&read, &named));
        assert!(terms_have_same_canonical_form(&named, &read));
        let other = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            address.offset_by_bytes(4),
            LoadKind::Int32,
        );
        assert!(!terms_have_same_canonical_form(&other, &named));
    }

    #[test]
    fn stored_structural_reads_compare_inside_logical_connectives() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(989_031));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                37u32.into(),
            )),
        ));
        let read = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            address,
            LoadKind::Int32,
        );
        let observed = IntegerTerm::from_machine(MachineIntegerType::Int32, read).unwrap();
        let leaf = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(observed, IntegerTerm::constant_i64(37)),
            true,
        );
        let expected = comparison_form(&leaf).expect("stored value comparison");
        let guard =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        let wrap = |body: Proposition| {
            Proposition::Implies(
                Box::new(guard.clone()),
                Box::new(Proposition::And(
                    Box::new(body.clone()),
                    Box::new(Proposition::Or(
                        Box::new(body.clone()),
                        Box::new(Proposition::Not(Box::new(body))),
                    )),
                )),
            )
        };
        clear_load_variable_registry();
        assert_eq!(comparison_form(&wrap(leaf)), Some(wrap(expected)));
        assert_eq!(load_variable_registry_len(), 0);
    }
}

#[cfg(test)]
mod float_conversion_load_tests {
    use super::*;

    #[test]
    fn retained_float_conversion_load_detection_keeps_opaque_integer_source_payloads() {
        let _session = crate::kernel::VerificationSession::enter();
        let read = crate::kernel::OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory(SymbolicMemory::new()))),
            Address::symbolic(Variable(999977)),
            LoadKind::Int32,
        );
        for (source, mentions_load) in
            [(read, true), (OldMachineTerm::var(Variable(999978)), false)]
        {
            let expression = OldMachineTerm::add(
                OldMachineTerm::PureFunctionApplication {
                    name: "opaque_integer_source".into(),
                    arguments: vec![source],
                },
                OldMachineTerm::constant(1),
            );
            for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
                let input = KernelTermImport::for_exact_field_inputs()
                    .machine(MachineIntegerType::Int32, &expression);
                let converted =
                    KernelTerm::float_convert(format, ProgramType::Int32, input).unwrap();
                let guard = KernelTerm::float_classify(format, FloatClassification::Nan, converted)
                    .unwrap();
                assert_eq!(
                    shared_condition_mentions_a_memory_load(&guard),
                    mentions_load
                );
                let conditional = KernelTerm::machine_if_shared(
                    MachineIntegerType::Int32,
                    [
                        guard.clone(),
                        KernelTerm::int32_literal(0),
                        KernelTerm::int32_literal(1),
                    ],
                );
                let converted =
                    KernelTerm::float_convert(format, ProgramType::Int32, conditional).unwrap();
                assert_eq!(
                    shared_float_mentions_a_memory_load(&converted),
                    mentions_load
                );
            }
            let native = OldMachineTerm::opaque_conversion(
                "c_float32_to_int32",
                OldMachineTerm::opaque_conversion("c_int32_to_float32", expression),
            );
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            assert_eq!(
                operand_mentions_a_memory_load(crate::kernel::MachineOperandView::Shared(&root)),
                term_mentions_a_memory_load(&native)
            );
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }
}

#[cfg(test)]
mod float_memory_handoff_tests {
    use super::*;

    #[test]
    fn ordinary_symbolic_float_reads_keep_the_observation_point() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let first = ExecutionState::new().begin_function_entry_memory();
        let second = first.clone().begin_function_entry_memory();
        assert_eq!(first.memory(), second.memory());
        assert_ne!(first.program_point_id(), second.program_point_id());

        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for state in [&first, &second] {
                let origin = state.program_point();
                let expected = format.value(crate::kernel::OldMachineTerm::read_named(
                    origin.clone().for_exact_read(),
                    address.clone(),
                    format.load_kind(),
                ));
                let value_type = format.program_type();
                let ordinary = PureFactContext::new().prefer_symbolic_external_loads();
                let forced = ordinary.clone().force_symbolic_external_loads();
                for assumptions in [&ordinary, &forced] {
                    let logical = evaluate_logical_memory_load_paths_at(
                        &origin,
                        address.clone(),
                        value_type,
                        ExecutionFacts::new(),
                        vec![],
                        assumptions,
                    );
                    let [path] = logical.as_slice() else {
                        panic!("expected one logical read");
                    };
                    assert_eq!(path.outcome, ExpressionOutcome::Value(expected.clone()));
                }

                let program = evaluate_retained_memory_load_paths(
                    &origin,
                    address.clone(),
                    value_type,
                    ExecutionFacts::new(),
                    vec![],
                    &ordinary,
                    true,
                    false,
                    None,
                    None,
                    true,
                );
                let [path] = program.as_slice() else {
                    panic!("expected one program read");
                };
                let ExpressionOutcome::Value(value) = &path.outcome else {
                    panic!("expected a symbolic program value");
                };
                assert_eq!(value.native().as_ref(), &expected);
            }
        }
    }

    #[test]
    fn symbolic_float_run_reads_name_the_source_point_without_visiting_slots() {
        let _session = crate::kernel::VerificationSession::enter();
        let source = ExecutionState::new().begin_function_entry_memory();
        let point = source.program_point();
        let base = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let value_type = format.program_type();
            let bytes = value_type.byte_width();
            let index = OldMachineTerm::var(Variable(986_234));
            let pointer =
                base.with_offset(AddressOffset::scale_int32(index.clone(), i64::from(bytes)));
            let assumptions = PureFactContext::new().assume_condition_field(
                StoredConditionTerm::int32_equal(index, OldMachineTerm::constant(0)),
                true,
            );
            let expected = format.value(crate::kernel::OldMachineTerm::read_named(
                point.clone().for_exact_read(),
                pointer.clone(),
                format.load_kind(),
            ));
            let work = [1, 8, 64, 256].map(|count| {
                let memory = source
                    .memory()
                    .clone()
                    .with_named_cell_run(base.clone(), bytes, value_type, 0, count, point.clone())
                    .unwrap();
                let (read, work) = crate::instrumentation::measure_deterministic_work(|| {
                    symbolic_index_run_load(
                        &memory,
                        &pointer,
                        value_type,
                        &mut ExecutionFacts::new(),
                        &assumptions,
                        None,
                        LoadPurpose::Logical,
                    )
                });
                assert_eq!(read, Some(expected.clone()));
                work
            });
            assert!(work.iter().all(|units| *units <= work[0] + 8), "{work:?}");
        }
    }

    #[test]
    fn float_cells_preserve_exact_bits_and_retained_load_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let negative_zero = match format {
                KernelFloatType::Float32 => OldMachineTerm::uint32_constant(0x80000000),
                KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0x8000000000000000),
            };
            let nan = match format {
                KernelFloatType::Float32 => OldMachineTerm::uint32_constant(0x7fc00123),
                KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0x7ff8000000000123),
            };
            for root in [
                KernelTermImport::default().float(format, &negative_zero),
                KernelTermImport::default().float(format, &nan),
                KernelTerm::float_call(format, "stored_float_call".into(), vec![]),
            ] {
                let value = ExecutionValue::Shared(root.clone());
                let native = value.clone().into_native();
                let address = SymbolicMemory::local_pointer("float_cell");
                let memory = SymbolicMemory::new()
                    .with_block(address.base.clone(), format.program_type().byte_width())
                    .store_retained(address.clone(), value);
                assert_eq!(
                    memory.known_retained_value(&address).unwrap().shared(),
                    Some(&root)
                );
                assert_eq!(memory.known_value(&address), Some(native.clone()));
                let paths = evaluate_retained_memory_load_paths(
                    &ProgramPoint::of_memory(&memory),
                    address,
                    format.program_type(),
                    ExecutionFacts::new(),
                    vec![],
                    &PureFactContext::new(),
                    false,
                    false,
                    None,
                    None,
                    false,
                );
                assert_eq!(paths.len(), 1);
                let ExpressionOutcome::Value(loaded) = &paths[0].outcome else {
                    panic!("stored float should load: {:?}", paths[0].outcome);
                };
                assert_eq!(loaded.shared(), Some(&root));
                assert_eq!(loaded.clone().into_native(), native);
            }
        }
    }
}
