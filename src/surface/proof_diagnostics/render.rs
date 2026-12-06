//! A bounded renderer for kernel propositions used in proof failure reports.
//!
//! This deliberately has its own small printer.  `Debug` for a proposition is
//! useful to developers, but it is an implementation dump: it can repeat a
//! shared DAG, include whole memory states, and grow without relation to
//! the useful part of a diagnostic.

#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::{
    Address, AddressOffset, AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, AlgebraicValueType,
    ExecutionState, ExpressionOutcome, IntegerRangeFoldIndex, IntegerTerm, OldMachineTerm,
    ProgramValue, Proposition, PureFunctionArgument, Resource, Sort, SpecCaptureRefusal,
    StoredConditionTerm, SymbolicMemory, Term, Variable,
};
use crate::kernel::{
    BitvectorComparisonOp, BooleanOperandView, MachineCastSpelling, MachineOperandView,
    WrittenMachineLeaf,
};
use crate::kernel::{CompareRelation, KernelMemoryRead, LoadKind, MachineIntegerType};
use crate::kernel::{OffsetTree as _, OffsetView};
use crate::kernel::{ResourceFact, ResourceFieldValue, ResourceFieldValues};
use crate::surface::ParameterBinding;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

mod legend;
mod range_collisions;
mod surface;
pub(in crate::surface) use surface::source_application_count;
pub(in crate::surface) use surface::source_click_call;
pub(in crate::surface) use surface::source_stored_value;
mod trace_facts;

const MAX_BYTES: usize = 32 * 1024;
const MAX_NODES: usize = 4096;
const MAX_DEPTH: usize = 96;
/// How many distinct states one report labels before it stops comparing.
/// Structural equality is bounded independently of identity retention.
/// Proposition displays may name more states through constant-time retained
/// root identities; low-level expression displays stop at this comparison cap.
const MAX_MEMORY_STATE_LABELS: usize = 32;

/// Report-local labels for memory states and symbolic values.
///
/// A state used to print the addresses of the five `Arc` roots it is built
/// from, so two structurally identical memories printed as different tuples
/// and a reader could not tell "same memory" from "different memory" — the one
/// thing those labels exist to show. A label is now a small ordinal, assigned
/// in order of first appearance and shared by equal memories, so `state#1`
/// twice means one memory and `state#1`/`state#2` means two, or one memory
/// that two reads name differently (the legend says which). Internal
/// variable IDs likewise become source names when the checked state provides
/// one, or distinct alphabetic labels when it does not.
#[derive(Clone, Default)]
pub(crate) struct MemoryStateLabels {
    memories: Vec<SymbolicMemory>,
    memory_identities: HashMap<(usize, usize, usize, usize, usize), usize>,
    trace_labels: bool,
    range_collisions: Option<range_collisions::RangeCollisions>,
    pointer_values: HashMap<Address, usize>,
    pointer_sources: HashMap<Address, String>,
    source_memories: Vec<(SymbolicMemory, String, StateNaming)>,
    current_point: Option<crate::kernel::program_point::ProgramPointId>,
    current_state: Option<ExecutionState>,
    /// The proof's scope where the rendered state was reached, which names
    /// the instance holding a model-field value.
    scope_names: crate::surface::ProofScopeNames,
    source_points: HashMap<crate::kernel::program_point::ProgramPointId, (String, StateNaming)>,
    unnamed_points: HashMap<crate::kernel::program_point::ProgramPointId, usize>,
    /// Persistent source-point index, consulted only while printing. Older
    /// loop heads must not lose their name when the recent display fills up.
    recorded_states: Option<crate::surface::RecordedStates>,
    source_names: HashMap<Variable, String>,
    /// Exact structural reads held by source locals or recorded states.
    source_read_names: HashMap<(KernelMemoryRead, LoadKind), String>,
    source_types: HashMap<Variable, crate::kernel::ProgramType>,
    anonymous_names: HashMap<Variable, String>,
    /// How many placeholders (`<unnamed A>`, `<pointer A>`, `<state A>`)
    /// this report has printed, so a caller can tell whether a spelling was
    /// exact.
    placeholders: usize,
    /// Memories a source spelling names only by a report-local `<state A>`,
    /// defined after the report.
    unknown_states: Vec<SymbolicMemory>,
    /// Addresses a source spelling names only by a report-local
    /// `<pointer A>`.
    unnamed_pointers: HashMap<Address, String>,
    /// Addresses no structural spelling names, spelled as the pointer local
    /// that held them at a recorded state: `at(region(2).exit, p)`.
    recorded_pointers: HashMap<Address, String>,
    /// Slices no current name holds, by their count, spelled as the slice
    /// local or call result that held them at a recorded state:
    /// `at(statement(0).exit, view)`. Its data pointer is in
    /// `recorded_pointers` as `at(statement(0).exit, view.as_ptr())`.
    /// Each holds the recorded point, when there is one, apart from the
    /// name, so the count is spelled at that point, `at(p, view.len())`.
    /// The flag is whether the slice is a string slice.
    recorded_slices: Vec<(Variable, Option<String>, String, bool)>,
    /// Typed values a recorded state names that the current state no
    /// longer holds: a call's result, `<region>.result`. A range over one is
    /// spelled from that name.
    recorded_values: Vec<(String, crate::kernel::ProgramValue)>,
    /// Source names of mathematical `Integer` variables. Kept apart from
    /// `source_names` because the kernel numbers `Integer` variables
    /// separately from machine ones.
    integer_names: HashMap<Variable, String>,
    /// The parameters or locals a diagnostic spells addresses through, with
    /// their values, when the caller has them.
    naming: Option<std::sync::Arc<NamingTables>>,
    /// Reads of one memory under different read names (a selected version
    /// point, or the memory itself) get labels of their own, so two reads
    /// that differ only in their read names do not print alike. Keyed by
    /// the memory's label and the read's version point.
    read_labels: HashMap<ReadLabelKey, usize>,
    /// For each label a read claimed: the memory's own label and the read's
    /// version point, which the legend states.
    read_label_versions: HashMap<usize, ReadLabelKey>,
    /// How many read names each memory's label is read under.
    read_names_per_memory: HashMap<usize, usize>,
}

/// A memory's label and the version point a read of it is named at.
type ReadLabelKey = (usize, Option<crate::kernel::program_point::ProgramPointId>);

/// The written word for diagnostics, including native Bool and float syntax.
/// A complete pointer word is only projected at a caller that requests it.
pub(in crate::surface) fn diagnostic_arithmetic_word(
    value: &ProgramValue,
) -> Option<MachineOperandView<'_>> {
    match value {
        ProgramValue::Bool(word) | ProgramValue::Float32(word) | ProgramValue::Float64(word) => {
            Some(MachineOperandView::Old(word))
        }
        _ => value.written_integer_operand().map(|(_, word)| word),
    }
}

pub(in crate::surface) fn diagnostic_written_variable(
    word: MachineOperandView<'_>,
) -> Option<Variable> {
    match word {
        MachineOperandView::Old(OldMachineTerm::RetainedVariable(variable)) => {
            Some(*variable.variable())
        }
        MachineOperandView::Shared(_) => word.variable().copied(),
        MachineOperandView::Old(_) => None,
    }
}

/// The binder a parameter's value is, if it is one: a scalar's variable, or
/// a `Bool` binder carried as its cast (Stage 5).
pub(in crate::surface) fn diagnostic_machine_binder(
    word: MachineOperandView<'_>,
) -> Option<Variable> {
    word.variable().copied().or_else(|| {
        let (_, guard) = word.boolean_conversion()?;
        guard.operand_view().variable().copied()
    })
}

/// Read the producer of a floating label, including an explicitly supplied word.
fn float_label_operand(value: crate::kernel::FloatOperandView<'_>) -> MachineOperandView<'_> {
    use crate::kernel::FloatOperandView;
    match value {
        FloatOperandView::Native(_, word) => MachineOperandView::Old(word),
        FloatOperandView::Shared(root) => value
            .written_input()
            .map_or(MachineOperandView::Shared(root), MachineOperandView::Old),
    }
}

/// A compact read can supply its selected producer without constructing its word.
fn with_stored_machine_operand<T>(
    value: &crate::kernel::RetainedProgramValue,
    render: impl FnOnce(MachineIntegerType, MachineOperandView<'_>) -> T,
) -> Option<T> {
    MachineIntegerType::from_program_type(value.program_type())?;
    let producer = value
        .producer_root()
        .map(crate::kernel::ExecutionValue::Shared);
    let (format, word) = producer
        .as_ref()
        .unwrap_or_else(|| value.value())
        .written_machine()?;
    Some(render(format, word))
}

/// A Boolean query must leave compact non-Boolean words in their stored form.
fn stored_bool_operand(
    value: &crate::kernel::RetainedProgramValue,
) -> Option<MachineOperandView<'_>> {
    if value.program_type() != crate::kernel::ProgramType::Bool {
        return None;
    }
    crate::surface::written_program_bool(value.value())
}

impl MemoryStateLabels {
    pub(crate) fn source_type(
        &mut self,
        variable: Variable,
        interface_type: crate::kernel::ProgramType,
    ) {
        self.source_types.insert(variable, interface_type);
    }
    pub(crate) fn source_value_type(&mut self, value: &crate::kernel::ProgramValue) {
        if let Some(word) = diagnostic_arithmetic_word(value) {
            // Only widening changes the operand named by a promoted local.
            // A signedness observation retains its own spelling.
            let widened = word
                .narrow_widening32_operand()
                .map_or(word, |(_, child)| child);
            if let Some(variable) = widened.variable() {
                self.source_type(*variable, value.program_type());
            }
        }
    }

    pub(crate) fn source_retained_result(&mut self, value: &crate::kernel::StoredExecutionValue) {
        let scalar = value
            .written_machine()
            .map(|(format, word)| (format.program_type(), word))
            .or_else(|| {
                value
                    .float()
                    .map(|float| (float.format().program_type(), float_label_operand(float)))
            })
            .or_else(|| {
                if value.program_type() != crate::kernel::ProgramType::Bool {
                    return None;
                }
                let word = match value.shared() {
                    Some(root) => crate::surface::written_program_bool_root(root)?,
                    None => {
                        let ProgramValue::Bool(word) = value.native_payload()? else {
                            return None;
                        };
                        MachineOperandView::Old(word)
                    }
                };
                Some((crate::kernel::ProgramType::Bool, word))
            });
        let Some((ty, word)) = scalar else {
            if value.program_type() != crate::kernel::ProgramType::Bool {
                self.source_result(&value.native());
            }
            return;
        };
        let widened = word
            .narrow_widening32_operand()
            .map_or(word, |(_, child)| child);
        if let Some(variable) = widened.variable() {
            self.source_type(*variable, ty);
        }
        if let Some(variable) = word.variable() {
            self.name_result_variable(*variable);
        }
    }

    fn name_result_variable(&mut self, variable: Variable) {
        if crate::kernel::registered_load_for_variable(&variable).is_none()
            && self.model_field_surface(variable).is_none()
        {
            self.source_name(variable, "result".into());
        }
    }

    /// Names the value a function outcome returns `result`, the one spelling
    /// an `ensures` clause has for it, where nothing else spells it: a name
    /// already registered, a read (`old(g[0])`), a model field, or an
    /// address's structural spelling (`&q[1]`) says more. Only the returned
    /// value itself is named; a part of it keeps its own spelling.
    pub(crate) fn source_result(&mut self, value: &crate::kernel::ProgramValue) {
        self.source_value_type(value);
        if let Some(variable) =
            diagnostic_arithmetic_word(value).and_then(diagnostic_written_variable)
        {
            self.name_result_variable(variable);
        } else if let ProgramValue::Pointer(pointer) = value {
            // A reference result's carrier is the address of `result`.
            let name = if crate::surface::diagnostics::reference_result_source() {
                "&result"
            } else {
                "result"
            };
            self.fallback_pointer_name(pointer.address(), name.into());
        }
    }

    /// Stable report-local identities, distinct from source spellings.
    pub(crate) fn pointer_value_name(&mut self, pointer: &Address) -> String {
        if let Some(index) = self.pointer_values.get(pointer) {
            return format!("value#{index}");
        }
        if self.pointer_values.len() >= 128 {
            return "<value identity omitted: report limit>".into();
        }
        let index = self.pointer_values.len() + 1;
        self.pointer_values.insert(pointer.clone(), index);
        format!("value#{index}")
    }

    /// Labels that read a scalar the tables name as that name, and an
    /// address inside an object the tables name as its source spelling.
    pub(crate) fn naming(parameter_binding: ParameterBinding<'_>) -> Self {
        let mut labels = Self::default();
        for (parameter, argument) in parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments)
        {
            let crate::kernel::ProgramExpression::Value(value) = argument else {
                continue;
            };
            if let Some(pointer) = value.value().pointer() {
                let name =
                    crate::surface::surface_parameter_binding(parameter.binding_name()).to_string();
                // A Rust slice parameter is one slice: its data pointer is
                // `bytes.as_ptr()`, and the variable naming its count names
                // the slice (`design/rust-slice-values.md`, step 3b).
                if let Some(counted) = pointer
                    .shared()
                    .element_count_operand()
                    .and_then(|count| count.written_input_view().variable())
                    && let Some(slice) = counted.counted_slice()
                {
                    labels.immutable_pointer_name(pointer.address(), &format!("{name}.as_ptr()"));
                    labels.immutable_pointer_name(&Address::symbolic(slice), &name);
                } else {
                    labels.immutable_pointer_name(pointer.address(), &name);
                }
            }
            let numeric = value.retained().numeric_value();
            let float = numeric.value().float();
            let word = match numeric.value().written_machine() {
                Some((format, word)) if format.format().bits() <= 64 => word.written_input_view(),
                Some(_) => continue,
                None if let Some(float) = float => float_label_operand(float),
                None => match numeric.old_form() {
                    crate::kernel::ProgramValue::Bool(term) => MachineOperandView::Old(term),
                    _ => continue,
                },
            };
            let word = word
                .narrow_widening32_operand()
                .map_or(word, |(_, child)| child);
            let name = || {
                crate::surface::diagnostics::rust_variable_spelling(parameter.name())
                    .unwrap_or_else(|| parameter.name().to_string())
            };
            let cell = word.written_cell().or_else(|| {
                let (format, read) = crate::surface::recorded_float_read(float?)?;
                Some((read, format.load_kind()))
            });
            if let Some(cell) = cell {
                labels.source_read_names.entry(cell).or_insert_with(name);
            }
            if let Some(variable) = diagnostic_machine_binder(word) {
                labels.source_name(variable, name());
                labels.source_types.insert(variable, value.program_type());
            }
        }
        labels.naming = Some(std::sync::Arc::new((
            parameter_binding.parameters.to_vec(),
            parameter_binding.arguments.to_vec(),
        )));
        labels.register_ambient_entry();
        labels
    }

    /// A read of the verified function's entry memory spells as `old(...)`,
    /// against the parameters' entry values.
    fn register_ambient_entry(&mut self) {
        let Some((memory, tables, id)) = AMBIENT_ENTRY.with(|entry| entry.borrow().clone()) else {
            return;
        };
        if self.source_memories.len() < MAX_MEMORY_STATE_LABELS
            && !self
                .source_memories
                .iter()
                .any(|(_, point, _)| point == ENTRY_POINT)
        {
            let tables = StateNaming::ready(tables);
            if let Some(id) = id {
                self.source_points
                    .insert(id, (ENTRY_POINT.into(), tables.clone()));
            }
            self.source_memories
                .push((memory, ENTRY_POINT.into(), tables));
        }
    }

    /// A memory as a phrase: `this state`, `function entry`, a recorded
    /// point, or a report-local `<state A>`.
    pub(crate) fn state_phrase(&mut self, memory: &SymbolicMemory) -> String {
        match self
            .source_memory_context(memory)
            .map(|(point, _)| point.to_owned())
        {
            Some(point) if point == "current" => "this state".into(),
            Some(point) if point == ENTRY_POINT => "function entry".into(),
            Some(point) => format!("`{point}`"),
            None => self.state_label(memory),
        }
    }

    /// The report-local name of a memory no recorded state names.
    pub(crate) fn state_label(&mut self, memory: &SymbolicMemory) -> String {
        self.placeholders += 1;
        if let Some(index) = self
            .unknown_states
            .iter()
            .position(|known| known.same_storage_roots(memory) || known == memory)
        {
            return format!("<state {}>", alphabetic_label(index));
        }
        if self.unknown_states.len() >= MAX_MEMORY_STATE_LABELS {
            return "<another state>".into();
        }
        self.unknown_states.push(memory.clone());
        format!(
            "<state {}>",
            alphabetic_label(self.unknown_states.len() - 1)
        )
    }

    /// An address no structural spelling names: the pointer local that held
    /// it at a recorded state when one did, otherwise a report-local
    /// `<pointer A>`.
    pub(crate) fn unnamed_pointer(&mut self, pointer: &Address) -> String {
        if let Some(name) = self.recorded_pointers.get(pointer) {
            return name.clone();
        }
        self.placeholders += 1;
        self.placeholder_pointer(pointer)
    }

    /// The name [`Self::unnamed_pointer`] falls back to before its
    /// placeholder, when one was registered.
    pub(crate) fn state_pointer_name(&self, pointer: &Address) -> Option<&str> {
        self.recorded_pointers.get(pointer).map(String::as_str)
    }

    /// A name for a pointer into `pointer`'s block at offset zero, when a
    /// local held one at the current state or at a recorded state: the
    /// base an address inside an allocation is spelled from. The current
    /// state's locals are preferred, then the shortest state name, so the
    /// choice does not depend on map order.
    pub(crate) fn block_base_name(&self, pointer: &Address) -> Option<&str> {
        fn shortest<'a>(names: &'a HashMap<Address, String>, pointer: &Address) -> Option<&'a str> {
            names
                .iter()
                .filter(|(base, _)| {
                    base.base == pointer.base
                        && matches!(base.offset.view(), OffsetView::Constant(0))
                })
                .map(|(_, name)| name.as_str())
                .min_by(|left, right| left.len().cmp(&right.len()).then(left.cmp(right)))
        }
        shortest(&self.pointer_sources, pointer)
            .or_else(|| shortest(&self.recorded_pointers, pointer))
    }

    /// A report-local `<pointer A>`, whatever else names the address.
    pub(crate) fn placeholder_pointer(&mut self, pointer: &Address) -> String {
        let next = self.unnamed_pointers.len();
        if next >= 128 && !self.unnamed_pointers.contains_key(pointer) {
            return "<another pointer>".into();
        }
        self.unnamed_pointers
            .entry(pointer.clone())
            .or_insert_with(|| format!("<pointer {}>", alphabetic_label(next)))
            .clone()
    }

    /// Current locals take precedence over entry values. This is diagnostic
    /// data only; no proof decision consults these names.
    pub(crate) fn with_state(
        parameter_binding: ParameterBinding<'_>,
        state: &ExecutionState,
    ) -> Self {
        let mut labels = Self::naming(parameter_binding);
        labels.register_current_state(state);
        labels
    }

    /// Restore the selected proof's source bindings after the verifier thread
    /// has unwound. Current-state registration below still distinguishes a
    /// reassigned parameter from its entry value.
    pub(crate) fn register_naming(&mut self, binding: ParameterBinding<'_>) {
        let names = Self::naming(binding);
        self.pointer_sources.extend(names.pointer_sources);
        self.source_names.extend(names.source_names);
        self.source_read_names.extend(names.source_read_names);
        self.source_types.extend(names.source_types);
        if self.naming.is_none() {
            self.naming = names.naming;
        }
    }

    /// What a model-field variable the rendered state's path minted stands
    /// for: one lookup in that state's mint log.
    pub(crate) fn model_field_origin(
        &self,
        variable: Variable,
    ) -> Option<&crate::kernel::model_fields::ModelFieldOrigin> {
        self.current_state.as_ref()?.model_field_origin(variable)
    }

    /// What `variable` is the function-entry count of in the state being
    /// rendered.
    pub(crate) fn population_entry_count(
        &self,
        variable: Variable,
    ) -> Option<crate::kernel::model_fields::PopulationEntryCount> {
        self.current_state
            .as_ref()?
            .population_entry_count(variable)
    }

    /// Names instances by the binders of the proof scope the rendered state
    /// was reached in.
    pub(crate) fn register_scope_names(&mut self, scope: &crate::surface::ProofScopeNames) {
        self.scope_names = scope.clone();
    }

    /// The binder that holds a model-field value: the scope's name for its
    /// instance, else the binder a recorded move gave it.
    fn model_field_owner(
        &self,
        holder: &crate::kernel::model_fields::ModelFieldHolder,
    ) -> Option<String> {
        self.scope_names
            .name_of(holder.identity)
            .map(str::to_owned)
            .or_else(|| holder.owner.as_deref().map(str::to_owned))
    }

    pub(crate) fn model_field_surface(&self, variable: Variable) -> Option<String> {
        let origin = self.model_field_origin(variable)?;
        if let Some(entry) = origin.entry_surface() {
            return Some(entry);
        }
        let holder = origin.current_holder();
        let owner = self.model_field_owner(&holder)?;
        Some(format!("{owner}.{}", holder.field))
    }

    pub(crate) fn register_current_state(&mut self, state: &ExecutionState) {
        self.current_point = state.observation_point_id();
        self.current_state = Some(state.clone());
        // A parameter among the state's locals keeps its source declaration,
        // which the merge below would otherwise replace with a kernel type.
        let (names, values) = self.declared_local_naming_tables(state);
        let current = Self::naming(ParameterBinding::new(&names, &values));
        // A reassigned parameter's entry value is not its current value.
        for (variable, name) in &mut self.source_names {
            if names.iter().any(|local| local.name() == name)
                && !current.source_names.contains_key(variable)
            {
                *name = format!("old({name})");
            }
        }
        for (read, name) in &mut self.source_read_names {
            if names.iter().any(|local| local.name() == name)
                && !current.source_read_names.contains_key(read)
            {
                *name = format!("old({name})");
            }
        }
        for (pointer, name) in &mut self.pointer_sources {
            if names.iter().any(|local| local.name() == name)
                && !current.pointer_sources.contains_key(pointer)
            {
                *name = format!("old({name})");
            }
        }
        for (pointer, name) in current.pointer_sources {
            self.pointer_sources.entry(pointer).or_insert(name);
        }
        for (read, name) in current.source_read_names {
            self.source_read_names.entry(read).or_insert(name);
        }
        self.source_types.extend(current.source_types);
        for (variable, name) in current.source_names {
            self.source_names.entry(variable).or_insert(name);
        }
        // Names the state no longer holds -- a parameter after its frame
        // ended, say -- still spell the addresses they held.
        let mut merged = current.naming.as_deref().cloned().unwrap_or_default();
        if let Some(previous) = self.naming.as_deref() {
            for (parameter, argument) in previous.0.iter().zip(&previous.1) {
                if !merged
                    .0
                    .iter()
                    .any(|known| known.name() == parameter.name())
                {
                    merged.0.push(parameter.clone());
                    merged.1.push(argument.clone());
                }
            }
        }
        let merged = std::sync::Arc::new(merged);
        self.naming = Some(merged.clone());
        if self.source_memories.len() < MAX_MEMORY_STATE_LABELS {
            self.source_memories.push((
                state.memory().clone(),
                "current".into(),
                StateNaming::ready(merged),
            ));
        }
    }

    pub(in crate::surface) fn recorded_states(
        &mut self,
        retained_states: &crate::surface::RecordedStates,
    ) {
        self.recorded_states = Some(retained_states.clone());
    }

    /// `at(point, local)` for the integer `variable`, at the recorded point
    /// whose local first held it: one lookup in the recorded states' value
    /// index, so a loop-head value is named however many states followed.
    pub(in crate::surface) fn introduced_variable_name(
        &self,
        variable: Variable,
    ) -> Option<String> {
        let (selector, name) = self
            .recorded_states
            .as_ref()?
            .point_naming_variable(variable)?;
        // A local that still holds the value names it as itself.
        let leaf = crate::kernel::RecordedInteger::Leaf(
            crate::kernel::WrittenMachineLeaf::Variable(variable),
        );
        if self
            .current_state
            .as_ref()
            .is_some_and(|state| state.locals().holds_integer(name, leaf))
        {
            return None;
        }
        let local = crate::surface::diagnostics::citable_local_spelling(name)?;
        let point = crate::surface::diagnostics::describe_program_point_selector(selector);
        (point.len() <= 256).then(|| format!("at({point}, {local})"))
    }

    fn recorded_memory_point(&self, memory: &SymbolicMemory) -> Option<String> {
        let memory = crate::kernel::intern_memory_ref(memory);
        let (selector, _) = self
            .recorded_states
            .as_ref()?
            .point_reading_memory(&memory)?;
        Some(crate::surface::diagnostics::describe_program_point_selector(selector))
    }

    /// `state`'s locals, each a parameter of the registered naming keeping
    /// that parameter's source declaration, so a struct-pointer parameter
    /// read at any point still spells its fields: `at(point, b->offset)`.
    fn declared_local_naming_tables(&self, state: &ExecutionState) -> NamingTables {
        let declarations = self
            .naming
            .as_deref()
            .map_or(&[][..], |(parameters, _)| parameters.as_slice());
        crate::surface::diagnostics::local_naming_tables_with_declarations(state, declarations)
    }

    /// Names `state`'s memory as `point`. Its locals' naming tables are
    /// built only when a rendered term reads that memory or point.
    pub(crate) fn source_state(&mut self, state: &ExecutionState, point: String) {
        if self.source_memories.len() < MAX_MEMORY_STATE_LABELS {
            let tables = StateNaming::of_state(state, self.naming.clone());
            if let Some(id) = state.observation_point_id() {
                self.source_points
                    .entry(id)
                    .or_insert_with(|| (point.clone(), tables.clone()));
            }
            self.source_memories
                .push((state.memory().clone(), point, tables));
        }
    }

    /// Resolve the observation's existing point identity. The memory
    /// naming table is for values and cannot distinguish equal-memory points.
    fn definedness_point_context(
        &mut self,
        id: crate::kernel::program_point::ProgramPointId,
    ) -> (Option<String>, Option<std::sync::Arc<NamingTables>>) {
        if self.current_point == Some(id) {
            return (None, self.naming.clone());
        }
        if let Some((name, tables)) = self.source_points.get(&id) {
            return (Some(name.clone()), Some(tables.get().clone()));
        }
        if let Some(points) = &self.recorded_states
            && let Some(selector) = points.point_name(id)
            && let Some(state) = points.get_exact(selector)
            && state.observation_point_id() == Some(id)
        {
            return (
                Some(crate::surface::diagnostics::describe_program_point_selector(selector)),
                Some(std::sync::Arc::new(
                    self.declared_local_naming_tables(state),
                )),
            );
        }
        let next = self.unnamed_points.len();
        let label = *self.unnamed_points.entry(id).or_insert(next);
        (
            Some(format!("<unrecorded point {}>", alphabetic_label(label))),
            None,
        )
    }

    fn source_read_context(
        &self,
        point: &crate::kernel::ProgramPoint,
    ) -> Option<(Option<String>, Option<std::sync::Arc<NamingTables>>)> {
        let id = point.read_version_id()?;
        if self.current_point == Some(id) {
            return Some((None, self.naming.clone()));
        }
        if let Some((name, tables)) = self.source_points.get(&id) {
            return Some((Some(name.clone()), Some(tables.get().clone())));
        }
        let (selector, state) = self.recorded_states.as_ref()?.point_naming_read(point)?;
        Some((
            Some(crate::surface::diagnostics::describe_program_point_selector(selector)),
            Some(std::sync::Arc::new(
                self.declared_local_naming_tables(state),
            )),
        ))
    }

    /// The naming tables of the current state, for a value read at no state.
    fn current_naming(&self) -> Option<&NamingTables> {
        self.source_memories
            .iter()
            .find(|(_, point, _)| point == "current")
            .map(|(_, _, naming)| naming.get().as_ref())
            .or(self.naming.as_deref())
    }

    fn source_memory_context(&self, memory: &SymbolicMemory) -> Option<(&str, &NamingTables)> {
        // Exact storage roots identify a state without walking memory. When
        // one memory is both the current state and another recorded one,
        // the unqualified current spelling wins.
        let mut found = None;
        for (known, point, naming) in &self.source_memories {
            if known.same_storage_roots(memory) {
                if point == "current" {
                    return Some((point.as_str(), naming.get().as_ref()));
                }
                found.get_or_insert((point.as_str(), naming.get().as_ref()));
            }
        }
        if found.is_none() && is_entry_memory(memory) {
            // The memory every execution starts from, or that memory with
            // its cells only named, holds the entry values.
            let naming = self
                .source_memories
                .iter()
                .find(|(_, point, _)| point == ENTRY_POINT)
                .map(|(_, _, naming)| naming.get().as_ref())
                .or(self.naming.as_deref())?;
            return Some((ENTRY_POINT, naming));
        }
        found
    }

    /// Labels naming what the function being verified declares, when one is.
    pub(crate) fn ambient() -> Self {
        let Some(tables) = AMBIENT_NAMING.with(|naming| naming.borrow().clone()) else {
            return Self::default();
        };
        let mut labels = Self::naming(ParameterBinding::new(&tables.0, &tables.1));
        labels.naming = Some(tables);
        labels
    }

    /// The definitions of the report-local states a source spelling used.
    fn state_legend(&mut self) -> String {
        if self.unknown_states.is_empty() {
            return String::new();
        }
        let states = self.unknown_states.clone();
        let mut output = String::from("\n  where");
        for (index, memory) in states.iter().enumerate() {
            output.push_str(&format!(
                "\n    <state {}> is {}",
                alphabetic_label(index),
                self.describe_state(memory)
            ));
        }
        output
    }

    /// One state in source terms: the program event that produced it.
    fn describe_state(&mut self, memory: &SymbolicMemory) -> String {
        use crate::kernel::{MemoryConstructionKind, MemoryDerivation};
        if !matches!(
            memory.diagnostic_construction(),
            Some(MemoryConstructionKind::Transform {
                operation: "project memory for pointer read",
                ..
            })
        ) && let Some(point) = self.recorded_memory_point(memory)
        {
            return format!("the program bytes recorded at `{point}`");
        }
        if memory.diagnostic_construction().is_none() && memory.is_initial_diagnostic_memory() {
            return "the memory before the function runs".into();
        }
        let edge = match memory.diagnostic_construction() {
            Some(MemoryConstructionKind::Transition(edge)) => edge.clone(),
            // A read's projection holds that read's value as its one source
            // does, so the program event that produced it is the source's.
            // The source is an earlier memory, so this ends.
            Some(MemoryConstructionKind::Transform {
                operation: "project memory for pointer read",
                sources,
                ..
            }) if sources.len() == 1 => {
                let source = sources[0].clone();
                let described = match self
                    .source_memory_context(&source)
                    .map(|(point, _)| point.to_owned())
                {
                    Some(point) if point == "current" => "this state".into(),
                    Some(point) if point == ENTRY_POINT => "function entry".into(),
                    Some(point) => format!("`{point}`"),
                    None => self.describe_state(&source),
                };
                // The projection's construction can retain a binder from the
                // producer's quantifier, outside the displayed leaf's scope.
                // The leaf names its read; this annotation identifies only
                // the source state, without leaking that internal binder.
                return format!("{described}, projected for one read");
            }
            Some(MemoryConstructionKind::Transform { .. }) => {
                return "a memory derived from another state for one read".into();
            }
            None => match crate::kernel::intern_memory_ref(memory).derivation() {
                Some(edge) => edge,
                None => return "an intermediate memory".into(),
            },
        };
        let tables = self.naming.clone();
        let (parameters, arguments) = tables
            .as_deref()
            .map_or((&[][..], &[][..]), |(p, a)| (p.as_slice(), a.as_slice()));
        let binding = ParameterBinding::new(parameters, arguments);
        match edge.as_ref() {
            MemoryDerivation::Store { pointer, .. } => {
                match crate::surface::diagnostics::diagnostic_source_cell(pointer, binding) {
                    Some(cell) => format!("the memory after the store to `{cell}`"),
                    None => "the memory after a store".into(),
                }
            }
            MemoryDerivation::BranchJoin { .. } => "the memory where branches join".into(),
            MemoryDerivation::CellsForgotten { .. } => {
                "the memory after cached cells were forgotten".into()
            }
            MemoryDerivation::CallHavoc { .. } => "the memory after a call".into(),
            MemoryDerivation::LoopHavoc { .. } => "the memory a loop may have changed".into(),
            MemoryDerivation::BlockDeclared { .. } => {
                "the memory after a local was declared".into()
            }
            MemoryDerivation::LocalLifetimeEnded { .. } => {
                "the memory after a local's lifetime ended".into()
            }
            MemoryDerivation::HeapAllocated { .. } => "the memory after an allocation".into(),
            MemoryDerivation::HeapFreed { .. } => "the memory after a `free`".into(),
            MemoryDerivation::CellsSeeded { .. } => {
                "the memory before the function runs, with its cells named".into()
            }
            _ => format!("the memory after a `{}` step", edge.kind_name()),
        }
    }

    pub(crate) fn source_name(&mut self, variable: Variable, name: String) {
        self.source_names.entry(variable).or_insert(name);
    }

    /// An explicit proof binding takes precedence over a compiler temporary.
    pub(crate) fn immutable_source_name(&mut self, variable: Variable, name: String) {
        self.source_names.insert(variable, name);
    }

    /// Names the `Integer` variable `variable` with `name`, when nothing named
    /// it yet.
    pub(crate) fn integer_source_name(&mut self, variable: Variable, name: String) {
        self.integer_names.entry(variable).or_insert(name);
    }

    fn integer_name_for(&self, variable: Variable) -> Option<&str> {
        self.integer_names
            .get(&variable)
            .map(String::as_str)
            .filter(|name| name.len() <= 256)
    }

    /// Spells `pointer` as `name` where no structural spelling names it, when
    /// nothing named it that way yet.
    pub(crate) fn fallback_pointer_name(&mut self, pointer: &Address, name: String) {
        if self.recorded_pointers.len() < 128 {
            self.recorded_pointers
                .entry(pointer.clone())
                .or_insert(name);
        }
    }

    /// Spells the slice whose count is `count` as `name`, read at the
    /// recorded point `point` when there is one, `at(point, name)`, when
    /// nothing named it that way yet.
    pub(crate) fn fallback_slice_name(
        &mut self,
        slice: &crate::kernel::Pointer,
        point: Option<String>,
        name: String,
    ) {
        let Some(count) = slice
            .shared()
            .element_count_operand()
            .and_then(|count| count.written_input_view().variable())
        else {
            return;
        };
        let string = slice.program_type()
            == crate::kernel::ProgramType::SlicePointer(crate::kernel::SliceElement::Str);
        if self.recorded_slices.len() < 128
            && !self
                .recorded_slices
                .iter()
                .any(|(known, _, _, _)| known == count)
        {
            self.recorded_slices.push((*count, point, name, string));
        }
    }

    /// The recorded point and name [`Self::fallback_slice_name`] gave the
    /// slice counted by `count`, and whether that slice is a string slice.
    pub(crate) fn recorded_slice(&self, count: &Variable) -> Option<(Option<&str>, &str, bool)> {
        self.recorded_slices
            .iter()
            .find(|(known, _, _, _)| known == count)
            .map(|(_, point, name, string)| (point.as_deref(), name.as_str(), *string))
    }

    /// The spelling [`Self::fallback_slice_name`] gave the slice counted by
    /// `count`, `at(point, name)` or `name`, and whether that slice is a
    /// string slice.
    pub(crate) fn recorded_slice_name(&self, count: &Variable) -> Option<(String, bool)> {
        self.recorded_slice(count).map(|(point, name, string)| {
            (
                match point {
                    Some(point) => format!("at({point}, {name})"),
                    None => name.to_owned(),
                },
                string,
            )
        })
    }

    /// Records `value` under `name` for spellings that need a typed value,
    /// a memory range's base, when nothing current names it.
    pub(crate) fn fallback_value_name(&mut self, name: String, value: crate::kernel::ProgramValue) {
        if self.recorded_values.len() < 128 && !self.recorded_values.iter().any(|(n, _)| n == &name)
        {
            self.recorded_values.push((name, value));
        }
    }

    /// The naming tables extended by the typed state values.
    pub(crate) fn naming_with_state_values(
        &self,
    ) -> (
        Vec<crate::languages::interface::ImportedParameter>,
        Vec<crate::kernel::ProgramExpression>,
    ) {
        let (mut parameters, mut arguments) = self
            .naming
            .as_deref()
            .map(|tables| (tables.0.clone(), tables.1.clone()))
            .unwrap_or_default();
        let (more_parameters, more_arguments) = crate::surface::diagnostics::value_naming_tables(
            &self.recorded_values.iter().cloned().collect(),
        );
        parameters.extend(more_parameters);
        arguments.extend(more_arguments);
        (parameters, arguments)
    }

    /// Whether a read of `memory` is qualified by a recorded point rather
    /// than a report-local `<state A>`.
    pub(crate) fn names_memory(&self, memory: &SymbolicMemory) -> bool {
        self.source_memory_context(memory).is_some()
    }

    /// Names `variable` with `name` and its C type when nothing named it yet.
    pub(crate) fn fallback_source_name(
        &mut self,
        variable: Variable,
        name: String,
        interface_type: crate::kernel::ProgramType,
    ) {
        if let std::collections::hash_map::Entry::Vacant(entry) = self.source_names.entry(variable)
        {
            entry.insert(name);
            self.source_types.entry(variable).or_insert(interface_type);
        }
    }

    pub(crate) fn fallback_read_name(&mut self, read: (KernelMemoryRead, LoadKind), name: String) {
        self.source_read_names.entry(read).or_insert(name);
    }

    fn source_read_name_for(&self, cell: (KernelMemoryRead, LoadKind)) -> Option<&str> {
        self.source_read_names
            .get(&cell)
            .map(String::as_str)
            .filter(|name| name.len() <= 256)
    }

    /// Whether some variable is spelled `name` in source, so a printed
    /// binder must not take it.
    fn names_a_variable(&self, name: &str) -> bool {
        self.source_names.values().any(|source| source == name)
            || self.source_read_names.values().any(|source| source == name)
            || self.integer_names.values().any(|source| source == name)
    }

    /// Choose a name outside the existing binders and named free variables.
    fn push_binder(
        &self,
        scope: &mut Vec<(Variable, String)>,
        variable: Variable,
        written: Option<&str>,
    ) -> String {
        let available = |name: &str| {
            !scope.iter().any(|(_, bound)| bound == name) && !self.names_a_variable(name)
        };
        let name = match written.filter(|name| available(name)) {
            Some(name) => name.to_owned(),
            None => (scope.len()..)
                .map(|index| {
                    if index == 0 {
                        "k".into()
                    } else {
                        format!("k{index}")
                    }
                })
                .find(|name| available(name))
                .expect("finite binder scope"),
        };
        scope.push((variable, name.clone()));
        name
    }

    fn source_name_for(&self, variable: Variable) -> Option<&str> {
        self.source_names
            .get(&variable)
            .map(String::as_str)
            .filter(|name| name.len() <= 256)
    }

    /// A field name denotes the value currently held by that resource. The
    /// value's origin alone cannot name a field that was replaced or consumed.
    fn current_algebraic_field_name(
        &self,
        variable: Variable,
        term: &AlgebraicTerm,
    ) -> Option<String> {
        use crate::kernel::ResourceFieldValue;
        let holder = self.model_field_origin(variable)?.current_holder();
        let instance = self
            .current_state
            .as_ref()?
            .resource_instance_fields(holder.identity)?;
        let held = match instance.fields().get(holder.field_index)? {
            ResourceFieldValue::Algebraic(value) => value,
            ResourceFieldValue::Program(crate::kernel::ProgramValue::Parameter(value)) => {
                value.as_ref()
            }
            _ => return None,
        };
        if held != term {
            return None;
        }
        let owner = self.model_field_owner(&holder)?;
        Some(format!("{owner}.{}", holder.field))
    }

    fn variable_name(&mut self, variable: Variable, kind: &str) -> String {
        if let Some(name) = self.source_names.get(&variable) {
            return name.clone();
        }
        if let Some(name) = self.anonymous_names.get(&variable) {
            return name.clone();
        }
        let name = format!("{kind} {}", alphabetic_label(self.anonymous_names.len()));
        self.anonymous_names.insert(variable, name.clone());
        name
    }

    /// The label of this memory: an existing ordinal when an equal memory has
    /// already been labeled, otherwise the next one.
    fn label(&mut self, memory: &SymbolicMemory) -> Option<usize> {
        if let Some(index) = self.memory_identities.get(&memory.diagnostic_identity()) {
            return Some(*index);
        }
        if let Some(index) = self
            .memories
            .iter()
            .take(MAX_MEMORY_STATE_LABELS)
            .position(|labeled| labeled.same_storage_roots(memory) || labeled == memory)
        {
            return Some(index + 1);
        }
        let limit = if self.trace_labels {
            MAX_NODES
        } else {
            MAX_MEMORY_STATE_LABELS
        };
        if self.memories.len() >= limit {
            return None;
        }
        // Retaining the roots prevents identity reuse during this report.
        self.memories.push(memory.clone());
        self.memory_identities
            .insert(memory.diagnostic_identity(), self.memories.len());
        Some(self.memories.len())
    }

    /// The label of a read's memory: the memory's own label for the first
    /// read name it is read under, and a fresh label for each other one.
    fn read_label(&mut self, point: &crate::kernel::ProgramPoint) -> Option<usize> {
        let memory = self.label(point.seen_memory().memory())?;
        let key = (memory, point.read_version_id());
        if let Some(label) = self.read_labels.get(&key) {
            return Some(*label);
        }
        let claimed = self
            .read_names_per_memory
            .get(&memory)
            .copied()
            .unwrap_or(0);
        let label = if claimed == 0 {
            memory
        } else {
            let limit = if self.trace_labels {
                MAX_NODES
            } else {
                MAX_MEMORY_STATE_LABELS
            };
            if self.memories.len() >= limit {
                return Some(memory);
            }
            // The memory is the same; only the read name differs. Pushing it
            // again gives the read its own ordinal, while lookups by memory
            // still find the first one.
            self.memories.push(point.seen_memory().memory().clone());
            self.memories.len()
        };
        self.read_labels.insert(key, label);
        self.read_label_versions.insert(label, key);
        *self.read_names_per_memory.entry(memory).or_default() += 1;
        Some(label)
    }

    /// What tells a read-claimed label apart from the others over its
    /// memory, for the legend: the version point its reads are named at.
    /// Nothing for a memory read under one read name only.
    pub(super) fn read_label_note(&mut self, label: usize) -> Option<ReadLabelNote> {
        let (memory, version) = *self.read_label_versions.get(&label)?;
        if self
            .read_names_per_memory
            .get(&memory)
            .copied()
            .unwrap_or(0)
            < 2
        {
            return None;
        }
        let reads = match version {
            Some(id) => match self.definedness_point_context(id).0 {
                Some(point) => format!("reads named at version {point}"),
                None => "reads named at the current point's version".into(),
            },
            None => "reads named by the memory itself".into(),
        };
        Some(ReadLabelNote {
            same_memory_as: (label != memory).then_some(memory),
            reads,
        })
    }

    pub(crate) fn memory_state_name(&mut self, memory: &SymbolicMemory) -> String {
        self.label(memory).map_or_else(
            || "state<untracked>".to_owned(),
            |index| format!("state#{index}"),
        )
    }

    pub(crate) fn read_state_name(&mut self, point: &crate::kernel::ProgramPoint) -> String {
        self.read_label(point).map_or_else(
            || "state<untracked>".to_owned(),
            |index| format!("state#{index}"),
        )
    }
}

/// How the legend tells apart labels over one memory that reads name
/// differently.
pub(super) struct ReadLabelNote {
    /// The memory's own label, for a label only a read name sets apart.
    pub(super) same_memory_as: Option<usize>,
    /// The read name: the version point, or the memory itself.
    pub(super) reads: String,
}

/// A comparison of full pointers can carry more information than their
/// common address contains.
fn distinct_pointers_at_one_address(
    left: &crate::kernel::Pointer,
    right: &crate::kernel::Pointer,
) -> bool {
    left != right && left.address() == right.address()
}

pub(super) fn pointer_comparison_needs_source(proposition: &Proposition) -> bool {
    let Proposition::ConditionIs(condition, _) = proposition else {
        return false;
    };
    let Some([left, right]) = condition.producer_view().pointer_values() else {
        return false;
    };
    matches!((left.export(), right.export()), (Ok(left), Ok(right)) if distinct_pointers_at_one_address(&left, &right))
}

fn describe_pointer_comparison(address: &str, equality: bool) -> String {
    let relation = if equality { "equal" } else { "unequal" };
    format!("whether two pointers at `{address}` with different provenance are {relation}")
}

/// Whether the renderer spells `proposition` with no placeholder for an
/// unnamed value, pointer or state. Checked on a copy of `labels`, so asking
/// assigns no placeholder letters.
pub(crate) fn renders_exactly(proposition: &Proposition, labels: &MemoryStateLabels) -> bool {
    let mut trial = labels.clone();
    let before = trial.placeholders;
    let _ = render_proposition_labeled(proposition, &mut trial);
    trial.placeholders == before
}

impl MemoryStateLabels {
    /// Whether source rendering can start from this site's original names.
    /// These are the report-local namespaces the source printer can extend.
    pub(in crate::surface) fn has_fresh_source_labels(&self) -> bool {
        !typed_notation()
            && self.placeholders == 0
            && self.anonymous_names.is_empty()
            && self.unnamed_points.is_empty()
            && self.unknown_states.is_empty()
            && self.unnamed_pointers.is_empty()
    }

    pub(super) fn count_placeholder(&mut self) {
        self.placeholders += 1;
    }
}

/// Exact Click spelling for a bounded fact whose operands are named source
/// values. Historical reads require their own recorded state's names and an
/// explicit `at(...)`; unknown states and generated values do not qualify.
#[cfg(test)]
pub(crate) fn render_simple_click_fact_labeled(
    proposition: &Proposition,
    labels: &mut MemoryStateLabels,
) -> Option<String> {
    surface::render(proposition, labels)
}

fn alphabetic_label(mut index: usize) -> String {
    let mut letters = Vec::new();
    loop {
        letters.push((b'A' + (index % 26) as u8) as char);
        index /= 26;
        if index == 0 {
            break;
        }
        index -= 1;
    }
    letters.into_iter().rev().collect()
}

/// Identify the step the touch index names as the read's version.
/// Use report-wide labels even when no source spelling names the address.
pub(crate) fn render_read_resolution(
    resolution: &crate::kernel::ReadResolutionDiagnostic,
    labels: &mut MemoryStateLabels,
) -> String {
    let _typed = TypedNotationScope::enter();
    let query = render_proposition_labeled(
        &Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                [
                    MachineOperandView::Old(&resolution.read),
                    MachineOperandView::Old(&resolution.expected),
                ],
            ),
            true,
        ),
        labels,
    );
    let producer = labels.memory_state_name(resolution.producer.memory());
    let version = resolution
        .version
        .as_ref()
        .map(|memory| labels.memory_state_name(memory.memory()));
    let mut result = format!(
        "read-resolution check:\n    checked read equality: {query}\n    producer source: {producer}\n    touch-index version: {}{}",
        version.map(|at| format!("{at}: ")).unwrap_or_default(),
        resolution.reason
    );
    if let Some(value) = &resolution.recovered {
        let equality = render_proposition_labeled(
            &Proposition::Equal(
                Term::ProgramValue(value.clone().into()),
                Term::ProgramValue(
                    crate::kernel::StoredMachineTerm::new(
                        MachineIntegerType::UInt64,
                        resolution.expected.clone(),
                    )
                    .into(),
                ),
            ),
            labels,
        );
        result.push_str(&format!(
            "\n    recovered word equality: {equality}\n    equality check: {}",
            if resolution.equal {
                "proved"
            } else {
                "not proved"
            }
        ));
    } else {
        result.push_str("\n    recovered value: none\n    equality check: not attempted (no complete word recovered)");
    }
    result
}

/// One cell's address as a report names it: its source spelling when the
/// report's names give one, and otherwise its labelled address.
pub(crate) fn render_cell_address(pointer: &Address, labels: &mut MemoryStateLabels) -> String {
    let naming = labels.naming.clone();
    let (parameters, arguments) = naming
        .as_deref()
        .map_or((&[][..], &[][..]), |(p, a)| (p.as_slice(), a.as_slice()));
    crate::surface::diagnostics::diagnostic_source_cell(
        pointer,
        ParameterBinding::new(parameters, arguments),
    )
    .map(|source| format!("`{source}`"))
    .unwrap_or_else(|| {
        if typed_notation() {
            format!("address {}", labels.pointer_value_name(pointer))
        } else {
            format!("address `{}`", labels.unnamed_pointer(pointer))
        }
    })
}

pub(crate) fn render_memory_history_check(
    history: &super::MemoryHistoryDiagnostic,
    labels: &mut MemoryStateLabels,
) -> Option<String> {
    use crate::kernel::resource_tracker::{Change, OwnedResource};
    let explanation = &history.explanation;
    let (at, stop) = explanation.outcome.blocking_step()?;
    let OwnedResource::Cell {
        pointer: read,
        bytes,
    } = &explanation.resource
    else {
        return None;
    };
    let Change::Store { pointer: written } = &stop.change else {
        return None;
    };
    let at = at?;
    let written_bytes = history.written_bytes?;
    let written = render_cell_address(written, labels);
    let read = render_cell_address(read, labels);
    let seen_memory = at.seen_memory();
    let memory = seen_memory.memory();
    let retained_state = if typed_notation() {
        labels.memory_state_name(memory)
    } else {
        labels.state_phrase(memory)
    };
    let miss = history
        .store_search_miss
        .as_ref()
        .map(|miss| {
            format!(
                "\n    store search: {}",
                crate::surface::diagnostics::describe_store_separation_miss(
                    &miss.statement,
                    miss.cell.as_deref(),
                    &miss.fact,
                    miss.known_here,
                )
            )
        })
        .unwrap_or_default();
    Some(format!(
        "memory history without facts at the refusal stops at {retained_state}:\n    store: {} bytes at {written}\n    read range checked: {bytes} bytes at {read}{miss}\n    supplemental history explanation: equality and ownership facts at the refusal are not used by this walk, so a store the check itself crosses (by a quantified fact's guard, for one) can stop it; it does not say why the check failed",
        written_bytes,
    ))
}

/// Render one proposition without allowing its shape or attached states to
/// determine the size of the error message.
pub(crate) fn render_proposition(proposition: &Proposition) -> String {
    let mut labels = MemoryStateLabels::ambient();
    let mut text = render_proposition_labeled(proposition, &mut labels);
    text.push_str(&labels.trace_legend());
    text
}

type NamingTables = (
    Vec<crate::languages::interface::ImportedParameter>,
    Vec<crate::kernel::ProgramExpression>,
);

/// The naming tables of a state a report names, built on first use. A
/// report registers every recorded state it can cite, but a rendered term
/// reads only the few whose memory or point it mentions; building each
/// state's tables walks all of that state's locals.
#[derive(Clone)]
struct StateNaming(std::sync::Arc<StateNamingCell>);

struct StateNamingCell {
    tables: std::sync::OnceLock<std::sync::Arc<NamingTables>>,
    /// The state and the declarations its locals are named by, until the
    /// tables are built.
    source: Option<(ExecutionState, Option<std::sync::Arc<NamingTables>>)>,
}

#[cfg(test)]
thread_local! {
    /// How many states' naming tables this thread has built.
    static NAMING_TABLES_BUILT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn naming_tables_built() -> usize {
    NAMING_TABLES_BUILT.with(std::cell::Cell::get)
}

impl StateNaming {
    fn ready(tables: std::sync::Arc<NamingTables>) -> Self {
        Self(std::sync::Arc::new(StateNamingCell {
            tables: std::sync::OnceLock::from(tables),
            source: None,
        }))
    }

    /// `state`'s locals, each named by its declaration in `declarations`
    /// when one declares it.
    fn of_state(
        state: &ExecutionState,
        declarations: Option<std::sync::Arc<NamingTables>>,
    ) -> Self {
        Self(std::sync::Arc::new(StateNamingCell {
            tables: std::sync::OnceLock::new(),
            source: Some((state.clone(), declarations)),
        }))
    }

    fn get(&self) -> &std::sync::Arc<NamingTables> {
        self.0.tables.get_or_init(|| {
            #[cfg(test)]
            NAMING_TABLES_BUILT.with(|built| built.set(built.get() + 1));
            let (state, declarations) = self
                .0
                .source
                .as_ref()
                .expect("unbuilt naming tables keep their state");
            let declarations = declarations
                .as_deref()
                .map_or(&[][..], |(parameters, _)| parameters.as_slice());
            std::sync::Arc::new(
                crate::surface::diagnostics::local_naming_tables_with_declarations(
                    state,
                    declarations,
                ),
            )
        })
    }
}

/// Shared entry naming captured without walking parameters or memory. The
/// terminal proof state takes precedence; this preserves ambient names when
/// a search-only error is rendered after the verification session unwinds.
#[derive(Clone, Default)]
pub(crate) struct CapturedNaming(Option<EntryNaming>);

type EntryNaming = (
    SymbolicMemory,
    std::sync::Arc<NamingTables>,
    Option<crate::kernel::program_point::ProgramPointId>,
);

impl std::fmt::Debug for CapturedNaming {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CapturedNaming")
            .field("present", &self.0.is_some())
            .finish()
    }
}

impl PartialEq for CapturedNaming {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some((_, left, _)), Some((_, right, _))) => std::sync::Arc::ptr_eq(left, right),
            _ => false,
        }
    }
}

impl Eq for CapturedNaming {}

impl CapturedNaming {
    pub(crate) fn capture() -> Self {
        Self(AMBIENT_ENTRY.with(|entry| entry.borrow().clone()))
    }

    pub(crate) fn register_if_missing(&self, labels: &mut MemoryStateLabels) {
        if labels.naming.is_some() {
            return;
        }
        let Some((memory, tables, id)) = &self.0 else {
            return;
        };
        labels.register_naming(ParameterBinding::new(&tables.0, &tables.1));
        labels.naming = Some(tables.clone());
        if labels.source_memories.len() < MAX_MEMORY_STATE_LABELS
            && !labels
                .source_memories
                .iter()
                .any(|(_, point, _)| point == ENTRY_POINT)
        {
            let tables = StateNaming::ready(tables.clone());
            if let Some(id) = id {
                labels
                    .source_points
                    .insert(*id, (ENTRY_POINT.into(), tables.clone()));
            }
            labels
                .source_memories
                .push((memory.clone(), ENTRY_POINT.into(), tables));
        }
    }
}

/// Whether `memory` is the initial memory, or it with cells seeded from it:
/// either holds exactly the values memory had before the code ran. A bounded
/// walk, done only while printing a failure.
fn is_entry_memory(memory: &SymbolicMemory) -> bool {
    let mut current = memory.clone();
    for _ in 0..8 {
        if current.is_initial_diagnostic_memory() {
            return true;
        }
        let edge = match current.diagnostic_construction() {
            Some(crate::kernel::MemoryConstructionKind::Transition(edge)) => edge.clone(),
            Some(_) => return false,
            None => match crate::kernel::intern_memory_ref(&current).derivation() {
                Some(edge) => edge,
                None => return false,
            },
        };
        let crate::kernel::MemoryDerivation::CellsSeeded { base, .. } = edge.as_ref() else {
            return false;
        };
        current = base.memory().clone();
    }
    false
}

/// The recorded point a read of the function's entry memory names; it
/// spells as `old(...)`.
pub(crate) const ENTRY_POINT: &str = "function.entry";

thread_local! {
    /// The parameters of the C function being verified and their entry
    /// values. Diagnostics only: nothing reads it to decide a proof.
    static AMBIENT_NAMING: std::cell::RefCell<Option<std::sync::Arc<NamingTables>>> =
        const { std::cell::RefCell::new(None) };
    /// That function's entry memory, so a read of it spells as `old(...)`.
    /// One retained handle per verified function; diagnostics only.
    static AMBIENT_ENTRY: std::cell::RefCell<Option<EntryNaming>> =
        const { std::cell::RefCell::new(None) };
    /// Set while a `--trace-proof` trace is rendered: traces keep their
    /// typed notation, which names each read's width and state.
    static TYPED_NOTATION: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

thread_local! {
    // Source names retained by the linked interface, also used when raising
    // a library pointer back to a Surface term.
    static C_LIBRARY_POINTERS: std::cell::RefCell<BTreeMap<Variable, (String, crate::kernel::ProgramType)>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

pub(in crate::surface) struct CLibraryPointerNames(
    BTreeMap<Variable, (String, crate::kernel::ProgramType)>,
);

/// The library values' names in scope where a failure arose, kept with the
/// failure: its report is rendered after verification returns, when the
/// names are no longer entered, and must still spell `stdout` as `stdout`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct CapturedCLibraryPointers(
    BTreeMap<Variable, (String, crate::kernel::ProgramType)>,
);

impl CapturedCLibraryPointers {
    /// The names entered now, when there are any.
    pub(in crate::surface) fn capture() -> Option<Self> {
        let pointers = C_LIBRARY_POINTERS.with(|names| names.borrow().clone());
        (!pointers.is_empty()).then_some(Self(pointers))
    }

    /// Enters the captured names until the returned guard drops.
    pub(in crate::surface) fn enter(&self) -> CLibraryPointerNames {
        CLibraryPointerNames(C_LIBRARY_POINTERS.replace(self.0.clone()))
    }
}

impl CLibraryPointerNames {
    pub(in crate::surface) fn enter(file: &crate::surface::ClickFile) -> Self {
        let pointers = file
            .c_library_values
            .iter()
            .filter_map(|(name, declaration)| {
                let ProgramValue::Pointer(pointer) = declaration.linked_value.as_ref()? else {
                    return None;
                };
                let crate::kernel::AddressBase::Symbolic(variable) = pointer.address().base else {
                    return None;
                };
                Some((variable, (name.clone(), pointer.program_type())))
            })
            .collect();
        Self(C_LIBRARY_POINTERS.replace(pointers))
    }
}

impl Drop for CLibraryPointerNames {
    fn drop(&mut self) {
        C_LIBRARY_POINTERS.replace(std::mem::take(&mut self.0));
    }
}

pub(in crate::surface) fn c_library_pointer_name(
    pointer: &crate::kernel::Address,
) -> Option<(String, crate::kernel::ProgramType)> {
    let crate::kernel::AddressBase::Symbolic(variable) = pointer.base else {
        return None;
    };
    if variable.producer() != Some(crate::kernel::Producer::CLibraryValue) {
        return None;
    }
    C_LIBRARY_POINTERS.with(|names| names.borrow().get(&variable).cloned())
}

/// Starts verifying a C function whose parameters hold `arguments` in the
/// memory `entry`.
pub(crate) fn enter_ambient_naming(
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
) {
    let tables = std::sync::Arc::new((
        parameter_binding.parameters.to_vec(),
        parameter_binding.arguments.to_vec(),
    ));
    AMBIENT_NAMING.with(|naming| *naming.borrow_mut() = Some(tables.clone()));
    AMBIENT_ENTRY.with(|slot| {
        *slot.borrow_mut() = Some((entry.memory().clone(), tables, entry.observation_point_id()))
    });
}

/// The function last checked, its parameters and entry memory, kept with a
/// returned error so its report spells reads as `old(...)` and parameters by
/// name wherever it is rendered.
#[derive(Clone, Default)]
pub(in crate::surface) struct CapturedAmbientNaming {
    naming: Option<std::sync::Arc<NamingTables>>,
    entry: Option<EntryNaming>,
}

impl CapturedAmbientNaming {
    pub(in crate::surface) fn capture() -> Self {
        Self {
            naming: AMBIENT_NAMING.with(|slot| slot.borrow().clone()),
            entry: AMBIENT_ENTRY.with(|slot| slot.borrow().clone()),
        }
    }

    /// Makes this the naming in force and returns the one it replaced.
    pub(in crate::surface) fn install(self) -> Self {
        Self {
            naming: AMBIENT_NAMING.replace(self.naming),
            entry: AMBIENT_ENTRY.replace(self.entry),
        }
    }
}

pub(crate) fn clear_ambient_naming() {
    AMBIENT_NAMING.with(|naming| *naming.borrow_mut() = None);
    AMBIENT_ENTRY.with(|slot| *slot.borrow_mut() = None);
    crate::surface::diagnostics::clear_ambient_object_fields();
}

/// The source declaration supplies nominal layout metadata even when a
/// diagnostic's current-state naming table contains only kernel types.
pub(in crate::surface) fn ambient_source_parameter(
    name: &str,
) -> Option<crate::languages::interface::ImportedParameter> {
    AMBIENT_NAMING.with(|slot| {
        slot.borrow()
            .as_ref()?
            .0
            .iter()
            .find(|parameter| parameter.name() == name)
            .cloned()
    })
}

/// While alive, propositions render in the typed trace notation.
pub(crate) struct TypedNotationScope(bool);

impl TypedNotationScope {
    pub(crate) fn enter() -> Self {
        Self(TYPED_NOTATION.with(|typed| typed.replace(true)))
    }
}

impl Drop for TypedNotationScope {
    fn drop(&mut self) {
        TYPED_NOTATION.with(|typed| typed.set(self.0));
    }
}

pub(super) fn typed_notation() -> bool {
    TYPED_NOTATION.with(std::cell::Cell::get)
}

/// A bounded view of one exact resource representation for a proof trace.
#[cfg(test)]
pub(crate) fn render_resource_fact(fact: &ResourceFact) -> String {
    let mut labels = MemoryStateLabels::default();
    render_resource_fact_labeled(fact, &mut labels)
}

pub(crate) fn render_resource_fact_labeled(
    fact: &ResourceFact,
    labels: &mut MemoryStateLabels,
) -> String {
    labels.trace_labels = true;
    let mut renderer = Renderer {
        output: String::with_capacity(128),
        nodes: 0,
        depth: 0,
        truncated: false,
        labels,
        bound_names: Vec::new(),
        trace_facts: true,
    };
    match fact {
        ResourceFact::Own(resource @ Resource::ConditionalMutexGuard(_), _) => {
            renderer.resource(resource)
        }
        ResourceFact::Own(resource, quantity) => {
            renderer.push("owns ");
            renderer.resource(resource);
            renderer.push(" x ");
            renderer.bitvector_operand(quantity.operand_view());
        }
        ResourceFact::View(resource) => {
            renderer.push("views ");
            renderer.resource(resource);
        }
    }
    if renderer.truncated {
        renderer.output.push('…');
    }
    renderer.output
}

/// Resource facts follow the same source/typed policy as propositions.
pub(crate) fn render_resource_fact_spelled(
    fact: &ResourceFact,
    labels: &mut MemoryStateLabels,
) -> String {
    if typed_notation() {
        render_resource_fact_labeled(fact, labels)
    } else {
        surface::source_resource_fact(fact, labels)
    }
}

pub(in crate::surface) fn render_resource_fact_diagnostic(
    fact: &ResourceFact,
    binding: ParameterBinding<'_>,
) -> String {
    let mut labels = MemoryStateLabels::naming(binding);
    let mut text = render_resource_fact_spelled(fact, &mut labels);
    text.push_str(&labels.trace_legend());
    text
}

pub(in crate::surface) fn render_resource_facts_diagnostic(
    facts: &[ResourceFact],
    binding: ParameterBinding<'_>,
) -> String {
    let mut labels = MemoryStateLabels::naming(binding);
    let mut text = crate::surface::diagnostics::describe_bounded_list(facts, |fact| {
        render_resource_fact_spelled(fact, &mut labels)
    });
    text.push_str(&labels.trace_legend());
    text
}

/// A resource list spelled with the report's own label set and no legend, so
/// a placeholder in a hidden record (`record { first.v: <unnamed A> }`) is the
/// same value the report's pure facts call `<unnamed A>`. The caller appends
/// the shared legend once.
pub(in crate::surface) fn render_resource_facts_labeled(
    facts: &[ResourceFact],
    labels: &mut MemoryStateLabels,
) -> String {
    crate::surface::diagnostics::describe_bounded_list(facts, |fact| {
        render_resource_fact_spelled(fact, labels)
    })
}

/// One instance of `name` with its hidden record in the source spelling a
/// resource list uses, `pair(p) record { first.v: <unnamed A> }`; `None` when
/// the schema is a resource's own declared fields.
pub(in crate::surface) fn render_hidden_record_instance_labeled(
    instance: &crate::kernel::ResourceInstance,
    labels: &mut MemoryStateLabels,
) -> Option<String> {
    let record =
        surface::source_hidden_record(instance.schema().fields(), instance.fields(), labels)?;
    let application = surface::source_resource(
        &crate::kernel::Resource::Composite {
            name: instance.name().to_owned(),
            arguments: instance.arguments().clone(),
        },
        labels,
    );
    Some(format!("{application} {record}"))
}

pub(in crate::surface) fn render_resource_diagnostic(
    resource: &Resource,
    binding: ParameterBinding<'_>,
) -> String {
    let mut labels = MemoryStateLabels::naming(binding);
    let mut text = if typed_notation() {
        let fact = render_resource_fact_labeled(&ResourceFact::View(resource.clone()), &mut labels);
        fact.strip_prefix("views ").unwrap_or(&fact).to_owned()
    } else {
        surface::source_resource(resource, &mut labels)
    };
    text.push_str(&labels.trace_legend());
    text
}

/// One proposition display policy for facts, requirements, and goals.
/// Ordinary verifier errors spell every proposition in Click or source
/// syntax (`surface::source`). A `--trace-proof` trace uses source spelling
/// only when it preserves the checked identities; otherwise its typed
/// renderer names each read's width, state, and address with report-local
/// labels.
pub(crate) fn render_proposition_labeled(
    proposition: &Proposition,
    labels: &mut MemoryStateLabels,
) -> String {
    if !typed_notation() {
        return surface::source(proposition, labels);
    }
    labels.trace_labels = true;
    surface::display(proposition, labels)
        .unwrap_or_else(|| render_kernel_fact(proposition, labels, true))
}

pub(in crate::surface) fn render_view_separation_goal(
    proposition: &Proposition,
    labels: &mut MemoryStateLabels,
) -> String {
    if !typed_notation()
        && let Proposition::ResourceSeparate { left, right } = proposition
    {
        return surface::source_separation(left, right, labels);
    }
    render_proposition_labeled(proposition, labels)
}

/// Lower-level renderer tests exercise the bounded notation directly.
#[cfg(test)]
pub(crate) fn render_internal_proposition_labeled(
    proposition: &Proposition,
    labels: &mut MemoryStateLabels,
) -> String {
    render_kernel_fact(proposition, labels, false)
}

#[cfg(test)]
pub(crate) fn render_trace_fact_labeled(
    proposition: &Proposition,
    labels: &mut MemoryStateLabels,
) -> String {
    let _typed = crate::surface::proof_diagnostics::render::TypedNotationScope::enter();
    render_proposition_labeled(proposition, labels)
}

fn render_kernel_fact(
    proposition: &Proposition,
    labels: &mut MemoryStateLabels,
    trace_facts: bool,
) -> String {
    let mut renderer = Renderer {
        output: String::with_capacity(1024),
        nodes: 0,
        depth: 0,
        truncated: false,
        labels,
        bound_names: Vec::new(),
        trace_facts,
    };
    renderer.proposition(proposition);
    if renderer.truncated {
        const SUFFIX: &str = "\n… <proof proposition truncated>";
        let limit = MAX_BYTES.saturating_sub(SUFFIX.len());
        let mut end = limit.min(renderer.output.len());
        while end > 0 && !renderer.output.is_char_boundary(end) {
            end -= 1;
        }
        renderer.output.truncate(end);
        renderer.output.push_str(SUFFIX);
    }
    renderer.output
}

/// Render one exact-arithmetic term under the same bounds.
///
/// An `IntegerTerm` can hold a pure-function application or an algebraic
/// elimination, so its `Debug` reaches the same datatype schemas a
/// proposition's does.
pub(crate) fn render_integer_term(term: &IntegerTerm) -> String {
    render_integer_term_labeled(term, &mut MemoryStateLabels::ambient())
}

/// One exact-arithmetic term under the report's labels.
pub(crate) fn render_integer_term_labeled(
    term: &IntegerTerm,
    labels: &mut MemoryStateLabels,
) -> String {
    surface::integer(term, labels)
}

/// Describe a captured compound word with the Surface printer's binder and point scopes.
pub(in crate::surface) fn render_machine_word(
    word: MachineOperandView<'_>,
    format: MachineIntegerType,
    binding: ParameterBinding<'_>,
) -> String {
    surface::source_machine_word(word, format, &mut MemoryStateLabels::naming(binding))
}

/// Render `left operator right` under one set of labels, so two distinct
/// unnamed values on the two sides are told apart and one value read on both
/// sides keeps one name. Rendering each side on its own restarts the labels
/// and spells a model at the loop head and the rebound model alike.
pub(crate) fn render_integer_comparison(
    left: &IntegerTerm,
    operator: &str,
    right: &IntegerTerm,
) -> String {
    let mut labels = MemoryStateLabels::ambient();
    let left = surface::integer(left, &mut labels);
    let right = surface::integer(right, &mut labels);
    format!("{left} {operator} {right}")
}

/// Describe a refused Integer capture: which written subterm carries an
/// evaluation condition, and which condition the proof context is missing.
pub(crate) fn describe_spec_capture_refusal(refusal: &SpecCaptureRefusal) -> String {
    describe_spec_capture_refusal_labeled(refusal, &mut MemoryStateLabels::ambient())
}

pub(crate) fn describe_spec_capture_refusal_labeled(
    refusal: &SpecCaptureRefusal,
    labels: &mut MemoryStateLabels,
) -> String {
    match refusal {
        SpecCaptureRefusal::Message(message) => message.clone(),
        SpecCaptureRefusal::Undischarged {
            subterm,
            proposition,
        } => format!(
            "{} denotes this value only where `{}` holds, and that is not available here",
            subterm.describe(),
            render_proposition_labeled(proposition, labels)
        ),
    }
}

struct Renderer<'a> {
    output: String,
    nodes: usize,
    depth: usize,
    truncated: bool,
    labels: &'a mut MemoryStateLabels,
    bound_names: Vec<(Variable, String)>,
    trace_facts: bool,
}

impl Renderer<'_> {
    fn variable_name(&mut self, variable: Variable, kind: &str) -> String {
        self.bound_names
            .iter()
            .rev()
            .find(|(bound, _)| *bound == variable)
            .map(|(_, name)| name.clone())
            .unwrap_or_else(|| self.labels.variable_name(variable, kind))
    }

    fn fmt(&mut self, arguments: std::fmt::Arguments<'_>) {
        struct Sink<'a, 'b>(&'a mut Renderer<'b>);
        impl std::fmt::Write for Sink<'_, '_> {
            fn write_str(&mut self, value: &str) -> std::fmt::Result {
                self.0.push(value);
                if self.0.truncated {
                    Err(std::fmt::Error)
                } else {
                    Ok(())
                }
            }
        }
        let _ = Sink(self).write_fmt(arguments);
    }
    fn push(&mut self, text: &str) {
        if self.truncated {
            return;
        }
        let remaining = MAX_BYTES.saturating_sub(self.output.len());
        if text.len() <= remaining {
            self.output.push_str(text);
            return;
        }
        let mut end = remaining.min(text.len());
        while end > 0 && !text.is_char_boundary(end) {
            end -= 1;
        }
        self.output.push_str(&text[..end]);
        self.truncated = true;
    }

    fn visit(&mut self) -> bool {
        if self.truncated {
            return false;
        }
        self.nodes = self.nodes.saturating_add(1);
        if self.nodes > MAX_NODES || self.depth >= MAX_DEPTH {
            self.truncated = true;
            self.push("…");
            return false;
        }
        true
    }

    fn proposition(&mut self, proposition: &Proposition) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        match proposition {
            Proposition::VolatileAccess(event) => {
                let operation = match event.kind {
                    crate::kernel::VolatileAccessKind::Read => "read",
                    crate::kernel::VolatileAccessKind::Write => "write",
                };
                self.fmt(format_args!("volatile-{operation}-event#{}(", event.id.0));
                self.pointer(&event.pointer);
                self.push(", ");
                self.stored_cvalue(event.value.retained());
                self.push(")");
            }
            Proposition::Equal(left, right) => self.binary_term(left, " = ", right),
            Proposition::SequenceMembership { element, .. } => {
                self.stored_cvalue(element.retained());
                self.push(" in sequence(<bounded opaque value>)");
            }
            Proposition::ConditionIs(condition, value) => {
                self.condition_operand(condition.producer_view());
                self.push(if *value { " is true" } else { " is false" });
            }
            Proposition::Predicate { name, arguments } => {
                if let Some(surface) =
                    crate::surface::proof::program_termination::predicate_spelling(name)
                {
                    self.push(&crate::surface::printing::source_click_proposition(
                        &surface,
                    ));
                    self.depth -= 1;
                    return;
                }
                // Type evidence about a pointer is written `is_a<T>(p)`.
                if let (Some(spelling), [pointer]) = (
                    crate::kernel::object_type_predicate_spelling(name),
                    arguments.as_slice(),
                ) {
                    self.push("is_a<");
                    self.push(spelling);
                    self.push(">(");
                    self.term(pointer);
                    self.push(")");
                    self.depth -= 1;
                    return;
                }
                if name == &format!("{}1", crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX)
                    && let [origin, start, end] = arguments.as_slice()
                {
                    self.push("subobject bounds of ");
                    self.term(origin);
                    self.push(" cover bytes [");
                    self.term(start);
                    self.push(", ");
                    self.term(end);
                    self.push(")");
                    self.depth -= 1;
                    return;
                }
                self.push("predicate ");
                self.push(name);
                self.push("(");
                self.terms(arguments);
                self.push(")");
            }
            Proposition::And(left, right) => self.binary_prop(left, " ∧ ", right),
            Proposition::Or(left, right) => self.binary_prop(left, " ∨ ", right),
            Proposition::Implies(left, right) => self.binary_prop(left, " ⇒ ", right),
            Proposition::Not(body) => {
                self.push("¬(");
                self.proposition(body);
                self.push(")");
            }
            Proposition::ForAll {
                var,
                sort,
                body,
                name,
            } => {
                // The binder's written name, where the quantifier kept one.
                let name = match name.as_str() {
                    Some(name) => name.to_owned(),
                    None => self.variable_name(**var, "bound"),
                };
                self.fmt(format_args!("∀{name}:"));
                self.sort(sort);
                self.push(". ");
                self.bound_names.push((**var, name));
                self.proposition(body);
                self.bound_names.pop();
            }
            Proposition::Exists {
                name,
                var,
                sort,
                body,
            } => {
                let binder = if name.is_empty() {
                    self.variable_name(**var, "bound")
                } else {
                    name.clone()
                };
                self.fmt(format_args!("∃{binder}:"));
                self.sort(sort);
                self.push(". ");
                self.bound_names.push((**var, binder));
                self.proposition(body);
                self.bound_names.pop();
            }
            Proposition::MemoryLoadable {
                memory,
                base,
                bytes,
                wide,
                ..
            } => {
                self.push("viewable(memory=");
                self.memory(memory);
                self.push(", base=");
                self.pointer(base);
                self.push(if *wide {
                    ", bytes:uint64="
                } else {
                    ", bytes:uint32="
                });
                self.bitvector_operand(bytes.operand_view());
                self.push(")");
            }
            Proposition::MemoryCanStore {
                memory,
                pointer,
                byte_width,
                ..
            } => {
                self.push("can-store(memory=");
                self.memory(memory);
                self.push(", pointer=");
                self.pointer(pointer);
                self.fmt(format_args!(", bytes={byte_width})"));
            }
            Proposition::MemoryReadDefined {
                at,
                memory,
                pointer,
                ..
            } => {
                self.push("defined-read(");
                if let Some(id) = at {
                    let (point, _) = self.labels.definedness_point_context(*id);
                    self.push(point.as_deref().unwrap_or("current"));
                    self.push(", ");
                }
                self.memory(memory);
                self.push(", ");
                self.pointer(pointer);
                self.push(")");
            }
            Proposition::MemoryLoads {
                memory,
                pointer,
                outcome,
                ..
            } => {
                self.push("memory-load(memory=");
                self.memory(memory);
                self.push(", pointer=");
                self.pointer(pointer);
                self.push(", outcome=");
                self.outcome(outcome);
                self.push(")");
            }
            Proposition::ResourceSeparate { left, right } => {
                self.resource(left);
                self.push(" separate ");
                self.resource(right);
            }
            Proposition::ResourceViewable {
                memory, resource, ..
            } => {
                self.push("viewable(");
                self.resource(resource);
                self.push(" in ");
                self.memory(memory);
                self.push(")");
            }
            Proposition::ResourceContains { parent, child } => {
                self.resource(parent);
                self.push(" contains ");
                self.resource(child);
            }
            Proposition::ResourceComposition(context) => self.resource_composition(context),
            Proposition::ProgramExpressionEvaluates {
                state,
                expression: _,
                outcome,
            } => {
                self.push("expression-evaluates(state=");
                self.state(state);
                self.push(", expression=<C expression>, outcome=");
                self.outcome(outcome);
                self.push(")");
            }
            Proposition::ProgramConditionEvaluates {
                state,
                condition: _,
                outcome,
            } => {
                self.push("condition-evaluates(state=");
                self.state(state);
                self.push(", condition=<C condition>, outcome=");
                self.condition_outcome(outcome);
                self.push(")");
            }
            Proposition::ProgramStatementVerifies {
                state,
                statement: _,
                outcome,
            } => {
                self.push("statement-");
                self.push(
                    if matches!(proposition, Proposition::ProgramStatementVerifies { .. }) {
                        "verifies"
                    } else {
                        "executes"
                    },
                );
                self.push("(state=");
                self.state(state);
                self.push(", statement=<C statement>, outcome=");
                self.statement_outcome(outcome);
                self.push(")");
            }
            Proposition::ProgramFunctionVerifies {
                state,
                function: _,
                arguments,
                outcome,
            } => {
                self.push("function-call(state=");
                self.state(state);
                self.fmt(format_args!(
                    ", function=<C function>, args={}, outcome=",
                    arguments.len()
                ));
                self.function_outcome(outcome);
                self.push(")");
            }
            Proposition::ProgramFunctionPartiallySatisfiesSpecification { .. } => {
                self.push("function-partially-satisfies(<C function specification>)")
            }
        }
        self.depth -= 1;
    }

    fn sort(&mut self, sort: &Sort) {
        match sort {
            Sort::Algebraic(ty) => {
                self.push(&ty.name);
                self.algebraic_type_arguments(&ty.arguments);
            }
            _ => self.fmt(format_args!("{sort:?}")),
        }
    }

    fn algebraic_type_arguments(&mut self, arguments: &[AlgebraicValueType]) {
        if arguments.is_empty() {
            return;
        }
        self.push("<");
        for (index, argument) in arguments.iter().enumerate() {
            if self.truncated {
                break;
            }
            if index > 0 {
                self.push(", ");
            }
            self.algebraic_value_type(argument);
        }
        self.push(">");
    }

    fn algebraic_value_type(&mut self, ty: &AlgebraicValueType) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        match ty {
            AlgebraicValueType::Parameter(name) => self.push(name),
            AlgebraicValueType::ObjectPointer(_, class) => {
                self.push(&format!("{}*", class.spelling()))
            }
            AlgebraicValueType::Program(ty) => self.fmt(format_args!("{ty:?}")),
            AlgebraicValueType::Integer => self.push("Integer"),
            AlgebraicValueType::Algebraic { name, arguments } => {
                self.push(name);
                self.algebraic_type_arguments(arguments);
            }
        }
        self.depth -= 1;
    }

    fn binary_prop(&mut self, left: &Proposition, op: &str, right: &Proposition) {
        self.push("(");
        self.proposition(left);
        self.push(op);
        self.proposition(right);
        self.push(")");
    }
    fn binary_term(&mut self, left: &Term, op: &str, right: &Term) {
        self.term(left);
        self.push(op);
        self.term(right);
    }
    fn terms(&mut self, terms: &[Term]) {
        for (index, term) in terms.iter().enumerate() {
            if self.truncated {
                break;
            }
            if index > 0 {
                self.push(", ");
            }
            self.term(term);
        }
    }
    fn term(&mut self, term: &Term) {
        if !self.visit() {
            return;
        }
        match term {
            Term::Condition(c) => self.condition_operand(c.producer_view()),
            Term::Bitvector32(v) => self.bitvector_operand(v.operand_view()),
            Term::Integer(i) => {
                if let Some(observation) = i
                    .root()
                    .and_then(crate::kernel::KernelTerm::exact_shared_integer_observation)
                {
                    self.integer_observation(&observation);
                } else {
                    self.integer(i.old_form());
                }
            }
            Term::PointerOffset(o) => self.offset(o.root()),
            Term::ProgramValue(v) => self.stored_cvalue(v.retained()),
            Term::ArrayReadPoint(point) => self.memory(point.seen_memory().memory()),
            Term::ExecutionState(s) => self.state(s),
            Term::Sequence(_) => self.push("sequence(<bounded opaque value>)"),
            Term::Algebraic(value) => self.algebraic(value.old_form()),
        }
    }

    /// Renders an algebraic term in its source spelling: a constructor, a pure
    /// function application, an elimination, or a binder.
    ///
    /// The datatype's declaration graph is deliberately not rendered. An
    /// `AlgebraicTerm` carries the whole instantiated `AlgebraicSchemas` so the
    /// kernel can check formation without trusting surface names, and printing
    /// that structure repeats every variant of every reachable family for each
    /// occurrence of a value. The type's own name is what a reader needs.
    fn algebraic(&mut self, term: &AlgebraicTerm) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        match &term.node {
            AlgebraicTermNode::Variable(variable) => {
                let name = if self.bound_names.iter().any(|(bound, _)| bound == variable)
                    || self.labels.source_name_for(*variable).is_some()
                {
                    self.variable_name(*variable, "value")
                } else {
                    self.labels
                        .current_algebraic_field_name(*variable, term)
                        .unwrap_or_else(|| self.variable_name(*variable, "value"))
                };
                self.fmt(format_args!("{name}:{}", term.algebraic_type.name))
            }
            AlgebraicTermNode::MemoryLoad {
                point: memory,
                pointer,
            } => self.bitvector(&AlgebraicTermNode::memory_load_carrier(
                memory,
                pointer,
                &term.algebraic_type,
            )),
            AlgebraicTermNode::Constructor { variant, fields } => {
                self.fmt(format_args!("{}::{variant}", term.algebraic_type.name));
                if !fields.is_empty() {
                    self.push("(");
                    for (index, field) in fields.iter().enumerate() {
                        if self.truncated {
                            break;
                        }
                        if index > 0 {
                            self.push(", ");
                        }
                        self.algebraic_value(field);
                    }
                    self.push(")");
                }
            }
            AlgebraicTermNode::If {
                condition,
                then_term,
                else_term,
            } => {
                self.push("if(");
                self.condition_operand(condition.producer_view());
                self.push(", ");
                self.algebraic(then_term);
                self.push(", ");
                self.algebraic(else_term);
                self.push(")");
            }
            AlgebraicTermNode::Match { scrutinee, arms } => {
                self.push("match ");
                self.algebraic(scrutinee);
                self.push(" { ");
                for (index, arm) in arms.iter().enumerate() {
                    if self.truncated {
                        break;
                    }
                    if index > 0 {
                        self.push(", ");
                    }
                    self.push(&arm.variant);
                    self.push(" => ");
                    self.algebraic(&arm.body);
                }
                self.push(" }");
            }
            AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
                self.push(name);
                self.push("(");
                self.pure_arguments(arguments);
                self.push(")");
            }
        }
        self.depth -= 1;
    }

    fn algebraic_value(&mut self, value: &AlgebraicValue) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        match value {
            AlgebraicValue::Program(value) => self.cvalue(value),
            AlgebraicValue::Integer(value) => self.integer(value),
            AlgebraicValue::Algebraic(value) => self.algebraic(value),
        }
        self.depth -= 1;
    }

    fn pure_arguments(&mut self, arguments: &[PureFunctionArgument]) {
        for (index, argument) in arguments.iter().enumerate() {
            if self.truncated {
                break;
            }
            if index > 0 {
                self.push(", ");
            }
            self.pure_argument(argument);
        }
    }

    fn pure_argument(&mut self, argument: &PureFunctionArgument) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        match argument {
            PureFunctionArgument::Value(value) => self.cvalue(value),
            PureFunctionArgument::SharedMachine(value) => {
                self.fmt(format_args!("{}(", value.ty().name()));
                self.bitvector_operand(value.operand_view());
                self.push(")");
            }
            PureFunctionArgument::Integer(value) => self.integer_shared(value),
            PureFunctionArgument::Algebraic(value) => self.algebraic(value),
            // The state identity is printed, not elided. A goal that
            // compares the same pure function at two states -- a loop
            // invariant about a sequence, or a ranking measure's pre and post
            // -- differs only in this argument's memory, so eliding it
            // rendered `count(a) < count(a)`: a reader could not tell the two
            // sides apart, and a true goal read as a false one.
            PureFunctionArgument::ArrayRef {
                point: memory,
                pointer,
                element_type,
            } => {
                if self.trace_facts {
                    self.fmt(format_args!(
                        "array-ref<{}>(",
                        crate::kernel::program_type_spelling(*element_type)
                    ));
                } else {
                    self.push("array-ref(");
                }
                // An array read at no state shows its pointer alone.
                if let Some(memory) = memory {
                    self.memory(memory.seen_memory().memory());
                    self.push(", ");
                }
                self.cvalue(pointer);
                self.push(")");
            }
        }
        self.depth -= 1;
    }
    fn condition_operand(&mut self, view: BooleanOperandView<'_>) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        self.condition_body(view);
        self.depth -= 1;
    }

    fn condition_body(&mut self, view: BooleanOperandView<'_>) {
        if let Some(value) = view.constant() {
            self.push(if value { "true" } else { "false" });
            return;
        }
        if let Some(name) = view.call_name() {
            self.push(name);
            self.push("(...)");
            return;
        }
        if let Some([guard, yes, no]) = view.conditional() {
            self.push("if ");
            self.condition_operand(guard);
            self.push(" { ");
            self.condition_operand(yes);
            self.push(" } else { ");
            self.condition_operand(no);
            self.push(" }");
            return;
        }
        if let Some([a, b]) = view.equality() {
            self.push("bool(");
            self.condition_operand(a);
            self.push(" = ");
            self.condition_operand(b);
            self.push(")");
            return;
        }
        if let Some(variable) = view.variable() {
            let name = self.variable_name(*variable, "condition");
            self.push(&name);
            return;
        }
        if let Some((operator, [a, b])) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(view)
        {
            let symbol = crate::surface::ComparisonOperator::from(operator).symbol();
            self.push("integer-condition(");
            self.integer_shared(&a);
            self.push(" ");
            self.push(if symbol == "==" { "=" } else { symbol });
            self.push(" ");
            self.integer_shared(&b);
            self.push(")");
            return;
        }
        // Definedness of a partial machine operation is the condition a
        // capture or evaluation refusal most often names, so print the
        // operation instead of a placeholder.
        if let Some((format, operation, operands)) = view.overflow() {
            self.overflow_condition_bv(operands, format.name(), operation.program_symbol());
            return;
        }
        if let Some((format, relation, operands)) = view.comparison() {
            let operator = BitvectorComparisonOp::Compare(format, relation);
            let symbol = if relation == CompareRelation::Equal {
                "="
            } else {
                relation.program_symbol()
            };
            self.binary_condition_bv(
                operands.map(Self::written_machine_view),
                &format!("{} {symbol}", operator.operand_type()),
            );
            return;
        }
        if let Some([a, b]) = view.written_algebraic_equality() {
            self.algebraic(a);
            self.push(" = ");
            self.algebraic(b);
            return;
        }
        if view.float_predicate().is_some() {
            self.push("condition(<bounded operation>)");
            return;
        }
        view.pointer_equality()
            .expect("pointer equality")
            .with_written(|pair| match pair {
                crate::kernel::WrittenPointerEquality::Offset([a, b]) => {
                    self.offset(a.shared());
                    self.push(" = ");
                    self.offset(b.shared());
                }
                // A wide pointer is the slice of its address and element count,
                // as Rust spells an unrecorded construction.
                crate::kernel::WrittenPointerEquality::Pointer([a, b])
                    if a.is_wide() || b.is_wide() =>
                {
                    self.pointer_value(a);
                    self.push(" == ");
                    self.pointer_value(b);
                }
                crate::kernel::WrittenPointerEquality::Pointer([a, b]) => {
                    if distinct_pointers_at_one_address(a, b) {
                        self.push("pointer equality at ");
                        self.pointer(a.address());
                        self.push(" (the two pointers have different provenance)");
                    } else {
                        self.pointer(a.address());
                        self.push(" == ");
                        self.pointer(b.address());
                    }
                }
                crate::kernel::WrittenPointerEquality::Address([a, b]) => {
                    self.pointer(a);
                    self.push(" = ");
                    self.pointer(b);
                }
            })
    }
    /// A predicate may carry an explicit machine argument whose program wrapper
    /// determines its written literal or variable spelling.
    fn written_machine_view(operand: MachineOperandView<'_>) -> MachineOperandView<'_> {
        match operand {
            MachineOperandView::Shared(root) => root
                .written_machine_input()
                .map(MachineOperandView::Old)
                .or_else(|| crate::surface::written_program_bool_root(root))
                .unwrap_or(operand),
            other => other,
        }
    }
    fn binary_condition_bv(&mut self, [a, b]: [MachineOperandView<'_>; 2], label: &str) {
        // Equality shares one 32-bit kernel form between signed and unsigned
        // C values. Retained type metadata disambiguates a returned value
        // even when it has no source name.
        let unsigned_equality = label == "int32 ="
            && [a, b].into_iter().any(|value| {
                value.variable().is_some_and(|variable| {
                    self.labels.source_types.get(variable)
                        == Some(&crate::kernel::ProgramType::UInt32)
                })
            });
        self.push(if unsigned_equality { "uint32 =" } else { label });
        self.push("(");
        let signed = label.starts_with("int32 ") && !unsigned_equality;
        self.comparison_bitvector(a, signed);
        self.push(", ");
        self.comparison_bitvector(b, signed);
        self.push(")");
    }
    fn comparison_bitvector(&mut self, value: MachineOperandView<'_>, signed: bool) {
        if signed
            && let Some(literal) = value.literal()
            && let Some(bits) = literal.constant32()
        {
            self.fmt(format_args!("{}", bits as i32));
        } else {
            self.bitvector_operand(value);
        }
    }
    fn overflow_condition_bv(
        &mut self,
        [a, b]: [MachineOperandView<'_>; 2],
        width: &str,
        operator: &str,
    ) {
        self.push(width);
        self.push(" overflow(");
        self.bitvector_operand(a);
        self.push(" ");
        self.push(operator);
        self.push(" ");
        self.bitvector_operand(b);
        self.push(")");
    }
    fn integer(&mut self, i: &IntegerTerm) {
        if self.truncated {
            return;
        }
        match i {
            IntegerTerm::Constant(value) if value.bits() > 256 => {
                self.fmt(format_args!("<integer constant: {} bits>", value.bits()))
            }
            IntegerTerm::Constant(value) => self.fmt(format_args!("{value}")),
            // An Integer model field prints as the field it is; the mint
            // registered it, because the value lives inside the instance fact
            // and the term carries nothing to recover it from.
            IntegerTerm::Variable(variable) => match self.labels.model_field_surface(*variable) {
                Some(spelling) if self.trace_facts => {
                    let name = self.variable_name(*variable, "integer");
                    self.fmt(format_args!("{name}={spelling}"));
                }
                Some(spelling) => self.push(&spelling),
                None => {
                    let name = self.variable_name(*variable, "integer");
                    self.push(&name);
                }
            },
            IntegerTerm::Machine(value) => self.integer_observation(value),
            IntegerTerm::Negate(value) => {
                self.push("(-");
                self.integer_shared(value);
                self.push(")");
            }
            IntegerTerm::Add(left, right) => self.integer_binary(left, "+", right),
            IntegerTerm::Subtract(left, right) => self.integer_binary(left, "-", right),
            IntegerTerm::Multiply(left, right) => self.integer_binary(left, "*", right),
            IntegerTerm::TruncatingQuotient(left, right)
            | IntegerTerm::TruncatingRemainder(left, right) => {
                self.push(if matches!(i, IntegerTerm::TruncatingQuotient(_, _)) {
                    "truncating_quotient("
                } else {
                    "truncating_remainder("
                });
                self.integer_shared(left);
                self.push(", ");
                self.integer_shared(right);
                self.push(")");
            }
            IntegerTerm::PureFunctionApplication(application) => {
                self.push(application.name());
                self.push("(");
                self.pure_arguments(application.arguments());
                self.push(")");
            }
            IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
                self.push("match ");
                self.algebraic(scrutinee);
                self.push(" { ");
                for (index, arm) in arms.iter().enumerate() {
                    if self.truncated {
                        break;
                    }
                    if index > 0 {
                        self.push(", ");
                    }
                    self.push(&arm.variant);
                    self.push(" => ");
                    self.integer_shared(&arm.body);
                }
                self.push(" }");
            }
            IntegerTerm::If {
                condition,
                then_term,
                else_term,
            } => {
                self.push("if(");
                self.condition_operand(condition.producer_view());
                self.push(", ");
                self.integer_shared(then_term);
                self.push(", ");
                self.integer_shared(else_term);
                self.push(")");
            }
            IntegerTerm::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => {
                self.push("range-fold(index=");
                match index {
                    IntegerRangeFoldIndex::Int32 { start, end }
                    | IntegerRangeFoldIndex::UInt64 { start, end } => {
                        self.observed_word(start.machine_operand());
                        self.push("..");
                        self.observed_word(end.machine_operand());
                    }
                    IntegerRangeFoldIndex::Integer { start, end } => {
                        self.integer_shared(start);
                        self.push("..");
                        self.integer_shared(end);
                    }
                }
                self.push(", acc=acc, item=item, init=");
                self.integer_shared(initial);
                self.push(", body=");
                self.bound_names.push((*accumulator, "acc".into()));
                self.bound_names.push((*item, "item".into()));
                self.integer_shared(body);
                self.bound_names.pop();
                self.bound_names.pop();
                self.push(")");
            }
        }
    }
    fn integer_observation(&mut self, value: &crate::kernel::SharedMachineIntegerTerm) {
        self.fmt(format_args!("machine-integer<{:?}>(", value.ty()));
        if let Some(root) = value.shared_operand()
            && matches!(
                root.node(),
                crate::kernel::KernelTermNode::Fold(_)
                    | crate::kernel::KernelTermNode::ApplicationCount(_)
            )
        {
            self.bitvector_operand(MachineOperandView::Shared(root));
        } else {
            self.observed_word(value);
        }
        self.push(")");
    }
    fn integer_shared(&mut self, value: &crate::kernel::SharedIntegerTerm) {
        if !self.visit() {
            return;
        }
        self.depth += 1;
        self.integer(value.as_ref());
        self.depth -= 1;
    }
    fn integer_binary(
        &mut self,
        left: &crate::kernel::SharedIntegerTerm,
        op: &str,
        right: &crate::kernel::SharedIntegerTerm,
    ) {
        self.push("(");
        self.integer_shared(left);
        self.push(op);
        self.integer_shared(right);
        self.push(")");
    }
    /// A pointer value: its address, or for a wide pointer
    /// `slice::from_raw_parts(address, count)`.
    fn pointer_value(&mut self, value: &crate::kernel::Pointer) {
        match value.shared().element_count_operand() {
            Some(count) => {
                self.push("slice::from_raw_parts(");
                self.pointer(value.address());
                self.push(", ");
                self.bitvector_operand(count);
                self.push(")");
            }
            None => self.pointer(value.address()),
        }
    }

    fn observed_word(&mut self, value: &crate::kernel::SharedMachineIntegerTerm) {
        let operand = value
            .retained_written_operand()
            .map(MachineOperandView::from)
            .unwrap_or_else(|| value.operand_view());
        self.bitvector_operand(operand);
    }

    fn bitvector(&mut self, v: &OldMachineTerm) {
        self.bitvector_operand(v.into());
    }

    fn bitvector_operand(&mut self, operand: MachineOperandView<'_>) {
        if self.truncated || !self.visit() || self.depth >= MAX_DEPTH {
            self.truncated = true;
            return;
        }
        self.depth += 1;
        let operand = Self::written_machine_view(operand);
        if let MachineOperandView::Shared(root) = operand
            && root.ty() == &crate::kernel::KernelType::Bool
        {
            let guard = BooleanOperandView::Shared(root);
            if let Some(truth) = guard.constant() {
                self.machine_leaf(WrittenMachineLeaf::Literal(
                    MachineIntegerType::UInt8,
                    u128::from(truth),
                ));
            } else {
                self.condition_operand(guard);
            }
            self.depth -= 1;
            return;
        }
        if let Some(application) = operand.counted_application() {
            self.push(application.name());
            self.push("(");
            self.pure_arguments(application.arguments());
            self.push(").len()");
            self.depth -= 1;
            return;
        }
        if let Some(leaf) = operand.written_leaf() {
            self.machine_leaf(leaf);
            self.depth -= 1;
            return;
        }
        if let Some((accumulator, item, [start, end, initial, body])) = operand.fold() {
            self.push("fold(");
            self.bitvector_operand(start);
            self.push("..");
            self.bitvector_operand(end);
            self.push(", init=");
            self.bitvector_operand(initial);
            let accumulator =
                self.labels
                    .push_binder(&mut self.bound_names, accumulator, Some("acc"));
            let item = self
                .labels
                .push_binder(&mut self.bound_names, item, Some("item"));
            self.fmt(format_args!(", acc={accumulator}, item={item}, body="));
            self.bitvector_operand(body);
            self.bound_names.pop();
            self.bound_names.pop();
            self.push(")");
            self.depth -= 1;
            return;
        }
        if let Some((spelling, _, destination, child)) = operand.cast() {
            self.push(if spelling == MachineCastSpelling::Generic {
                destination.name()
            } else {
                spelling.name()
            });
            self.push("(");
            self.bitvector_operand(child);
            self.push(")");
            self.depth -= 1;
            return;
        }
        // Rule C1: a specification `Bool` travels as its cast to `uint8`,
        // which reads as the `Bool` itself.
        if let Some((to, value)) = operand.boolean_conversion() {
            if to == crate::kernel::MachineIntegerType::UInt8 {
                self.condition_operand(value.producer_view());
            } else {
                self.push("(");
                self.condition_operand(value.producer_view());
                self.fmt(format_args!(") as {to:?}"));
            }
            self.depth -= 1;
            return;
        }
        if let Some((guard, [yes, no])) = operand.conditional_view() {
            self.push("if(");
            self.condition_operand(guard);
            self.push(", ");
            self.bitvector_operand(yes);
            self.push(", ");
            self.bitvector_operand(no);
            self.push(")");
            self.depth -= 1;
            return;
        }
        if self.machine_operation(operand) {
            self.depth -= 1;
            return;
        }
        if let Some((retained_state, pointer, kind)) = operand.written_read_point() {
            // `memory` prints its own memory label.
            if self.trace_facts {
                self.fmt(format_args!("read<{}>(", trace_load_kind(kind)));
            } else {
                self.push("load(");
            }
            self.read_memory(retained_state);
            self.push(", pointer=");
            self.pointer(&pointer);
            self.push(")");
            self.depth -= 1;
            return;
        }
        if let Some(matched) = operand.matched() {
            self.push("match ");
            self.algebraic(matched.scrutinee);
            self.push(" { ");
            for (index, arm) in matched.arms().enumerate() {
                if self.truncated {
                    break;
                }
                if index > 0 {
                    self.push(", ");
                }
                self.push(arm.variant);
                self.push(" => ");
                self.bitvector_operand(arm.body);
            }
            self.push(" }");
            self.depth -= 1;
            return;
        }
        if let Some((name, words)) = operand.word_call() {
            if let Some(layout) = crate::kernel::layout_term_spelling(name, words.len()) {
                self.push(&crate::languages::display_source_names(&layout));
            } else {
                self.push(name);
                self.push("(");
                for (index, child) in words.iter().enumerate() {
                    if self.truncated {
                        break;
                    }
                    if index > 0 {
                        self.push(", ");
                    }
                    self.bitvector_operand(child);
                }
                self.push(")");
            }
            self.depth -= 1;
            return;
        }
        if let Some(address) = operand.integer_address()
            && let Ok(pointer) = address.export()
        {
            self.push("address(");
            self.pointer(&pointer);
            self.push(")");
            self.depth -= 1;
            return;
        }
        let written = operand.written_predicate_operand();
        let v = written.as_ref();
        match v {
            OldMachineTerm::RangeFold { .. } => self.bitvector_operand(MachineOperandView::Old(v)),
            OldMachineTerm::ClickFunctionApplication { name, arguments } => {
                self.push(name);
                self.push("(");
                self.pure_arguments(arguments);
                self.push(")");
            }
            OldMachineTerm::IntegerAddress(pointer, _) => {
                self.push("address(");
                self.pointer(pointer);
                self.push(")");
            }
            _ => self.push("bitvector(<bounded opaque operation>)"),
        }
        self.depth -= 1;
    }
    fn machine_leaf(&mut self, leaf: WrittenMachineLeaf) {
        match leaf {
            WrittenMachineLeaf::Literal(
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                bits,
            ) => {
                self.fmt(format_args!("{bits}"));
            }
            WrittenMachineLeaf::Literal(format, bits) => {
                let value =
                    crate::kernel::MachineIntegerConstant::from_term_bits(format.format(), bits);
                let width = format.format().bits();
                if format.format().is_signed() {
                    self.fmt(format_args!(
                        "{}i{width}",
                        value.to_i128().expect("signed literal")
                    ));
                } else {
                    self.fmt(format_args!("{bits}u{width}"));
                }
            }
            WrittenMachineLeaf::ThreadHandle(id) => {
                self.fmt(format_args!("thread-handle({})", id.0))
            }
            WrittenMachineLeaf::Variable(variable) => {
                if crate::kernel::is_load_variable(&variable)
                    && let Some((point, address)) =
                        crate::kernel::registered_load_for_variable(&variable)
                {
                    let name = self.variable_name(variable, "load");
                    if self.trace_facts {
                        let kind = crate::kernel::registered_load_kind_for_variable(&variable)
                            .map(trace_load_kind)
                            .unwrap_or_else(|| "unrecorded type".into());
                        self.fmt(format_args!("{name}=read<{kind}>("));
                    } else {
                        self.fmt(format_args!("{name}=load("));
                    }
                    self.memory(point.memory());
                    self.push(", pointer=");
                    self.pointer(&address);
                    self.push(")");
                } else {
                    let name = self.variable_name(variable, "value");
                    self.push(&name);
                    if let Some(spelling) = self.labels.model_field_surface(variable) {
                        self.push("=");
                        self.push(&spelling);
                    }
                }
            }
        }
    }

    fn binary_bv(&mut self, op: &str, left: MachineOperandView<'_>, right: MachineOperandView<'_>) {
        self.push("(");
        self.bitvector_operand(left);
        self.push(op);
        self.bitvector_operand(right);
        self.push(")");
    }
    fn offset(&mut self, o: &crate::kernel::SharedAddressOffset) {
        if self.depth >= MAX_DEPTH || self.truncated {
            self.truncated = true;
            return;
        }
        match o.written_offset_view() {
            OffsetView::Constant(v) => self.fmt(format_args!("{v}")),
            OffsetView::Variable(v) => {
                let name = self.variable_name(v, "offset");
                self.push(&name);
            }
            OffsetView::Add(a, b) => {
                self.depth += 1;
                self.push("(");
                self.offset(a);
                self.push("+");
                self.offset(b);
                self.push(")");
                self.depth -= 1;
            }
            OffsetView::Int32Scaled { index, byte_width } => {
                self.push("int32(");
                self.bitvector_operand(index.operand_view());
                self.fmt(format_args!(")*{byte_width} bytes"));
            }
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned,
            } => {
                self.push(if unsigned { "uint64(" } else { "int64(" });
                self.bitvector_operand(index.operand_view());
                self.fmt(format_args!(")*{byte_width} bytes"));
            }
        }
    }
    /// Whether `p` mentions a variable an enclosing quantifier binds. Such a
    /// pointer has no meaning outside that binder, so it cannot be a label.
    fn mentions_bound(&self, p: &Address) -> bool {
        fn offset_variables(
            offset: &AddressOffset,
            variables: &mut std::collections::BTreeSet<Variable>,
        ) {
            match offset.view() {
                OffsetView::Constant(_) => {}
                OffsetView::Variable(variable) => {
                    variables.insert(variable);
                }
                OffsetView::Add(left, right) => {
                    offset_variables(left, variables);
                    offset_variables(right, variables);
                }
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                    crate::kernel::collect_bitvector_variables(index.operand_view(), variables);
                }
            }
        }
        if self.bound_names.is_empty() {
            return false;
        }
        let mut variables = std::collections::BTreeSet::new();
        offset_variables(&p.offset, &mut variables);
        if let crate::kernel::AddressBase::Symbolic(variable)
        | crate::kernel::AddressBase::ExternalObject(variable) = &p.base
        {
            variables.insert(*variable);
        }
        self.bound_names
            .iter()
            .any(|(bound, _)| variables.contains(bound))
    }

    fn pointer(&mut self, p: &Address) {
        if self.trace_facts && self.mentions_bound(p) {
            // Spell it in place, where the binder's name is in scope. A
            // displacement from a named pointer reads as that name plus the
            // shift, as the legend spells it; otherwise the base's own name.
            if let OffsetView::Add(left, right) = p.offset.view() {
                for (stem, shift) in [(left, right), (right, left)] {
                    let stem = p.with_offset(stem.clone());
                    if let Some(name) = self
                        .labels
                        .pointer_sources
                        .get(&stem)
                        .or_else(|| self.labels.recorded_pointers.get(&stem))
                        .cloned()
                    {
                        self.push(&name);
                        self.push(" + ");
                        self.offset(shift.shared());
                        return;
                    }
                }
            }
            let base = p.with_offset(AddressOffset::constant(0));
            let name = match &p.base {
                crate::kernel::AddressBase::Symbolic(variable)
                | crate::kernel::AddressBase::ExternalObject(variable)
                    if self.bound_names.iter().any(|(bound, _)| bound == variable) =>
                {
                    self.variable_name(*variable, "pointer")
                }
                _ => match self.labels.pointer_sources.get(&base) {
                    Some(name) => name.clone(),
                    None => self.labels.pointer_value_name(&base),
                },
            };
            self.push(&name);
            self.push(" + ");
            self.offset(p.offset.shared());
            return;
        }
        if self.trace_facts {
            let name = if p == &Address::null() {
                "0".into()
            } else if crate::surface::proof_trace::pointer_definition(p).is_some() {
                self.labels.pointer_value_name(p)
            } else if let Some(name) = self.labels.pointer_sources.get(p) {
                name.clone()
            } else {
                self.labels.pointer_value_name(p)
            };
            self.push(&name);
            return;
        }
        if let Some(definition) = crate::surface::proof_trace::pointer_definition(p) {
            let name = self.labels.pointer_value_name(p);
            self.push(&name);
            self.push("=");
            self.bitvector_operand(MachineOperandView::Shared(&definition));
            return;
        }
        if let Some(expression) = self
            .labels
            .recorded_states
            .as_ref()
            .and_then(|states| states.produced_address_expression(p))
        {
            self.push(&crate::surface::diagnostics::describe_contract_expression(
                &expression,
            ));
            return;
        }
        // An address inside an object the caller's tables name reads as its
        // source spelling, not as a block and an offset.
        if let Some(tables) = self.labels.naming.clone() {
            let (parameters, arguments) = &*tables;
            let spelled = crate::surface::diagnostics::describe_pointer(
                p,
                ParameterBinding::new(parameters, arguments),
            );
            if !spelled.contains("the pointer value at this program point")
                && !spelled.contains('…')
            {
                self.push(&spelled);
                return;
            }
        }
        self.push("pointer(");
        match &p.base {
            crate::kernel::AddressBase::ReferenceCarrier { referent, instance } => self.fmt(
                format_args!("reference carrier of {referent} [{instance:?}]"),
            ),
            crate::kernel::AddressBase::AggregateReturn { frame } => {
                self.fmt(format_args!("result.storage(frame, {frame})"))
            }
            crate::kernel::AddressBase::ContractResult => self.push("result.storage()"),
            crate::kernel::AddressBase::ContractException => self.push("exception.storage()"),
            crate::kernel::AddressBase::StaticObject { binding } => {
                self.fmt(format_args!("{binding}.storage()"))
            }
            crate::kernel::AddressBase::AutomaticLocal { binding, instance } => {
                self.fmt(format_args!("{binding} [{instance:?}]"))
            }
            crate::kernel::AddressBase::PureFunctionApplication(application) => {
                self.push(application.name());
                self.push("(");
                self.pure_arguments(application.arguments());
                self.push(")");
            }
            crate::kernel::AddressBase::Concrete(s) | crate::kernel::AddressBase::Function(s) => {
                self.push(s)
            }
            crate::kernel::AddressBase::Heap(id) => self.fmt(format_args!("heap#{id}")),
            crate::kernel::AddressBase::Temporary(id) => self.fmt(format_args!("temporary#{id}")),
            crate::kernel::AddressBase::Symbolic(v)
            | crate::kernel::AddressBase::FunctionSymbolic(v)
            | crate::kernel::AddressBase::ExternalObject(v) => {
                let name = self.variable_name(*v, "pointer");
                self.push(&name);
            }
            crate::kernel::AddressBase::ExternalArgument => self.push("external"),
            crate::kernel::AddressBase::Load(load) => {
                self.fmt(format_args!("loaded-pointer#{}", load.id()))
            }
            crate::kernel::AddressBase::SliceData(load) => {
                self.fmt(format_args!("loaded-slice-data#{}", load.id()))
            }
            crate::kernel::AddressBase::StringLiteral { identity, .. } => {
                self.push(&identity.to_string())
            }
        };
        self.push("+");
        self.offset(p.offset.shared());
        self.push(")");
    }
    fn resource(&mut self, resource: &Resource) {
        match resource {
            Resource::Emp => self.push("separation::emp"),
            Resource::Star(pair) => {
                self.push("(");
                self.resource(&pair.0);
                self.push(" * ");
                self.resource(&pair.1);
                self.push(")");
            }
            Resource::Footprint(fp) => self.push(&fp.source),
            Resource::Parameter(v) => self.push(&format!("resource#{:?}", v)),
            Resource::ConditionalMutexGuard(carrier) => {
                self.push("if ");
                self.condition_operand(carrier.condition().operand_view());
                self.push(" { owns mutex_guard(");
                self.pointer(carrier.mutex());
                self.push("); }");
            }
            Resource::MutexGuard(identity) => {
                self.push("mutex_guard(");
                self.pointer(identity.mutex());
                self.push(")");
            }
            Resource::MutexLive(identity) => {
                self.push("mutex_live(");
                self.pointer(identity.mutex());
                self.push(")");
            }
            Resource::MutexUse(identity) => {
                self.push("mutex_use(");
                self.pointer(identity.mutex());
                if let Some(ty) = identity.protected_type() {
                    self.push(", ");
                    self.push(ty.family());
                    self.resource_arguments(ty.arguments());
                }
                self.push(")");
            }
            Resource::Publication(right) => {
                self.push(right.side().keyword());
                self.push("(");
                self.pointer(right.flag());
                self.push(", ");
                self.push(right.payload().family());
                self.resource_arguments(right.payload().arguments());
                if let Some(observed) = right.observed() {
                    self.push(", observed=");
                    self.cvalue(observed);
                }
                self.push(")");
            }
            Resource::PopulationAuthority(description) => {
                self.push("authority(");
                self.push(description.family());
                self.push("(");
                let arguments = description.arguments();
                for index in 0..arguments.len() {
                    if self.truncated {
                        break;
                    }
                    if index > 0 {
                        self.push(", ");
                    }
                    self.resource_field(arguments, index);
                }
                if let Some(arity) = description.population_arity() {
                    for _ in 1..arity {
                        self.push(", _");
                    }
                }
                self.push("))");
            }
            Resource::Memory(range) => {
                let start = self.output.len();
                self.push("memory(");
                self.pointer(range.base());
                self.fmt(format_args!("[{:?}:", range.kind()));
                let (lower, upper) = range.retained_bounds();
                self.bitvector_operand(lower.operand_view());
                self.push("..");
                self.bitvector_operand(upper.operand_view());
                self.fmt(format_args!("], stride={})", range.element_width()));
                if !self.truncated {
                    let suffix = self
                        .labels
                        .range_collisions
                        .as_mut()
                        .and_then(|collisions| collisions.observe(&self.output[start..], range));
                    if let Some(suffix) = suffix {
                        self.push(&suffix);
                    }
                }
            }
            Resource::Composite { name, arguments } | Resource::Token { name, arguments } => {
                self.push(&crate::languages::display_source_names(name));
                self.resource_arguments(arguments);
            }
            Resource::Instance(instance) => {
                self.push("{");
                let identity = self.variable_name(instance.identity().variable(), "instance");
                self.push(&identity);
                self.push(": ");
                self.push(instance.name());
                self.resource_arguments(instance.arguments());
                self.push(", fields=");
                self.resource_arguments(instance.fields());
                if !instance.resource_arguments().is_empty() {
                    self.fmt(format_args!(
                        ", {} resource references omitted",
                        instance.resource_arguments().len()
                    ));
                }
                self.push("}");
            }
            Resource::Iterated(iterated) => {
                self.push("iterated-resource(");
                self.push(iterated.owner());
                self.push(", ");
                self.bitvector(iterated.lower());
                self.push("..");
                self.bitvector(iterated.upper());
                let index = Variable(u64::MAX - 7);
                self.bound_names.push((index, "k".into()));
                let guard_range = iterated.guard_range();
                self.fmt(format_args!(", k: guard<{:?}>(", guard_range.kind()));
                self.pointer(iterated.guard().base());
                self.fmt(format_args!("[k], stride={})", guard_range.element_width()));
                self.push(if iterated.guard().holds_when_equal() {
                    " == "
                } else {
                    " != "
                });
                self.bitvector(iterated.guard().value());
                self.push(", element=");
                self.resource(&Resource::Memory(
                    iterated.element_range(&OldMachineTerm::var(index)),
                ));
                self.bound_names.pop();
                self.push(", holes=[");
                for (index, hole) in iterated.holes().iter().enumerate() {
                    if !self.visit() {
                        break;
                    }
                    if index > 0 {
                        self.push(", ");
                    }
                    self.bitvector_operand(hole.operand_view());
                }
                self.push("])");
            }
        }
    }

    fn memory(&mut self, memory: &SymbolicMemory) {
        match self.labels.label(memory) {
            Some(label) => self.fmt(format_args!("state#{label}")),
            None => self.push("state<untracked>"),
        }
    }
    /// A read's memory, labeled by its read name as well as its contents.
    fn read_memory(&mut self, point: &crate::kernel::ProgramPoint) {
        match self.labels.read_label(point) {
            Some(label) => self.fmt(format_args!("state#{label}")),
            None => self.push("state<untracked>"),
        }
    }
    fn state(&mut self, state: &ExecutionState) {
        self.push("state(");
        self.memory(state.memory());
        self.push(")");
    }
    fn stored_cvalue(&mut self, value: &crate::kernel::RetainedProgramValue) {
        if let Some(word) = stored_bool_operand(value) {
            self.bool_word(word);
            return;
        }
        if with_stored_machine_operand(value, |format, word| {
            self.push(format.name());
            self.push("(");
            self.bitvector_operand(word);
            self.push(")");
        })
        .is_none()
        {
            self.cvalue(value.old_form());
        }
    }
    fn bool_word(&mut self, word: MachineOperandView<'_>) {
        self.push("bool(");
        self.bitvector_operand(word);
        self.push(")");
    }
    fn cvalue(&mut self, value: &crate::kernel::ProgramValue) {
        let value = value.numeric_value();
        if let Some((format, word)) = value.written_integer_operand() {
            self.push(format.name());
            self.push("(");
            match word {
                MachineOperandView::Old(word) => self.bitvector(word),
                word => self.bitvector_operand(word),
            }
            self.push(")");
            return;
        }
        match value {
            crate::kernel::ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
            crate::kernel::ProgramValue::Parameter(term) => self.algebraic(term),
            crate::kernel::ProgramValue::Void => self.push("void"),
            crate::kernel::ProgramValue::Bool(v) => self.bool_word(MachineOperandView::Old(v)),
            crate::kernel::integer_c_value!(_) => unreachable!("integer rendered above"),
            crate::kernel::ProgramValue::Float32(v) => {
                self.push("float32(");
                self.bitvector(v);
                self.push(")");
            }
            crate::kernel::ProgramValue::Float64(v) => {
                self.push("float64(");
                self.bitvector(v);
                self.push(")");
            }
            crate::kernel::ProgramValue::Pointer(p) => {
                if self.trace_facts {
                    self.fmt(format_args!(
                        "ptr<{}>(",
                        crate::kernel::program_type_spelling(p.program_type())
                    ));
                    self.pointer(p);
                    self.push(")");
                } else {
                    self.pointer(p);
                }
            }
        }
    }
    fn outcome(&mut self, outcome: &ExpressionOutcome<crate::kernel::StoredProgramValue>) {
        match outcome {
            ExpressionOutcome::Value(value) => self.stored_cvalue(value.retained()),
            ExpressionOutcome::UndefinedBehavior(_) => self.push("undefined-behavior"),
            ExpressionOutcome::RuntimeError(_) => self.push("runtime-error"),
        }
    }
    fn condition_outcome(&mut self, outcome: &crate::kernel::ConditionOutcome) {
        self.push(match outcome {
            crate::kernel::ConditionOutcome::Value(true) => "true",
            crate::kernel::ConditionOutcome::Value(false) => "false",
            crate::kernel::ConditionOutcome::UndefinedBehavior(_) => "undefined-behavior",
            crate::kernel::ConditionOutcome::RuntimeError(_) => "runtime-error",
        });
    }
    fn statement_outcome(&mut self, outcome: &crate::kernel::StatementOutcome) {
        self.push(match outcome {
            crate::kernel::StatementOutcome::Normal(_) => "normal",
            crate::kernel::StatementOutcome::Break(_) => "break",
            crate::kernel::StatementOutcome::LoopTestFalse(_) => "loop-test-false",
            crate::kernel::StatementOutcome::Continue(_) => "continue",
            crate::kernel::StatementOutcome::Jump { .. } => "jump",
            crate::kernel::StatementOutcome::Return { .. } => "return",
            crate::kernel::StatementOutcome::Throw { .. } => "throw",
            crate::kernel::StatementOutcome::VerificationDiverges => "verification-diverges",
            crate::kernel::StatementOutcome::UndefinedBehavior(_) => "undefined-behavior",
            crate::kernel::StatementOutcome::RuntimeError(_) => "runtime-error",
        });
    }
    fn function_outcome(&mut self, outcome: &crate::kernel::FunctionOutcome) {
        self.push(match outcome {
            crate::kernel::FunctionOutcome::Return { .. } => "return",
            crate::kernel::FunctionOutcome::Throw { .. } => "throw",
            crate::kernel::FunctionOutcome::VerificationDiverges => "verification-diverges",
            crate::kernel::FunctionOutcome::UndefinedBehavior(_) => "undefined-behavior",
            crate::kernel::FunctionOutcome::RuntimeError(_) => "runtime-error",
        });
    }
}

/// A read's kind as a proof trace spells it. A 32-bit read of either
/// signedness reads one word, which the trace names `Bits32`; its
/// signedness is the reader's tag, as for any variable. A read of a value of
/// algebraic type is named by its type, `read<T>`.
fn trace_load_kind(kind: crate::kernel::LoadKind) -> String {
    if kind.is_word32() {
        "Bits32".into()
    } else if let Some(algebraic_type) = kind.algebraic_type() {
        algebraic_type.name().into()
    } else {
        format!("{kind:?}")
    }
}

#[cfg(test)]
mod tests {
    use super::render_internal_proposition_labeled as render_proposition_labeled;
    use super::*;
    use crate::kernel::SharedIntegerTerm;

    #[test]
    fn retained_float_parameter_and_result_labels_keep_only_the_selected_producer() {
        use crate::kernel::{
            AddressBase, AddressOffset, ExecutionState, ExecutionValue, KernelFloatType,
            KernelTerm, KernelTermNode, KernelType, ProgramExpression,
        };
        use crate::languages::interface::{ImportedParameter, InterfaceType};
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let points = [(); 2].map(|()| {
            ExecutionState::new()
                .begin_function_entry_memory()
                .program_point()
                .entry_integer_version(&cell, LoadKind::Int32)
                .unwrap()
        });
        assert_eq!(
            points[0].seen_memory().arena_id(),
            points[1].seen_memory().arena_id()
        );
        assert_ne!(points[0].read_version_id(), points[1].read_version_id());
        for (format, interface, wrong_kind) in [
            (
                KernelFloatType::Float32,
                InterfaceType::Float32,
                LoadKind::Float64,
            ),
            (
                KernelFloatType::Float64,
                InterfaceType::Float64,
                LoadKind::Float32,
            ),
        ] {
            let var = Variable(985_417);
            let variable = KernelTerm::variable(KernelType::Program(format.program_type()), var);
            let compound = KernelTerm::float_negate(format, variable.clone()).unwrap();
            let reads = points
                .each_ref()
                .map(|p| KernelTerm::float_read(format, p.clone(), cell.shared().clone()));
            let parameters = ["first", "second", "expression", "declared"]
                .map(|name| ImportedParameter::new(interface, name.into(), None));
            let arguments = [&reads[0], &reads[1], &compound, &variable]
                .map(|root| ProgramExpression::value(ExecutionValue::Shared(root.clone())));
            let mut labels =
                MemoryStateLabels::naming(ParameterBinding::new(&parameters, &arguments));
            for (root, name) in reads.iter().zip(["first", "second"]) {
                let KernelTermNode::FloatRead(read) = root.node() else {
                    panic!("float read")
                };
                assert_eq!(
                    labels.source_read_name_for((read.clone(), format.load_kind())),
                    Some(name)
                );
                assert_eq!(
                    labels.source_read_name_for((read.clone(), wrong_kind)),
                    None
                );
            }
            let returned = |root: &KernelTerm| {
                crate::kernel::StoredExecutionValue::from(ExecutionValue::Shared(root.clone()))
            };
            labels.source_retained_result(&returned(&variable));
            assert_eq!(
                labels.source_names.get(&var).map(String::as_str),
                Some("declared")
            );
            let mut results = MemoryStateLabels::default();
            for root in [&reads[0], &compound] {
                results.source_retained_result(&returned(root));
            }
            assert!(results.source_names.is_empty() && results.source_types.is_empty());
            results.source_retained_result(&returned(&variable));
            assert_eq!(
                results.source_names.get(&var).map(String::as_str),
                Some("result")
            );
            assert_eq!(results.source_types.get(&var), Some(&format.program_type()));
            for root in [&reads[0], &reads[1], &compound, &variable] {
                assert!(!root.has_cached_native_argument());
                assert!(!root.has_cached_machine_leaf());
            }
        }
    }

    #[test]
    fn diagnostic_read_names_follow_each_written_declaration() {
        use crate::kernel::{
            AddressBase, LocalBindingId, LocalFunctionId, LocalStorageInstance, ProgramPoint,
            ProgramType, VerificationSession,
        };
        for order in [[0, 1], [1, 0]] {
            let _session = VerificationSession::enter();
            let names = ["first", "second"];
            let addresses = [
                (names[0], ProgramType::Int32),
                (names[1], ProgramType::Int64),
            ]
            .map(|(name, ty)| {
                let binding = LocalBindingId::new(
                    LocalFunctionId::new(None, "labels".into()),
                    false,
                    0,
                    Some(name.into()),
                );
                binding.initialize_program_type(ty);
                Address::new(
                    AddressBase::AutomaticLocal {
                        binding,
                        instance: LocalStorageInstance::Implicit,
                    },
                    AddressOffset::constant(0),
                )
            });
            assert_eq!(addresses[0], addresses[1]);
            let point = ProgramPoint::starting_at(&SymbolicMemory::new());
            let mut labels = MemoryStateLabels::default();
            for i in order {
                labels.fallback_read_name(
                    (
                        KernelMemoryRead::at(point.clone(), &addresses[i]),
                        LoadKind::Int32,
                    ),
                    names[i].into(),
                );
            }
            for i in [0, 1] {
                let cell = KernelMemoryRead::at(point.clone(), &addresses[i]);
                assert_eq!(
                    labels.source_read_name_for((cell.clone(), LoadKind::Int32)),
                    Some(names[i])
                );
                assert_eq!(
                    labels.source_read_name_for((cell.clone(), LoadKind::Bits64)),
                    None
                );
            }
        }
    }

    #[test]
    fn old_projected_reads_keep_the_recorded_point_without_out_of_scope_values() {
        use crate::surface::{CodeRegionRef, ProgramPointKind, ProgramPointRef, RecordedStates};
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(989_100));
        let memory = SymbolicMemory::new().with_block("unrelated", 4);
        let projected = crate::kernel::canonical_program_memory_for_pointer_load(&memory, &cell);
        let head = ExecutionState::new().with_memory(memory.clone());
        let mut retained_states = RecordedStates::new();
        retained_states.insert(
            ProgramPointRef {
                region: CodeRegionRef::Loop(0),
                kind: ProgramPointKind::Entry,
            },
            head,
        );
        let mut labels = MemoryStateLabels::default();
        // Fill the recent display with later, distinct memories. The exact
        // read-identity index must still name the old iteration entry.
        for index in 0..40 {
            // Metadata-only declarations retain the same read identity.
            // Real writes give these later points distinct program bytes.
            let state = ExecutionState::new().with_memory(
                SymbolicMemory::new()
                    .with_block(format!("later{index}"), 4)
                    .store(
                        cell.clone(),
                        crate::kernel::ProgramValue::UInt64(OldMachineTerm::uint64_constant(
                            index as u64,
                        )),
                    ),
            );
            retained_states.insert(
                ProgramPointRef {
                    region: CodeRegionRef::Region(index),
                    kind: ProgramPointKind::Exit,
                },
                state.clone(),
            );
            labels.source_state(&state, format!("region({index}).exit"));
        }
        labels.recorded_states(&retained_states);
        let description = labels.describe_state(&projected);
        assert!(description.contains("loop(0).entry"), "{description}");
        assert!(
            description.ends_with("projected for one read"),
            "{description}"
        );
        assert!(!description.contains("<pointer"), "{description}");
        assert!(!description.contains("<unnamed"), "{description}");
        labels.state_label(&projected);
        let legend = labels.trace_legend();
        assert!(legend.contains("loop(0).entry"), "{legend}");
        // Source annotations embedded in a trace have their own context;
        // they must not introduce a second numbered-label namespace.
        assert!(!legend.contains("value#"), "{legend}");
        assert!(!legend.contains("label definitions"), "{legend}");
    }

    fn render_proposition(proposition: &Proposition) -> String {
        render_proposition_labeled(proposition, &mut MemoryStateLabels::ambient())
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/surface/proof_diagnostics/render.rs");
    }

    #[test]
    fn typed_trace_keeps_written_leaf_bits_names_and_handle_identity() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, KernelTermImport, KernelType, SharedMachineIntegerTerm,
            ThreadHandleId,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let mut labels = MemoryStateLabels::default();
        let variable = Variable(989_357);
        labels.source_name(variable, "input".into());
        let mut renderer = Renderer {
            output: String::new(),
            nodes: 0,
            depth: 0,
            truncated: false,
            labels: &mut labels,
            bound_names: vec![],
            trace_facts: true,
        };
        let ty = MachineIntegerType::UInt128;
        let wide =
            KernelTermImport::default().machine(ty, &OldMachineTerm::literal_word(ty, u128::MAX));
        let var = KernelTerm::variable(KernelType::Program(ty.program_type()), variable);
        let before = KernelTermExport::machine_export_count();
        for (carrier, root, expected) in [
            (ty, wide, format!("uint128({}u128)", u128::MAX)),
            (ty, var, "uint128(input)".into()),
            (
                MachineIntegerType::UInt64,
                KernelTerm::thread_handle(ThreadHandleId(37)),
                "uint64(thread-handle(37))".into(),
            ),
            (
                MachineIntegerType::UInt64,
                KernelTerm::thread_handle(ThreadHandleId(39)),
                "uint64(thread-handle(39))".into(),
            ),
        ] {
            let word = SharedMachineIntegerTerm::from_shared(carrier, root).unwrap();
            renderer.pure_argument(&PureFunctionArgument::SharedMachine(word.clone()));
            assert_eq!(renderer.output, expected);
            assert!(!word.has_boxed_operand());
            renderer.output.clear();
        }
        assert_eq!(before, KernelTermExport::machine_export_count());
    }

    #[test]
    fn stored_overflow_renders_in_bounded_diagnostics_and_boolean_words() {
        use crate::kernel::{KernelTerm, OverflowOperation, StoredConditionTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let root = KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [KernelTerm::int32_literal(7), KernelTerm::int32_literal(2)],
        );
        let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
        let proposition = Proposition::condition_is(stored.clone(), false);
        let shown =
            render_internal_proposition_labeled(&proposition, &mut MemoryStateLabels::ambient());
        assert!(shown.contains("int32 overflow(7 + 2)"), "{shown}");
        let word = OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: stored,
        };
        assert_eq!(
            crate::surface::diagnostics::describe_bitvector(&word),
            "overflow(7 + 2)"
        );
    }

    #[test]
    fn cold_machine_comparisons_render_each_selected_declaration_in_written_order() {
        use crate::kernel::{
            AddressBase, AddressObjectClass, LocalBindingId, LocalFunctionId, LocalStorageInstance,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let address = |name: &str| {
            let owner = LocalFunctionId::new(None, "comparison_names".into());
            owner.record_declaration_spelling(name, false);
            let binding = LocalBindingId::new(owner, false, 0, Some(name.into()));
            let address = Address::new(
                AddressBase::AutomaticLocal {
                    binding,
                    instance: LocalStorageInstance::Implicit,
                },
                AddressOffset::constant(0),
            );
            OldMachineTerm::IntegerAddress(Box::new(address), AddressObjectClass::NONE)
        };
        let first = address("first_local");
        let second = address("second_local");
        assert_eq!(first, second);
        for (left, right, a, b) in [
            (&first, &second, "first_local", "second_local"),
            (&second, &first, "second_local", "first_local"),
        ] {
            let condition = StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::UInt64,
                CompareRelation::GreaterThan,
                [left, right].map(MachineOperandView::Old),
            );
            let _root = condition.root().unwrap().clone();

            let fact = Proposition::condition_is(condition.clone(), false);
            assert!(!pointer_comparison_needs_source(&fact));
            let internal =
                render_internal_proposition_labeled(&fact, &mut MemoryStateLabels::default());
            assert!(internal.contains("uint64 >("), "{internal}");
            let cast = OldMachineTerm::BoolCast {
                to: MachineIntegerType::UInt8,
                value: condition,
            };
            let described = crate::surface::diagnostics::describe_bitvector(&cast);
            // The context-free address spelling uses the declaration's storage slot.
            assert_eq!(
                described,
                format!(
                    "{} > {}",
                    crate::surface::diagnostics::describe_bitvector(left),
                    crate::surface::diagnostics::describe_bitvector(right)
                )
            );
            let source = surface::source(
                &fact,
                &mut MemoryStateLabels::naming(ParameterBinding::default()),
            );
            assert!(source.contains(" <= "), "{source}");
            for text in [internal, source] {
                let (before, after) = text.split_once(a).unwrap_or_else(|| panic!("{text}"));
                assert!(!before.contains(b) && after.contains(b), "{text}");
            }
        }
    }

    #[test]
    fn recorded_boolean_renderer_names_keep_raw_matches_and_reads_cold() {
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, ExecutionValue, KernelMatch, KernelTerm, KernelTermExport,
            KernelTermImport, KernelType, LoadKind, ProgramPoint, ProgramType,
            PureFunctionArgument, StoredConditionTerm, StoredExecutionValue, StoredProgramValue,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let read = OldMachineTerm::read_named(
            point,
            Address::symbolic(Variable(985_406)),
            LoadKind::UInt8,
        );
        let matched = |body| OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(Vec::new())),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: Vec::new(),
                body,
                binding_names: Default::default(),
            }],
        };
        let condition = OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: StoredConditionTerm::variable(Variable(985_407)),
        };
        for word in [read.clone(), matched(read), matched(condition)] {
            let written = ProgramValue::Bool(word);
            let root =
                KernelTermImport::default().argument(&PureFunctionArgument::Value(written.clone()));
            let retained = StoredProgramValue::from(ExecutionValue::Shared(root.clone()));
            let written = StoredProgramValue::from(written);
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                surface::source_stored_value(&retained, &mut MemoryStateLabels::ambient()),
                surface::source_stored_value(&written, &mut MemoryStateLabels::ambient())
            );
            let report = |value| {
                render_internal_proposition_labeled(
                    &Proposition::Equal(
                        Term::ProgramValue(value),
                        Term::ProgramValue(ProgramValue::bool_constant(true).into()),
                    ),
                    &mut MemoryStateLabels::ambient(),
                )
            };
            assert_eq!(report(retained), report(written));
            let mut labels = MemoryStateLabels::ambient();
            labels.source_retained_result(&StoredExecutionValue::from(ExecutionValue::Shared(
                root.clone(),
            )));
            assert!(labels.source_names.is_empty() && labels.source_types.is_empty());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_native_argument());
        }
        let variable = Variable(985_408);
        let root = KernelTerm::variable(KernelType::Program(ProgramType::Bool), variable);
        let mut labels = MemoryStateLabels::ambient();
        labels.source_retained_result(&StoredExecutionValue::from(ExecutionValue::Shared(
            root.clone(),
        )));
        assert_eq!(
            labels.source_names.get(&variable).map(String::as_str),
            Some("result")
        );
        assert_eq!(labels.source_types.get(&variable), Some(&ProgramType::Bool));
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn rendering_stored_boolean_calls_preserves_spelling_and_leaves_outputs_cold() {
        use crate::kernel::{KernelTerm, KernelType, StoredConditionTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let call = KernelTerm::checked_call(KernelType::Bool, "guard".into(), vec![]);
        let negated = KernelTerm::boolean_if_raw([
            call.clone(),
            KernelTerm::boolean_literal(false),
            KernelTerm::boolean_literal(true),
        ]);
        let equation = KernelTerm::boolean_equal_raw([negated.clone(), call.clone()]);
        let goal = Proposition::condition_is(
            StoredConditionTerm::from_root(equation.clone()).unwrap(),
            false,
        );
        let mut labels = MemoryStateLabels::ambient();
        let source = surface::source(&goal, &mut labels);
        assert!(
            source.contains("guard()") && source.contains("!=") && source.contains("not"),
            "{source}"
        );
        assert_eq!(
            render_proposition(&goal),
            "bool(if guard(...) { false } else { true } = guard(...)) is false"
        );
        let field = StoredConditionTerm::from_root(equation.clone()).unwrap();
        assert_eq!(
            crate::surface::diagnostics::condition_kind(field.producer_view()),
            "Bool equality"
        );
        let word = OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: field,
        };
        assert_eq!(
            crate::surface::diagnostics::describe_bitvector(&word),
            "(if guard() { false } else { true }) == (guard())"
        );
    }

    #[test]
    fn pointer_equality_diagnostic_keeps_provenance_distinct_at_the_same_address() {
        use crate::kernel::{Pointer, ProgramType, SubobjectBounds};
        let address = Address::symbolic(Variable(10993745));
        let left = Pointer::new(address.clone(), ProgramType::Int32Pointer);
        let right = left.clone().with_bounds(Some(SubobjectBounds::new(
            address,
            OldMachineTerm::uint64_constant(4),
        )));
        let goal = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&left, &right),
            true,
        );
        let mut labels = MemoryStateLabels::ambient();
        assert!(!renders_exactly(&goal, &labels));
        let ordinary = render_proposition_labeled(&goal, &mut labels);
        assert!(ordinary.contains("different provenance"), "{ordinary}");
        let trace = render_internal_proposition_labeled(&goal, &mut labels);
        assert!(trace.contains("different provenance"), "{trace}");
    }

    #[test]
    fn retained_contract_offset_diagnostic_preserves_shape_and_width() {
        use crate::kernel::{AddressOffset, OldMachineTerm, Term};
        let _session = crate::kernel::VerificationSession::enter();
        let offset = AddressOffset::raw_add(
            AddressOffset::scaled_int64_node(OldMachineTerm::uint64_constant(3), 8, true),
            AddressOffset::constant(-2),
        );
        let offset = crate::kernel::StoredPointerOffset::from(offset);
        let expected = crate::kernel::StoredPointerOffset::from(AddressOffset::constant(22));
        let claim = Proposition::Equal(
            Term::PointerOffset(offset.clone()),
            Term::PointerOffset(expected.clone()),
        );
        let source = surface::source(&claim, &mut MemoryStateLabels::ambient());
        assert!(source.contains(" * 8 + -2"), "{source}");
        let typed = render_internal_proposition_labeled(&claim, &mut MemoryStateLabels::ambient());
        assert!(typed.contains("uint64("), "{typed}");
        assert!(typed.contains("*8 bytes+-2)"), "{typed}");
        assert!(!offset.has_cached_native_offset());
        assert!(!expected.has_cached_native_offset());
    }

    #[test]
    fn shared_printer_distinguishes_successive_model_field_values() {
        let _session = crate::kernel::VerificationSession::enter();
        let identity = crate::kernel::InstanceId::from_variable(Variable(988000));
        let mut scope = crate::surface::ProofScopeNames::default();
        scope.insert("c".into(), (identity, "counter".into()));
        // The rendered state's path minted each of them.
        let mut state = ExecutionState::new();
        state.record_model_field_origins(
            [
                Variable(988001),
                Variable(988002),
                Variable(988003),
                Variable(988004),
            ]
            .map(|variable| {
                (
                    variable,
                    crate::kernel::model_fields::ModelFieldOrigin {
                        identity,
                        field: "value".into(),
                        field_index: 0,
                        minted_by: crate::kernel::model_fields::ModelMint::CallReturn {
                            callee: "increment".into(),
                        },
                        minted_at: None,
                        mint_id: None,
                        holder: None,
                    },
                )
            }),
        );
        let fact = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::var(Variable(988002)),
                    &binary_node!(
                        Int32,
                        Add,
                        OldMachineTerm::var(Variable(988001)),
                        OldMachineTerm::constant(1),
                    ),
                ]
                .map(MachineOperandView::Old),
            ),
            true,
        );
        let ordinary = super::render_proposition_labeled(&fact, &mut MemoryStateLabels::default());
        assert!(
            ordinary.contains("<unnamed A>") && ordinary.contains("<unnamed B>"),
            "{ordinary}"
        );
        let _typed = super::TypedNotationScope::enter();
        let mut labels = MemoryStateLabels::default();
        labels.register_current_state(&state);
        labels.register_scope_names(&scope);
        let rendered = super::render_proposition_labeled(&fact, &mut labels);
        assert!(rendered.contains("value A=c.value"), "{rendered}");
        assert!(rendered.contains("value B=c.value"), "{rendered}");
        assert_eq!(
            rendered,
            super::render_proposition_labeled(&fact, &mut labels)
        );
        assert!(!rendered.contains("c.value == (c.value + 1)"), "{rendered}");
        let integer = Proposition::Equal(
            Term::Integer(IntegerTerm::Variable(Variable(988003)).into()),
            Term::Integer(IntegerTerm::Variable(Variable(988004)).into()),
        );
        let rendered = super::render_proposition_labeled(&integer, &mut labels);
        assert!(rendered.contains("integer C=c.value"), "{rendered}");
        assert!(rendered.contains("integer D=c.value"), "{rendered}");
    }

    #[test]
    fn renders_integer_fold_and_scope() {
        let integer = IntegerTerm::Add(
            SharedIntegerTerm::from(IntegerTerm::from(2)),
            SharedIntegerTerm::from(IntegerTerm::from(3)),
        );
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            crate::kernel::Variable(7),
            crate::kernel::Sort::Integer,
            Proposition::Equal(
                Term::Integer(integer.into()),
                Term::Integer(IntegerTerm::from(5).into()),
            ),
        );
        let rendered = render_proposition(&proposition);
        assert!(rendered.contains("∀bound A:Integer"), "{rendered}");
        assert!(rendered.contains("2"));
    }

    #[test]
    fn state_store_descriptions_keep_generated_rust_locals_private() {
        for (local, expected) in [
            ("__rust_mir_14", "the memory after a store"),
            ("total", "the memory after the store to `total`"),
        ] {
            let pointer = Address::new(format!("local:{local}").into(), AddressOffset::constant(0));
            let memory = SymbolicMemory::new()
                .with_block(format!("local:{local}"), 4)
                .store(
                    pointer,
                    crate::kernel::ProgramValue::Int32(OldMachineTerm::constant(7)),
                );
            assert_eq!(
                MemoryStateLabels::default().describe_state(&memory),
                expected
            );
        }
    }

    #[test]
    fn cast_binder_names_require_a_single_written_boolean_variable() {
        use crate::kernel::{KernelTerm, KernelTermExport, MachineIntegerType as T};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(1017113);
        let named = crate::kernel::StoredConditionTerm::variable(variable);
        for (guard, expected) in [
            (named, Some(variable)),
            (crate::kernel::StoredConditionTerm::constant(true), None),
        ] {
            let root = KernelTerm::bool_cast(T::UInt8, guard.kernel_operand()).unwrap();
            let native = OldMachineTerm::BoolCast {
                to: T::UInt8,
                value: guard,
            };
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(diagnostic_machine_binder((&native).into()), expected);
            assert_eq!(
                diagnostic_machine_binder(MachineOperandView::Shared(&root)),
                expected
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn source_names_and_report_local_names_replace_variable_ids() {
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(7), "cur".into());
        let proposition = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::var(Variable(7)),
                    &OldMachineTerm::var(Variable(8)),
                ]
                .map(MachineOperandView::Old),
            ),
            true,
        );
        let first = render_proposition_labeled(&proposition, &mut labels);
        let second = render_proposition_labeled(&proposition, &mut labels);
        assert_eq!(first, second);
        assert!(first.contains("cur"), "{first}");
        assert!(first.contains("value A"), "{first}");
        assert!(!first.contains("v7") && !first.contains("v8"), "{first}");
    }

    #[test]
    fn existential_algebraic_sort_omits_constructor_schema() {
        let mut path = crate::kernel::AlgebraicType::parameter("Path".into());
        path.rigid = false;
        path.arguments = vec![AlgebraicValueType::Integer];
        let proposition = crate::kernel::quantifiers::test_exists(
            "path".into(),
            Variable(7),
            Sort::Algebraic(path),
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true),
        );
        let rendered = render_proposition(&proposition);
        assert!(rendered.starts_with("∃path:Path<Integer>. "), "{rendered}");
        assert!(!rendered.contains("AlgebraicSchemas"), "{rendered}");
        assert_eq!(
            crate::surface::diagnostics::describe_pure_fact(
                &proposition,
                ParameterBinding::default()
            ),
            "exists (path: Path<Integer>) { true }"
        );
    }

    #[test]
    fn click_fact_spelling_requires_named_non_load_operands() {
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(7), "r".into());
        let equality = |variable| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [&OldMachineTerm::var(variable), &OldMachineTerm::constant(0)]
                        .map(MachineOperandView::Old),
                ),
                false,
            )
        };
        assert_eq!(
            render_simple_click_fact_labeled(&equality(Variable(7)), &mut labels),
            Some("r != 0".into())
        );
        assert_eq!(
            render_simple_click_fact_labeled(&equality(Variable(8)), &mut labels),
            None
        );
    }

    #[test]
    fn deep_dag_is_bounded_and_marks_truncation() {
        let mut proposition =
            Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
        for _ in 0..128 {
            proposition = Proposition::Not(Box::new(proposition));
        }
        let rendered = render_proposition(&proposition);
        assert!(rendered.len() <= MAX_BYTES + "\n… <proof proposition truncated>".len());
        assert!(rendered.contains("truncated") || rendered.contains('…'));
    }

    #[test]
    fn integer_comparison_keeps_operands_and_operator() {
        let left = SharedIntegerTerm::from(IntegerTerm::from(11));
        let right = SharedIntegerTerm::from(IntegerTerm::from(19));
        let proposition = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessThan.written(left, right),
            true,
        );
        let rendered = render_proposition(&proposition);
        assert!(rendered.contains("integer-condition"));
        assert!(rendered.contains("<"));
        assert!(rendered.contains("11"));
        assert!(rendered.contains("19"));
    }

    #[test]
    fn range_fold_keeps_bounds_and_body_variables() {
        let fold = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(1)),
            end: Box::new(OldMachineTerm::constant(4)),
            initial: Box::new(OldMachineTerm::constant(0)),
            accumulator: crate::kernel::Variable(8),
            item: crate::kernel::Variable(9),
            body: Box::new(OldMachineTerm::var(crate::kernel::Variable(10))),
        };
        let rendered = render_proposition(&Proposition::Equal(
            Term::Bitvector32(fold.into()),
            Term::Bitvector32(OldMachineTerm::constant(0).into()),
        ));
        assert!(rendered.contains("fold("));
        assert!(rendered.contains("acc=acc, item=item"), "{rendered}");
        assert!(rendered.contains("body=value A"), "{rendered}");
    }

    #[test]
    fn a_machine_count_observation_prints_the_written_call_arguments_without_boxing() {
        use crate::kernel::{
            KernelTerm, KernelTermExport, PureFunctionArgument, SharedMachineIntegerTerm,
            SharedPureApplication, VerificationSession,
        };
        let _session = VerificationSession::enter();
        let call = SharedPureApplication::intern(
            "bytes_of".into(),
            vec![
                PureFunctionArgument::Value(crate::kernel::ProgramValue::Int32(
                    OldMachineTerm::constant(3),
                )),
                PureFunctionArgument::Value(crate::kernel::ProgramValue::Int32(
                    OldMachineTerm::constant(7),
                )),
            ],
        );
        let root = KernelTerm::application_count(&call);
        let word = SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, root.clone())
            .unwrap();
        let integer = IntegerTerm::Machine(word.clone());
        let before = KernelTermExport::machine_export_count();
        let source = render_integer_term(&integer);
        let observation = SharedIntegerTerm::from(integer);
        let observation_root = observation.root();
        let stored = crate::kernel::StoredIntegerTerm::from_root(observation_root.clone()).unwrap();
        let proposition = Proposition::Equal(
            Term::Integer(stored),
            Term::Integer(IntegerTerm::from(0).into()),
        );
        assert!(!observation_root.has_cached_native_argument());
        let surface = surface::source(&proposition, &mut MemoryStateLabels::ambient());
        assert!(!observation_root.has_cached_native_argument());
        let raw =
            render_internal_proposition_labeled(&proposition, &mut MemoryStateLabels::ambient());
        assert!(!observation_root.has_cached_native_argument());
        let described = crate::surface::diagnostics::describe_bitvector(
            &OldMachineTerm::PureApplicationCount(call),
        );
        for text in [source, described, surface] {
            assert!(
                text.contains("bytes_of(3, 7)") && text.contains("len"),
                "{text}"
            );
        }
        assert!(raw.contains("bytes_of(int32(3), int32(7)).len()"), "{raw}");
        assert!(!word.has_boxed_operand());
        assert!(!root.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn a_machine_fold_observation_renders_without_boxing_its_callback() {
        use crate::kernel::{KernelTermImport, SharedMachineIntegerTerm, VerificationSession};
        let _session = VerificationSession::enter();
        let (acc, item) = (Variable(30101), Variable(30102));
        let (inner_acc, inner_item) = (Variable(30103), Variable(30104));
        let inner = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::var(item)),
            end: Box::new(OldMachineTerm::constant(6)),
            initial: Box::new(OldMachineTerm::var(acc)),
            accumulator: inner_acc,
            item: inner_item,
            body: Box::new(OldMachineTerm::add(
                OldMachineTerm::var(acc),
                OldMachineTerm::var(inner_item),
            )),
        };
        let fold = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(1)),
            end: Box::new(OldMachineTerm::constant(4)),
            initial: Box::new(OldMachineTerm::constant(9)),
            accumulator: acc,
            item,
            body: Box::new(inner),
        };
        let format = MachineIntegerType::Int32;
        let root = KernelTermImport::default().machine(format, &fold);
        let word = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
        let term = IntegerTerm::Machine(word.clone());
        let source = render_integer_term(&term);
        assert!(source.contains("(1..4).fold(9, |acc, k|"), "{source}");
        assert!(source.contains("(k..6).fold(acc, |k2, k3|"), "{source}");
        assert!(source.contains("acc + k3"), "{source}");
        assert!(!word.has_boxed_operand());
        let diagnostic = render_proposition(&Proposition::Equal(
            Term::Integer(term.into()),
            Term::Integer(IntegerTerm::from(0).into()),
        ));
        assert!(diagnostic.contains("fold("), "{diagnostic}");
        assert!(!word.has_boxed_operand());
    }

    fn loadable_at(memory: SymbolicMemory) -> Proposition {
        Proposition::MemoryLoadable {
            point: Default::default(),
            memory,
            base: Address::new(
                crate::kernel::AddressBase::ExternalArgument,
                AddressOffset::constant(0),
            ),
            bytes: (OldMachineTerm::constant(1)).into(),
            wide: false,
        }
    }

    /// A label says what a reader needs it to say: equal memory reads as one
    /// state whether or not it shares storage roots, and memory that differs
    /// reads as another. The five `Arc` addresses this used to print made two
    /// separately built empty states look like different memory.
    #[test]
    fn equal_states_share_one_label_and_different_memory_does_not() {
        let first = SymbolicMemory::default();
        let shared = first.clone();
        let rebuilt = SymbolicMemory::default();
        let different = SymbolicMemory::new().with_block("block", 16);
        assert_ne!(first.diagnostic_identity(), rebuilt.diagnostic_identity());

        let first_text = render_proposition(&loadable_at(first));
        assert!(first_text.contains("state#1"), "{first_text}");
        assert_eq!(first_text, render_proposition(&loadable_at(shared)));
        assert_eq!(first_text, render_proposition(&loadable_at(rebuilt)));

        // Within one report the labels are the order of first appearance, so
        // two different memories are visibly two.
        let mut labels = MemoryStateLabels::default();
        let empty =
            render_proposition_labeled(&loadable_at(SymbolicMemory::default()), &mut labels);
        let blocked = render_proposition_labeled(&loadable_at(different), &mut labels);
        assert!(empty.contains("state#1"), "{empty}");
        assert!(blocked.contains("state#2"), "{blocked}");
    }

    /// The comparison stops at its cap rather than growing with the report.
    #[test]
    fn state_labels_stop_comparing_past_their_cap() {
        let mut labels = MemoryStateLabels::default();
        for size in 0..MAX_MEMORY_STATE_LABELS as u32 {
            let memory = SymbolicMemory::new().with_block(format!("block{size}"), 16);
            assert_eq!(labels.label(&memory), Some(size as usize + 1));
        }
        let overflowing = SymbolicMemory::new().with_block("block0", 16);
        assert_eq!(
            labels.label(&overflowing),
            Some(1),
            "an earlier label still wins"
        );
        let beyond = SymbolicMemory::new().with_block("beyond", 16);
        assert_eq!(labels.label(&beyond), None);
        let rendered = render_proposition_labeled(&loadable_at(beyond), &mut labels);
        assert!(rendered.contains("state<untracked>"), "{rendered}");
    }

    #[test]
    fn non_ascii_truncation_is_safe() {
        let proposition = Proposition::Predicate {
            name: "λ".repeat(MAX_BYTES),
            arguments: Vec::new(),
        };
        let rendered = render_proposition(&proposition);
        assert!(rendered.is_char_boundary(rendered.len()));
        assert!(rendered.contains("truncated"));
    }

    #[test]
    fn bounded_shared_integer_dag() {
        for depth in [8usize, 16, 32, 64] {
            let mut child =
                SharedIntegerTerm::from(IntegerTerm::Variable(crate::kernel::Variable(1)));
            for _ in 0..depth {
                child = SharedIntegerTerm::from(IntegerTerm::Add(child.clone(), child));
            }
            let rendered = render_proposition(&Proposition::Equal(
                Term::Integer(child.as_ref().clone().into()),
                Term::Integer(IntegerTerm::from(0).into()),
            ));
            assert!(rendered.len() <= MAX_BYTES + 64);
            if depth >= 32 {
                assert!(rendered.contains("truncated"));
            }
        }
    }

    #[test]
    fn rendering_machine_match_bodies_skips_the_arm_declarations() {
        use crate::kernel::{
            KernelMatch, KernelMatchArm, KernelTerm, KernelTermExport, KernelTermImport,
            KernelType, ProgramType,
        };

        let work = [2u64, 256].map(|arity| {
            let _session = crate::kernel::VerificationSession::enter();
            let scrutinee =
                KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
            let matched = KernelMatch::new(
                KernelType::Program(ProgramType::Int32),
                scrutinee,
                ["Arm", "Later"]
                    .into_iter()
                    .zip([7, 9])
                    .map(|(variant, body)| {
                        (
                            KernelMatchArm {
                                variant: variant.into(),
                                binding_names: Default::default(),
                                bindings: (0..arity)
                                    .map(|index| {
                                        KernelTerm::variable(
                                            KernelType::Program(ProgramType::UInt128),
                                            Variable(1_012_500 + index),
                                        )
                                    })
                                    .collect(),
                            },
                            KernelTerm::int32_literal(body),
                        )
                    })
                    .collect(),
            )
            .unwrap()
            .into_term();
            let exports = KernelTermExport::machine_export_count();
            let mut labels = MemoryStateLabels::ambient();
            let mut renderer = Renderer {
                output: String::new(),
                nodes: 0,
                depth: 0,
                truncated: false,
                labels: &mut labels,
                bound_names: vec![],
                trace_facts: false,
            };
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                renderer.bitvector_operand(MachineOperandView::Shared(&matched));
            });
            assert!(renderer.output.starts_with("match "));
            assert!(
                renderer.output.ends_with(" { Arm => 7, Later => 9 }"),
                "{}",
                renderer.output
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            work
        });
        assert_eq!(work[0], work[1]);
    }

    #[test]
    fn deep_bitvector_tree_is_bounded() {
        let mut value = OldMachineTerm::constant(1);
        for _ in 0..128 {
            value = binary_node!(Int32, Add, value, OldMachineTerm::constant(1));
        }
        let rendered = render_proposition(&Proposition::Equal(
            Term::Bitvector32(value.into()),
            Term::Bitvector32(OldMachineTerm::constant(0).into()),
        ));
        assert!(rendered.contains("truncated"));
    }

    #[test]
    fn integer_range_fold_renders_bounds_and_body() {
        let start = SharedIntegerTerm::from(IntegerTerm::from(2));
        let end = SharedIntegerTerm::from(IntegerTerm::from(9));
        let body = SharedIntegerTerm::from(IntegerTerm::Add(
            SharedIntegerTerm::from(IntegerTerm::Variable(crate::kernel::Variable(8))),
            SharedIntegerTerm::from(IntegerTerm::Variable(crate::kernel::Variable(9))),
        ));
        let fold = IntegerTerm::RangeFold {
            index: IntegerRangeFoldIndex::Integer { start, end },
            initial: SharedIntegerTerm::from(IntegerTerm::from(0)),
            accumulator: crate::kernel::Variable(8),
            item: crate::kernel::Variable(9),
            body,
        };
        let rendered = render_proposition(&Proposition::Equal(
            Term::Integer(fold.into()),
            Term::Integer(IntegerTerm::from(0).into()),
        ));
        assert!(rendered.contains("2"));
        assert!(rendered.contains("9"));
        assert!(rendered.contains("acc=acc, item=item"), "{rendered}");
        assert!(rendered.contains("body=(acc+item)"), "{rendered}");
    }

    #[test]
    fn machine_and_program_value_types_remain_visible() {
        let int32 = render_proposition(&Proposition::Equal(
            Term::ProgramValue(
                crate::kernel::ProgramValue::Int32(OldMachineTerm::constant(1)).into(),
            ),
            Term::ProgramValue(
                crate::kernel::ProgramValue::UInt32(OldMachineTerm::constant(1)).into(),
            ),
        ));
        assert!(int32.contains("int32(1)"));
        assert!(int32.contains("uint32(1)"));
    }

    #[test]
    fn trace_resource_names_its_arguments_without_debug_state() {
        let resource = ResourceFact::View(Resource::Token {
            name: "child_ref".into(),
            arguments: Vec::from([AlgebraicValue::Program(crate::kernel::ProgramValue::Int32(
                OldMachineTerm::constant(7),
            ))])
            .into(),
        });
        assert_eq!(render_resource_fact(&resource), "views child_ref(int32(7))");
    }
}

#[cfg(test)]
mod wide_range_reader_tests {
    use super::*;
    use crate::kernel::MemoryRange;
    // Even fallback rendering may receive native memory resources.
    #[test]
    fn wide_resource_diagnostics_keep_the_high_bits_of_bounds() {
        let wide = MemoryRange::new_wide(
            Address::symbolic(Variable(985_500)),
            OldMachineTerm::uint64_constant(0),
            OldMachineTerm::uint64_constant(1 << 33),
            4,
        );
        let fact = Proposition::ResourceContains {
            parent: Box::new(Resource::Memory(wide.clone())),
            child: Box::new(Resource::Memory(wide)),
        };
        let text = render_internal_proposition_labeled(&fact, &mut MemoryStateLabels::default());
        assert!(text.contains("8589934592"), "{text}");
    }
}

#[cfg(test)]
mod resource_detail_tests {
    use super::*;
    use crate::kernel::{
        IteratedGuard, IteratedMemory, ProgramType, ProgramValue, PublicationRight,
        PublicationSide, ResourceDescription, ResourceFieldSchema,
    };

    #[test]
    fn typed_resource_arguments_keep_publication_payload_values() {
        let flag = Address::new("ready".into(), AddressOffset::constant(0));
        let publication = |value| {
            ResourceFact::own(Resource::Publication(PublicationRight::new(
                PublicationSide::Publisher,
                flag.clone(),
                ResourceDescription::new(
                    "payload".into(),
                    vec![AlgebraicValue::Program(ProgramValue::Int32(
                        OldMachineTerm::constant(value),
                    ))]
                    .into(),
                    ResourceFieldSchema::new(vec![]).unwrap(),
                ),
            )))
        };
        let first = render_resource_fact(&publication(7));
        let second = render_resource_fact(&publication(8));
        assert!(first.contains("payload(int32(7))"), "{first}");
        assert!(second.contains("payload(int32(8))"), "{second}");
        assert_ne!(first, second);
    }

    #[test]
    fn typed_iterated_resources_keep_guards_elements_and_taken_indices() {
        let base = Address::new("elements".into(), AddressOffset::constant(0));
        let guard = Address::new("flags".into(), AddressOffset::constant(0));
        let iterated = IteratedMemory::new(
            "selected",
            base,
            4,
            2,
            0,
            1,
            OldMachineTerm::constant(0),
            OldMachineTerm::constant(8),
            IteratedGuard::new(
                guard,
                ProgramType::Int32,
                4,
                true,
                OldMachineTerm::constant(1),
            ),
        )
        .unwrap();
        let render = |hole| {
            let fact = ResourceFact::own(Resource::Iterated(std::sync::Arc::new(
                iterated.with_hole(OldMachineTerm::constant(hole)),
            )));
            let mut labels = MemoryStateLabels::default();
            let mut text = render_resource_fact_labeled(&fact, &mut labels);
            text.push_str(&labels.trace_legend());
            text
        };
        let first = render(3);
        let second = render(5);
        assert!(
            first.contains("guard<Int32>(value#1[k], stride=4) == 1"),
            "{first}"
        );
        assert!(first.contains("element=memory("), "{first}");
        assert!(first.contains("holes=[3]"), "{first}");
        assert!(second.contains("holes=[5]"), "{second}");
        assert!(
            first.contains("flags") && first.contains("elements"),
            "{first}"
        );
        assert!(!first.contains("source binding unavailable"), "{first}");
    }
}
