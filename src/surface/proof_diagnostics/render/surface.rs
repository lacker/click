//! Click and source spellings of checked kernel terms.
//!
//! One printer serves two policies. Ordinary diagnostics use the *source*
//! policy, which is total: every fact, goal and value is spelled in Click or
//! C syntax with minimal parentheses, and the parts with no source name get
//! an explicit placeholder (`<unnamed A>`, `<pointer A>`, `at(<state A>, x)`)
//! rather than a kernel identity. The *exact* policies refuse (return
//! `None`) whenever an operand has no source spelling, so a proof trace can
//! fall back to its typed notation.
//!
//! A read keeps the memory it reads: a read of the state being reported is
//! the bare place (`a[i]`), a read of the function's entry memory is
//! `old(a[i])`, a read of a recorded program point is `at(point, a[i])`, and a
//! read of any other memory is `at(<state A>, a[i])`, with `<state A>` defined
//! after the report. Two reads of one place in two memories therefore never
//! print alike.
use super::*;
#[cfg(test)]
use crate::kernel::CompareRelation;
use crate::kernel::OffsetView;
use crate::kernel::OverflowOperation;
#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::{IntegerFoldNode, IntegerNode, KernelIntegerOperator, SharedIntegerTerm};
use crate::kernel::{MachineBinaryOp, MachineIntegerType, MachineUnaryOp};
use crate::kernel::{MachineCastSpelling, OldMachineTerm};
use crate::kernel::{constant_i64, constant_u32, constant_u64};

/// Which spelling policy a printer applies.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    /// Total source spelling for ordinary diagnostics.
    Source,
    /// Exact Click spelling, refusing unnamed operands.
    Exact,
    /// Exact spelling that also refuses every read, whose state an
    /// unqualified source spelling would hide.
    ExactIdentity,
}

/// A spelled expression and the precedence of its outermost operator.
struct Spelled {
    text: String,
    precedence: u8,
}

// Contract-expression precedence, from `docs/reference/language/grammar.md`.
const ATOM: u8 = 30;
const UNARY: u8 = 20;
/// `e as T`: looser than a unary operator, tighter than every binary one,
/// and left-associative, `x as int32 as uint64`.
const CAST: u8 = 15;
const MULTIPLY: u8 = 14;
const ADD: u8 = 13;
const SHIFT: u8 = 12;
const BITWISE_AND: u8 = 11;
const BITWISE_XOR: u8 = 10;
const BITWISE_OR: u8 = 9;
// Proposition precedence. A comparison is an atom among propositions.
const NOT: u8 = 4;
const AND: u8 = 3;
const OR: u8 = 2;
const IMPLIES: u8 = 1;

fn atom(text: impl Into<String>) -> Spelled {
    Spelled {
        text: text.into(),
        precedence: ATOM,
    }
}

fn spelled(text: String, precedence: u8) -> Spelled {
    Spelled { text, precedence }
}

/// A machine arithmetic result must be observed before it participates in
/// a specification comparison. Otherwise `+`, `-`, and `*` are read as
/// exact Integer arithmetic and the printed comparison changes meaning.
fn comparison_operand(term: MachineOperandView<'_>, value: Spelled) -> Spelled {
    if matches!(
        term.binary(),
        Some((
            _,
            MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply,
            _
        ))
    ) {
        atom(format!("to_integer({})", value.text))
    } else {
        value
    }
}

fn binary_spelling(symbol: &str, left: Spelled, right: Spelled) -> Spelled {
    let precedence = match symbol {
        "*" | "/" | "%" => MULTIPLY,
        "+" | "-" => ADD,
        "<<" | ">>" => SHIFT,
        "&" => BITWISE_AND,
        "^" => BITWISE_XOR,
        _ => BITWISE_OR,
    };
    spelled(
        format!(
            "{} {symbol} {}",
            operand(left, precedence),
            operand(right, precedence + 1)
        ),
        precedence,
    )
}

/// `value` as an operand that needs at least `minimum` precedence.
fn operand(value: Spelled, minimum: u8) -> String {
    if value.precedence >= minimum {
        value.text
    } else {
        format!("({})", value.text)
    }
}

/// The source type a value is read as, where the printer can tell. It
/// decides how a constant beside it is written: `-56` for an `int32`,
/// `4294967240u32` for a `uint32`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Hint {
    Signed32,
    Unsigned32,
    Narrow { signed: bool },
    Int64,
    UInt64,
}

impl Hint {
    fn of_type(interface_type: crate::kernel::ProgramType) -> Option<Self> {
        use crate::kernel::ProgramType;
        Some(match interface_type {
            ProgramType::Int32 => Self::Signed32,
            ProgramType::UInt32 => Self::Unsigned32,
            ProgramType::Int8 | ProgramType::Int16 => Self::Narrow { signed: true },
            ProgramType::Bool | ProgramType::UInt8 | ProgramType::UInt16 => {
                Self::Narrow { signed: false }
            }
            ProgramType::Int64 => Self::Int64,
            ProgramType::UInt64 => Self::UInt64,
            _ => return None,
        })
    }

    fn of_load(kind: crate::kernel::LoadKind) -> Option<Self> {
        use crate::kernel::LoadKind;
        match kind {
            LoadKind::Int8 | LoadKind::Int16 => Some(Self::Narrow { signed: true }),
            LoadKind::UInt8 | LoadKind::UInt16 => Some(Self::Narrow { signed: false }),
            _ => None,
        }
    }

    fn of_machine(ty: crate::kernel::MachineIntegerType) -> Option<Self> {
        use crate::kernel::MachineIntegerType as M;
        Some(match ty {
            M::Int32 => Self::Signed32,
            M::UInt32 => Self::Unsigned32,
            M::Int8 | M::Int16 => Self::Narrow { signed: true },
            M::UInt8 | M::UInt16 => Self::Narrow { signed: false },
            M::Int64 => Self::Int64,
            M::UInt64 => Self::UInt64,
            M::Int128 | M::UInt128 => return None,
        })
    }
}

fn machine_type_spelling(ty: crate::kernel::MachineIntegerType) -> &'static str {
    use crate::kernel::MachineIntegerType as M;
    match ty {
        M::Int8 => "int8",
        M::Int16 => "int16",
        M::Int32 => "int32",
        M::UInt8 => "uint8",
        M::UInt16 => "uint16",
        M::UInt32 => "uint32",
        M::Int64 => "int64",
        M::UInt64 => "uint64",
        M::Int128 => "int128",
        M::UInt128 => "uint128",
    }
}

fn cast(type_name: &str, value: Spelled) -> Spelled {
    if crate::surface::diagnostics::rust_spelling() {
        let rust_name = match type_name {
            "int8" => "i8",
            "int16" => "i16",
            "int32" => "i32",
            "int64" => "i64",
            "uint8" => "u8",
            "uint16" => "u16",
            "uint32" => "u32",
            "uint64" => "u64",
            other => other,
        };
        return atom(format!("({} as {rust_name})", value.text));
    }
    let target = crate::surface::diagnostics::click_cast_target(type_name);
    spelled(format!("{} as {target}", operand(value, CAST)), CAST)
}

pub(super) fn display(proposition: &Proposition, labels: &mut MemoryStateLabels) -> Option<String> {
    printer(labels, Mode::ExactIdentity)
        .proposition(proposition, 0)
        .map(|value| value.text)
        .filter(|text| text.len() <= 2048)
}

/// The total source spelling of one proposition.
pub(super) fn source(proposition: &Proposition, labels: &mut MemoryStateLabels) -> String {
    bounded(
        printer(labels, Mode::Source)
            .proposition(proposition, 0)
            .map_or_else(|| "…".into(), |value| value.text),
    )
}

pub(super) fn source_resource_fact(fact: &ResourceFact, labels: &mut MemoryStateLabels) -> String {
    bounded(printer(labels, Mode::Source).resource_fact(fact))
}

/// Whether `names` is a hidden record's schema: a resource that declares no
/// field keeps one field per field of each named child, `first.v`, and the
/// parser gives no declared field a dotted name.
pub(super) fn hidden_record_fields(names: &[&str]) -> Option<()> {
    (!names.is_empty() && names.iter().all(|name| name.contains('.'))).then_some(())
}

/// The source spelling of an instance's hidden record, `record { first.v: … }`,
/// or `None` when the instance declares its own fields.
pub(super) fn source_hidden_record(
    schema: &[(String, crate::kernel::ResourceFieldType)],
    fields: &ResourceFieldValues,
    labels: &mut MemoryStateLabels,
) -> Option<String> {
    printer(labels, Mode::Source)
        .hidden_record(schema, fields)
        .map(bounded)
}

pub(super) fn source_resource(resource: &Resource, labels: &mut MemoryStateLabels) -> String {
    bounded(printer(labels, Mode::Source).resource(resource))
}

/// The exact Click spelling of an address, such as `old(b[0])` for a pointer
/// read from `b` at entry, or `None` when it has none: an unnamed operand is
/// refused, not printed as a placeholder.
pub(super) fn exact_pointer(pointer: &Address, labels: &mut MemoryStateLabels) -> Option<String> {
    printer(labels, Mode::Exact)
        .pointer(pointer, 0)
        .map(|value| value.text)
}

pub(super) fn source_separation(
    left: &Resource,
    right: &Resource,
    labels: &mut MemoryStateLabels,
) -> String {
    let mut printer = printer(labels, Mode::Source);
    bounded(format!(
        "separate({}, {})",
        printer.resource_subject(left),
        printer.resource_subject(right),
    ))
}

pub(super) fn source_machine_word(
    word: MachineOperandView<'_>,
    format: MachineIntegerType,
    labels: &mut MemoryStateLabels,
) -> String {
    bounded(
        printer(labels, Mode::Source)
            .machine_cvalue(format, word, 0)
            .map_or_else(|| "…".into(), |value| value.text),
    )
}

pub(in crate::surface) fn source_stored_value(
    value: &crate::kernel::StoredProgramValue,
    labels: &mut MemoryStateLabels,
) -> String {
    bounded(
        printer(labels, Mode::Source)
            .stored_cvalue(value.retained(), 0)
            .map_or_else(|| "…".into(), |value| value.text),
    )
}

pub(in crate::surface) fn source_application_count(
    application: &crate::kernel::SharedPureApplication,
    parameters: crate::surface::ParameterBinding<'_>,
) -> String {
    let mut labels = MemoryStateLabels::naming(parameters);
    bounded(
        printer(&mut labels, Mode::Source)
            .application_count(application, 0)
            .map_or_else(|| "…".into(), |word| word.text),
    )
}

/// The source spelling of a call to a Click function, with each argument
/// spelled from its retained typed value.
pub(in crate::surface) fn source_click_call(
    name: &str,
    arguments: &[PureFunctionArgument],
    parameters: crate::surface::ParameterBinding<'_>,
) -> String {
    let mut labels = MemoryStateLabels::naming(parameters);
    bounded(
        printer(&mut labels, Mode::Source)
            .call(name, arguments, 0)
            .map_or_else(|| "…".into(), |call| call.text),
    )
}

/// The total source spelling of one exact-arithmetic term.
pub(super) fn integer(value: &SharedIntegerTerm, labels: &mut MemoryStateLabels) -> String {
    bounded(
        printer(labels, Mode::Source)
            .integer(value, 0)
            .map_or_else(|| "…".into(), |value| value.text),
    )
}

#[cfg(test)]
pub(super) fn render(proposition: &Proposition, labels: &mut MemoryStateLabels) -> Option<String> {
    printer(labels, Mode::Exact)
        .proposition(proposition, 0)
        .map(|value| value.text)
        .filter(|text| text.len() <= 2048)
}

const MAX_TEXT: usize = 4096;

fn bounded(mut text: String) -> String {
    if text.len() > MAX_TEXT {
        let mut end = MAX_TEXT;
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        text.truncate(end);
        text.push('…');
    }
    text
}

fn printer(labels: &mut MemoryStateLabels, mode: Mode) -> Printer<'_> {
    Printer {
        labels,
        mode,
        remaining: 512,
        bound: Vec::new(),
        before_return: false,
        spelled_load_type: None,
        machine_hints: Default::default(),
        slice_bound: std::collections::BTreeMap::new(),
    }
}

struct Printer<'a> {
    labels: &'a mut MemoryStateLabels,
    mode: Mode,
    remaining: usize,
    /// Names of the binders in scope, innermost last.
    bound: Vec<(Variable, String)>,
    /// Whether the place being spelled is read in a memory other than the
    /// outcome state. `result` does not exist before the return, so a read
    /// there is not spelled through it.
    before_return: bool,
    /// The type the last spelled load's place states: a field's declared
    /// type, or a typed read's explicit type. A 64-bit load carries no
    /// signedness of its own, so a context of the other signedness needs a
    /// conversion only this spelling can show.
    spelled_load_type: Option<crate::kernel::ProgramType>,
    machine_hints: std::collections::HashMap<u64, Option<Hint>>,
    /// The element type of each bound variable that names a slice: its
    /// data pointer is spelled `s.as_ptr()`, never `s`, which is the slice
    /// (`design/rust-slice-values.md`). Binder variables are never reused,
    /// so an entry outliving its scope names nothing else.
    slice_bound: std::collections::BTreeMap<Variable, crate::kernel::SliceElement>,
}

impl Printer<'_> {
    fn source_mode(&self) -> bool {
        self.mode == Mode::Source
    }

    /// A placeholder in source mode; a refusal in the exact modes.
    fn placeholder(&mut self, text: impl FnOnce(&mut Self) -> String) -> Option<Spelled> {
        if self.source_mode() {
            self.labels.count_placeholder();
            Some(atom(text(self)))
        } else {
            None
        }
    }

    /// Past the node budget, source mode elides the rest of the term.
    fn enter(&mut self, depth: usize) -> Result<(), Option<Spelled>> {
        if depth < 32 && self.remaining > 0 {
            self.remaining -= 1;
            Ok(())
        } else if self.source_mode() {
            Err(Some(atom("…")))
        } else {
            Err(None)
        }
    }

    fn unnamed_variable(&mut self, variable: Variable) -> String {
        let names = &mut self.labels.anonymous_names;
        let next = names.len();
        let name = names
            .entry(variable)
            .or_insert_with(|| format!("value {}", alphabetic_label(next)));
        format!("<unnamed {}>", name.strip_prefix("value ").unwrap_or(name))
    }

    fn variable_name(&self, variable: Variable) -> Option<String> {
        self.bound
            .iter()
            .rev()
            .find(|(bound, _)| *bound == variable)
            .map(|(_, name)| name.clone())
            .or_else(|| {
                self.labels
                    .source_name_for(variable)
                    .filter(|name| !(self.before_return && names_result(name)))
                    .map(str::to_owned)
            })
    }

    /// Spells a place read in `memory`, then qualifies it with that memory.
    fn place_read_in(
        &mut self,
        memory: &SymbolicMemory,
        place: impl FnOnce(&mut Self) -> Option<Spelled>,
    ) -> Option<Spelled> {
        let outer = self.before_return;
        self.before_return = outer
            || !matches!(
                self.labels.source_memory_context(memory),
                Some(("current", _))
            );
        let place = place(self);
        self.before_return = outer;
        self.qualify(memory, place?)
    }

    /// A name for a bound variable, `k`, `k1`, ..., that no other bound
    /// variable or free source name uses: a free `k` stays `k`, and the
    /// binder is renamed rather than capturing it.
    /// The binder's written name, unless another binder in scope or a named
    /// free variable already spells it; then a fresh name as [`Self::binder`]
    /// chooses one, so the printed proposition never captures.
    fn written_binder(&mut self, variable: Variable, written: Option<&str>) -> String {
        self.labels.push_binder(&mut self.bound, variable, written)
    }

    fn binder(&mut self, variable: Variable) -> String {
        self.written_binder(variable, None)
    }

    /// A match arm's pattern, `Up(u)`, binding each field the arm's body
    /// reads by its written name, or a fresh one where that would capture;
    /// the caller pops the returned count of binders
    /// once it has spelled the body. A field that is not a variable is `_`.
    fn arm_pattern(
        &mut self,
        variant: &str,
        bindings: &[crate::kernel::AlgebraicValue],
        names: &crate::kernel::BindingNames,
    ) -> (String, usize) {
        use crate::kernel::AlgebraicValue as V;
        if bindings.is_empty() {
            if crate::surface::tuples::arity(variant).is_some() {
                return ("()".to_owned(), 0);
            }
            return (variant.to_owned(), 0);
        }
        let mut spelled = Vec::with_capacity(bindings.len());
        let mut bound = 0;
        for (index, binding) in bindings.iter().enumerate() {
            let variable = match binding {
                // A slice binder names the slice, its thin part and its
                // count (`design/rust-slice-values.md`, step 2b-iii-b-i).
                V::Program(crate::kernel::ProgramValue::Pointer(pointer))
                    if pointer.is_wide()
                        && matches!(pointer.address().offset.view(), OffsetView::Constant(0)) =>
                {
                    match (&pointer.address().base, pointer.program_type()) {
                        (
                            crate::kernel::AddressBase::Symbolic(variable),
                            crate::kernel::ProgramType::SlicePointer(element),
                        ) => {
                            self.slice_bound.insert(*variable, element);
                            Some(*variable)
                        }
                        _ => None,
                    }
                }
                binding => binding_variable(binding),
            };
            match variable {
                Some(variable) => {
                    spelled.push(self.written_binder(variable, names.get(index)));
                    bound += 1;
                }
                None => spelled.push("_".to_owned()),
            }
        }
        if crate::surface::tuples::arity(variant).is_some() {
            return (crate::surface::tuples::spell(&spelled), bound);
        }
        (format!("{variant}({})", spelled.join(", ")), bound)
    }

    fn proposition(&mut self, proposition: &Proposition, depth: usize) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let depth = depth + 1;
        match proposition {
            // Completed access evidence is kernel bookkeeping. Its observed
            // value has the public source-region spelling read_event(i).result.
            Proposition::VolatileAccess(_) => None,
            Proposition::ConditionIs(condition, polarity) => {
                self.condition_operand(condition.producer_view(), *polarity, depth)
            }
            Proposition::And(left, right) => {
                let left = self.proposition(left, depth)?;
                let right = self.proposition(right, depth)?;
                Some(spelled(
                    format!("{} and {}", operand(left, AND), operand(right, AND + 1)),
                    AND,
                ))
            }
            Proposition::Or(left, right) => {
                let left = self.proposition(left, depth)?;
                let right = self.proposition(right, depth)?;
                Some(spelled(
                    format!("{} or {}", operand(left, OR), operand(right, OR + 1)),
                    OR,
                ))
            }
            Proposition::Implies(left, right) => {
                let left = self.proposition(left, depth)?;
                let right = self.proposition(right, depth)?;
                Some(spelled(
                    format!(
                        "{} implies {}",
                        operand(left, IMPLIES + 1),
                        operand(right, IMPLIES)
                    ),
                    IMPLIES,
                ))
            }
            Proposition::Not(body) => {
                let body = self.proposition(body, depth)?;
                Some(negation(body))
            }
            Proposition::Equal(left, right) => {
                let left = self.term(left, depth)?;
                let right = self.term(right, depth)?;
                Some(atom(format!(
                    "{} == {}",
                    operand(left, SHIFT),
                    operand(right, SHIFT)
                )))
            }
            Proposition::SequenceMembership { element, sequence } => {
                let element = self.stored_cvalue(element.retained(), depth)?;
                let sequence = self.sequence(sequence, depth)?;
                Some(atom(format!(
                    "{} in {}",
                    operand(element, SHIFT),
                    sequence.text
                )))
            }
            _ if !self.source_mode() => None,
            Proposition::Predicate { name, arguments } => {
                if let Some(surface) =
                    crate::surface::proof::program_termination::predicate_spelling(name)
                {
                    return Some(atom(crate::surface::printing::source_click_proposition(
                        &surface,
                    )));
                }
                // Type evidence about a pointer is written `is_a<T>(p)`.
                if let (Some(spelling), [pointer]) = (
                    crate::kernel::object_type_predicate_spelling(name),
                    arguments.as_slice(),
                ) {
                    let pointer = self.term(pointer, depth)?;
                    return Some(atom(format!("is_a<{spelling}>({})", pointer.text)));
                }
                if name == &format!("{}1", crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX)
                    && let [origin, start, end] = arguments.as_slice()
                {
                    if !self.source_mode() {
                        return None;
                    }
                    // Diagnostic notation for the existing opaque-domain fact:
                    // the origin is essential; address equality is insufficient.
                    let origin = self.term(origin, depth)?;
                    let start = self.term(start, depth)?;
                    let end = self.term(end, depth)?;
                    return Some(atom(format!(
                        "subobject bounds of {} cover bytes [{}, {})",
                        origin.text, start.text, end.text,
                    )));
                }
                // Bookkeeping predicates have no Click spelling; their kernel
                // name is the most honest rendering.
                let surface = crate::kernel::predicate_source_name(name).unwrap_or(name);
                let mut spelled_arguments = Vec::new();
                let mut arguments = arguments.iter();
                while let Some(argument) = arguments.next() {
                    let spelled = match argument {
                        // The logical resource-state argument is implicit.
                        Term::ExecutionState(_) => continue,
                        // Each array argument is a (memory, pointer) pair.
                        // Its state is part of the argument's identity.
                        Term::ArrayReadPoint(memory) => {
                            let pointer @ Term::ProgramValue(value) = arguments.next()? else {
                                return None;
                            };
                            value.pointer()?;
                            self.place_read_in(memory.seen_memory().memory(), |printer| {
                                printer.term(pointer, depth)
                            })?
                        }
                        _ => self.term(argument, depth)?,
                    };
                    spelled_arguments.push(spelled.text);
                }
                // A named contract's values are written as a record of its
                // value parameters: `Adds(f, { amount: k })`.
                if let Some(contract) =
                    crate::kernel::FunctionContract::surface_name_from_predicate(name)
                    && let Some(parameters) =
                        crate::surface::printing::contract_value_parameters_of(contract)
                    && spelled_arguments.len() == parameters.len() + 1
                {
                    let values = spelled_arguments.split_off(1);
                    let fields = parameters
                        .iter()
                        .zip(values)
                        .map(|(parameter, value)| format!("{parameter}: {value}"))
                        .collect::<Vec<_>>();
                    spelled_arguments.push(format!("{{ {} }}", fields.join(", ")));
                }
                Some(atom(format!("{surface}({})", spelled_arguments.join(", "))))
            }
            Proposition::ForAll {
                var,
                sort,
                body,
                name,
            } => {
                if let Some(crate::kernel::ProgramType::SlicePointer(element)) = sort.pointer_type()
                {
                    self.slice_bound.insert(**var, element);
                }
                let sort = self.sort(sort);
                let name = self.written_binder(**var, name.as_str());
                let body = self.proposition(body, depth);
                self.bound.pop();
                Some(atom(format!(
                    "forall ({name}: {sort}) {{ {} }}",
                    body?.text
                )))
            }
            Proposition::Exists {
                name,
                var,
                sort,
                body,
            } => {
                if let Some(crate::kernel::ProgramType::SlicePointer(element)) = sort.pointer_type()
                {
                    self.slice_bound.insert(**var, element);
                }
                let sort = self.sort(sort);
                let binder = if name.is_empty() {
                    self.binder(**var)
                } else {
                    self.bound.push((**var, name.clone()));
                    name.clone()
                };
                let body = self.proposition(body, depth);
                self.bound.pop();
                Some(atom(format!(
                    "exists ({binder}: {sort}) {{ {} }}",
                    body?.text
                )))
            }
            // Viewability is about an object's size and lifetime, and a
            // lifetime can end between two points, so a fact checked in an
            // earlier memory keeps its point: `at(point, viewable(..))`, as a
            // proof writes it to carry the fact forward.
            Proposition::MemoryLoadable {
                memory,
                base,
                bytes,
                wide,
                ..
            } => {
                let fact = atom(format!(
                    "viewable({})",
                    self.byte_range(base, bytes.operand_view(), *wide, depth)
                ));
                self.qualify_fact(memory, fact)
            }
            Proposition::MemoryCanStore {
                pointer,
                byte_width,
                ..
            } => {
                let place = self.place_at(pointer, depth);
                Some(atom(format!("<{place} is writable ({byte_width} bytes)>")))
            }
            Proposition::MemoryReadDefined {
                at: Some(id),
                pointer,
                ..
            } => {
                let (point, naming) = self.labels.definedness_point_context(*id);
                let Some(point) = point else {
                    return Some(atom(format!("defined({})", self.place_at(pointer, depth))));
                };
                let place = naming
                    .as_deref()
                    .and_then(|(parameters, arguments)| {
                        crate::surface::diagnostics::diagnostic_source_cell(
                            pointer,
                            ParameterBinding::new(parameters, arguments),
                        )
                    })
                    .or_else(|| {
                        if !self.source_mode() {
                            return None;
                        }
                        if let Some(place) = naming.as_deref().and_then(|tables| {
                            self.parameter_relative_pointer(pointer, depth, tables)
                        }) {
                            return Some(dereference(place));
                        }
                        Some(format!("*{}", self.labels.placeholder_pointer(pointer)))
                    })?;
                Some(atom(format!("at({point}, defined({place}))")))
            }
            Proposition::MemoryReadDefined {
                memory, pointer, ..
            } => {
                let place = self.place_read_in(memory, |printer| {
                    Some(atom(printer.place_at(pointer, depth)))
                })?;
                Some(atom(format!("defined({})", place.text)))
            }
            Proposition::MemoryLoads { pointer, .. } => {
                let place = self.place_at(pointer, depth);
                Some(atom(format!("<the read of {place}>")))
            }
            Proposition::ResourceSeparate { left, right } => Some(atom(format!(
                "separate({}, {})",
                self.resource_subject(left),
                self.resource_subject(right)
            ))),
            Proposition::ResourceViewable {
                memory, resource, ..
            } => {
                let fact = atom(format!("viewable({})", self.resource(resource)));
                self.qualify_fact(memory, fact)
            }
            Proposition::ResourceContains { parent, child } => Some(atom(format!(
                "contains({}, {})",
                self.resource_subject(parent),
                self.resource_subject(child)
            ))),
            Proposition::ResourceComposition(context) => {
                const LIMIT: usize = 8;
                let (count, entries) = context.diagnostic_facts(LIMIT);
                let mut held = entries
                    .map(|fact| self.resource_fact(fact))
                    .collect::<Vec<_>>();
                if count > LIMIT {
                    held.push(format!("… {} more", count - LIMIT));
                }
                Some(atom(format!("<held together: {}>", held.join(", "))))
            }
            Proposition::ProgramExpressionEvaluates { .. }
            | Proposition::ProgramConditionEvaluates { .. }
            | Proposition::ProgramStatementVerifies { .. }
            | Proposition::ProgramFunctionVerifies { .. } => {
                Some(atom("<a fact about executing C code>"))
            }
            Proposition::ProgramFunctionPartiallySatisfiesSpecification { .. } => {
                Some(atom("<a function satisfies its specification>"))
            }
        }
    }

    fn sort(&self, sort: &Sort) -> String {
        match sort {
            Sort::Condition => "bool".into(),
            Sort::Bitvector32 | Sort::ProgramInt32 => "int32".into(),
            Sort::ProgramInt64 => "int64".into(),
            Sort::Integer => "Integer".into(),
            Sort::ProgramInteger(ty) => machine_type_spelling(*ty).into(),
            Sort::ProgramObjectPointer(_, class) => format!("{}*", class.spelling()),
            Sort::ProgramPointer(ty) => crate::kernel::program_type_spelling(*ty).into(),
            Sort::Algebraic(ty) => algebraic_type_spelling(&ty.name, &ty.arguments),
        }
    }

    /// A state's role in a sentence: `function entry`, `here`, a recorded
    /// point, or a report-local `<state A>`.
    fn state_phrase(&mut self, memory: &SymbolicMemory) -> String {
        let point = self
            .labels
            .source_memory_context(memory)
            .map(|(point, _)| point.to_owned());
        match point.as_deref() {
            Some("current") => "here".into(),
            Some(ENTRY_POINT) => "function entry".into(),
            Some(point) => format!("`{point}`"),
            None => self.labels.state_label(memory),
        }
    }

    fn condition_operand(
        &mut self,
        view: crate::kernel::BooleanOperandView<'_>,
        polarity: bool,
        depth: usize,
    ) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let depth = depth + 1;
        if let Some(value) = view.constant() {
            return Some(atom((value == polarity).to_string()));
        }
        if let Some(application) = view.written_call() {
            let call = self.call(application.name(), application.arguments(), depth)?;
            return Some(if polarity { call } else { negation(call) });
        }
        if let Some([guard, yes, no]) = view.conditional() {
            if yes.constant() == Some(false) && no.constant() == Some(true) {
                return self.condition_operand(guard, !polarity, depth);
            }
            let guard = self.condition_operand(guard, true, depth)?;
            let yes = self.condition_operand(yes, true, depth)?;
            let no = self.condition_operand(no, true, depth)?;
            let spelled_if = atom(format!(
                "if {} {{ {} }} else {{ {} }}",
                guard.text, yes.text, no.text
            ));
            return Some(if polarity {
                spelled_if
            } else {
                negation(spelled_if)
            });
        }
        if let Some([left, right]) = view.equality() {
            let left = self.condition_operand(left, true, depth)?;
            let right = self.condition_operand(right, true, depth)?;
            return Some(atom(format!(
                "{} {} {}",
                operand(left, ATOM),
                if polarity { "==" } else { "!=" },
                operand(right, ATOM)
            )));
        }
        let negate = |text: String, polarity: bool| {
            if polarity {
                atom(text)
            } else {
                negation(atom(text))
            }
        };
        if let Some(variable) = view.variable() {
            let name = match self.variable_name(*variable) {
                Some(name) => name,
                None if self.source_mode() => self.unnamed_variable(*variable),
                None => return None,
            };
            return Some(negate(name, polarity));
        }
        let comparison = |operator: &str, polarity: bool| -> &'static str {
            match (operator, polarity) {
                ("==", true) | ("!=", false) => "==",
                ("==", false) | ("!=", true) => "!=",
                ("<", true) | (">=", false) => "<",
                ("<", false) | (">=", true) => ">=",
                ("<=", true) | (">", false) => "<=",
                _ => ">",
            }
        };
        if let Some((operator, [a, b])) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(view)
        {
            let operator = crate::surface::ComparisonOperator::from(operator).symbol();
            let left = self.integer_comparison_operand(&a, &b, depth)?;
            let right = self.integer_comparison_operand(&b, &a, depth)?;
            return Some(atom(format!(
                "{} {} {}",
                operand(left, SHIFT),
                comparison(operator, polarity),
                operand(right, SHIFT)
            )));
        }
        use crate::kernel::{BitvectorComparisonOp, MachineOperandView};
        if let Some((format, relation, operands)) = view.comparison() {
            let [left, right] = operands.map(MachineOperandView::written_input_view);
            let operator = BitvectorComparisonOp::Compare(format, relation);
            return self.machine_comparison(
                operator,
                left,
                right,
                comparison(operator.program_symbol(), polarity),
                depth,
            );
        }
        if let Some((format, operation, operands)) = view.overflow() {
            let [left, right] = operands.map(MachineOperandView::written_input_view);
            return self.overflow(format, operation, left, right, polarity, depth);
        }
        if let Some([left, right]) = view.written_algebraic_equality() {
            let left = self.algebraic(left, depth)?;
            let right = self.algebraic(right, depth)?;
            return Some(atom(format!(
                "{} {} {}",
                operand(left, SHIFT),
                if polarity { "==" } else { "!=" },
                operand(right, SHIFT)
            )));
        }

        if let Some(float) = view.float_predicate() {
            if !self.source_mode() {
                return None;
            }
            let single =
                float.operands().next()?.format() == crate::kernel::KernelFloatType::Float32;
            return match float {
                crate::kernel::FloatCondition::Identity { left, right } => {
                    let left = self.float_operand(left.written_operand()?, single, depth)?;
                    let right = self.float_operand(right.written_operand()?, single, depth)?;
                    let symbol = if polarity { "==" } else { "!=" };
                    Some(atom(format!(
                        "{} {symbol} {}",
                        operand(left, SHIFT),
                        operand(right, SHIFT)
                    )))
                }
                crate::kernel::FloatCondition::Comparison {
                    operator,
                    left,
                    right,
                } => {
                    use crate::kernel::ComparisonOperator as C;
                    if matches!(operator, C::Equal | C::NotEqual) {
                        let left = self.float_operand(left.written_operand()?, single, depth)?;
                        let right = self.float_operand(right.written_operand()?, single, depth)?;
                        return Some(negate(
                            format!("ieee_eq({}, {})", left.text, right.text),
                            polarity == (operator == C::Equal),
                        ));
                    }
                    let symbol = match operator {
                        C::Equal | C::NotEqual => unreachable!(),
                        C::LessThan => "<",
                        C::LessEqual => "<=",
                        C::GreaterThan => ">",
                        C::GreaterEqual => ">=",
                    };
                    let left = self.float_operand(left.written_operand()?, single, depth)?;
                    let right = self.float_operand(right.written_operand()?, single, depth)?;
                    // A float comparison with a NaN operand is false
                    // either way, so its negation keeps the `not`.
                    Some(negate(
                        format!(
                            "{} {symbol} {}",
                            operand(left, SHIFT),
                            operand(right, SHIFT)
                        ),
                        polarity,
                    ))
                }
                crate::kernel::FloatCondition::Classification {
                    classification,
                    value,
                } => {
                    let value = self.float_operand(value.written_operand()?, single, depth)?;
                    Some(negate(
                        format!(
                            "is{}({})",
                            format!("{classification:?}").to_ascii_lowercase(),
                            value.text
                        ),
                        polarity,
                    ))
                }
            };
        }
        view.pointer_equality()
            .expect("pointer equality")
            .with_written(|pair| match pair {
                crate::kernel::WrittenPointerEquality::Pointer([left, right]) => {
                    if self.source_mode()
                        && !left.is_wide()
                        && !right.is_wide()
                        && distinct_pointers_at_one_address(left, right)
                    {
                        if let Some(naming) = &self.labels.naming
                            && let (Some(left), Some(right)) = (
                                self.exact_pointer_value(left, naming),
                                self.exact_pointer_value(right, naming),
                            )
                        {
                            let operator = if polarity { "==" } else { "!=" };
                            return Some(atom(format!("{left} {operator} {right}")));
                        }
                        self.labels.count_placeholder();
                        let address = self.pointer(left.address(), depth)?;
                        return Some(atom(describe_pointer_comparison(&address.text, polarity)));
                    }
                    let left =
                        self.cvalue(&crate::kernel::ProgramValue::Pointer(left.clone()), depth)?;
                    let right =
                        self.cvalue(&crate::kernel::ProgramValue::Pointer(right.clone()), depth)?;
                    Some(atom(format!(
                        "{} {} {}",
                        operand(left, SHIFT),
                        if polarity { "==" } else { "!=" },
                        operand(right, SHIFT)
                    )))
                }
                crate::kernel::WrittenPointerEquality::Address([left, right]) => {
                    if !self.source_mode() {
                        if self.mode == Mode::ExactIdentity
                            && [left, right].iter().any(|p| {
                                crate::surface::proof_trace::pointer_definition(p).is_some()
                            })
                        {
                            return None;
                        }
                        // Without retained pointee types, do not claim two
                        // different named pointers form a well-typed source
                        // comparison.
                        if left != right && *left != Address::null() && *right != Address::null() {
                            return None;
                        }
                        let pointer = |p: &Address, labels: &MemoryStateLabels| {
                            if p == &Address::null() {
                                Some("0".to_owned())
                            } else {
                                labels.pointer_sources.get(p).cloned()
                            }
                        };
                        return Some(atom(format!(
                            "{} {} {}",
                            pointer(left, self.labels)?,
                            if polarity { "==" } else { "!=" },
                            pointer(right, self.labels)?
                        )));
                    }
                    let address_only = *left != Address::null() && *right != Address::null();
                    let left = self.pointer(left, depth)?;
                    let right = self.pointer(right, depth)?;
                    Some(atom(format!(
                        "{} {} {}",
                        if address_only {
                            format!("address({})", left.text)
                        } else {
                            operand(left, SHIFT)
                        },
                        if polarity { "==" } else { "!=" },
                        if address_only {
                            format!("address({})", right.text)
                        } else {
                            operand(right, SHIFT)
                        }
                    )))
                }
                crate::kernel::WrittenPointerEquality::Offset([left, right]) => {
                    if !self.source_mode() {
                        return None;
                    }
                    let left = self.offset(left.shared(), depth);
                    let right = self.offset(right.shared(), depth);
                    Some(atom(format!(
                        "{left} {} {right}",
                        if polarity { "==" } else { "!=" }
                    )))
                }
            })
    }

    fn integer_comparison_operand(
        &mut self,
        term: &crate::kernel::SharedIntegerTerm,
        opposite: &crate::kernel::SharedIntegerTerm,
        depth: usize,
    ) -> Option<Spelled> {
        fn observation(
            term: &crate::kernel::SharedIntegerTerm,
        ) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
            use crate::kernel::KernelTermNode as Node;
            let Node::MachineObservation { format, operand } = term.root().node() else {
                return None;
            };
            let word = match operand.node() {
                Node::MachineObservationInput { observation, .. } => observation.operand_view(),
                _ => MachineOperandView::Shared(operand),
            };
            Some((*format, word.written_input_view()))
        }
        // Observed arithmetic already establishes Integer context. A variable
        // on the other side keeps its declared spelling at the same format.
        if self.source_mode()
            && let Some((format, word)) = observation(term)
            && let Some(variable) = word.variable()
            && self.labels.source_types.get(variable) == Some(&format.program_type())
            && let Some((_, other)) = observation(opposite)
            && matches!(
                other.binary(),
                Some((
                    _,
                    MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply,
                    _
                ))
            )
            && let Some(name) = self.variable_name(*variable)
        {
            return Some(atom(name));
        }
        self.integer(term, depth)
    }

    fn machine_comparison(
        &mut self,
        operator: crate::kernel::BitvectorComparisonOp,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
        operator_text: &str,
        depth: usize,
    ) -> Option<Spelled> {
        let symbol = operator.program_symbol();
        let operand_type = operator.operand_type();
        let is_equality = symbol == "==";
        // A `uint32` order spells its operands as `uint32` values.
        if operand_type == "uint32" && !is_equality {
            if !self.source_mode() {
                return Some(atom(format!(
                    "{} {operator_text} {} (unsigned)",
                    self.exact_operand(left, Some(false), depth)?,
                    self.exact_operand(right, Some(false), depth)?
                )));
            }
            let left = comparison_operand(left, self.as_type(left, Hint::Unsigned32, depth)?);
            let right = comparison_operand(right, self.as_type(right, Hint::Unsigned32, depth)?);
            return Some(atom(format!(
                "{} {operator_text} {}",
                operand(left, SHIFT),
                operand(right, SHIFT)
            )));
        }
        if !self.source_mode() {
            if operand_type == "bits64" {
                return None;
            }
            let signed = if is_equality && operand_type == "uint32" {
                Some(false)
            } else if is_equality {
                [left, right].iter().find_map(|term| {
                    let variable = term.variable()?;
                    match self.labels.source_types.get(variable) {
                        Some(crate::kernel::ProgramType::Int32) => Some(true),
                        Some(crate::kernel::ProgramType::UInt32) => Some(false),
                        _ => None,
                    }
                })
            } else {
                Some(true)
            };
            return Some(atom(format!(
                "{} {operator_text} {}",
                self.exact_operand(left, signed, depth)?,
                self.exact_operand(right, signed, depth)?
            )));
        }
        let (left_spelling, right_spelling) = match operand_type {
            "int64" => (
                self.as_type(left, Hint::Int64, depth)?,
                self.as_type(right, Hint::Int64, depth)?,
            ),
            "uint64" => (
                self.as_type(left, Hint::UInt64, depth)?,
                self.as_type(right, Hint::UInt64, depth)?,
            ),
            "int32" if !is_equality => (
                self.as_type(left, Hint::Signed32, depth)?,
                self.as_type(right, Hint::Signed32, depth)?,
            ),
            _ => {
                // An equality reads its operands in whichever type one of
                // them shows, signed by default.
                let hint = self.hint_of(left).or_else(|| self.hint_of(right));
                let hint = match operand_type {
                    "int32" => hint.or(Some(Hint::Signed32)),
                    // A `uint32` equality reads its operands as `uint32`
                    // (rule K6).
                    "uint32" => hint.or(Some(Hint::Unsigned32)),
                    _ => hint,
                };
                (
                    self.bitvector_operand(left, hint, depth)?,
                    self.bitvector_operand(right, hint, depth)?,
                )
            }
        };
        Some(atom(format!(
            "{} {operator_text} {}",
            operand(comparison_operand(left, left_spelling), SHIFT),
            operand(comparison_operand(right, right_spelling), SHIFT)
        )))
    }

    /// An overflow test is the negation of `defined(a op b)`; a constant
    /// right operand reads as the bound it puts on the left one.
    fn overflow(
        &mut self,
        format: MachineIntegerType,
        operation: OverflowOperation,
        a: MachineOperandView<'_>,
        b: MachineOperandView<'_>,
        polarity: bool,
        depth: usize,
    ) -> Option<Spelled> {
        if format == MachineIntegerType::Int32
            && matches!(
                operation,
                OverflowOperation::Add | OverflowOperation::Subtract
            )
            && let Some((MachineIntegerType::Int32, bits)) = b.written_literal_bits()
        {
            let offset = constant_u32(bits) as i32 as i64;
            if offset == 0 {
                return Some(atom((!polarity).to_string()));
            }
            let addition = operation == OverflowOperation::Add;
            let lower = if addition { offset < 0 } else { offset > 0 };
            let bound = if addition {
                if lower {
                    i32::MIN as i64 - offset
                } else {
                    i32::MAX as i64 - offset
                }
            } else if lower {
                i32::MIN as i64 + offset
            } else {
                i32::MAX as i64 + offset
            };
            let op = match (lower, polarity) {
                (true, true) => "<",
                (true, false) => ">=",
                (false, true) => ">",
                (false, false) => "<=",
            };
            let value = self.bitvector_operand(a, Some(Hint::Signed32), depth)?;
            return Some(atom(format!("{} {op} {bound}", operand(value, SHIFT))));
        }
        if !self.source_mode() {
            return None;
        }
        let hint = if format == MachineIntegerType::Int64 {
            Hint::Int64
        } else {
            Hint::Signed32
        };
        let precedence = match operation.program_symbol() {
            "+" | "-" => ADD,
            "<<" => SHIFT,
            _ => MULTIPLY,
        };
        let left = self.bitvector_operand(a, Some(hint), depth)?;
        let right = self.bitvector_operand(b, Some(hint), depth)?;
        let operation = format!(
            "{} {} {}",
            operand(left, precedence),
            operation.program_symbol(),
            operand(right, precedence + 1)
        );
        Some(if polarity {
            spelled(format!("not defined({operation})"), NOT)
        } else {
            atom(format!("defined({operation})"))
        })
    }

    /// The exact policy's operand spelling, kept for proof traces.
    fn exact_operand(
        &mut self,
        value: MachineOperandView<'_>,
        signed: Option<bool>,
        depth: usize,
    ) -> Option<String> {
        if signed == Some(true)
            && matches!(value.cast(), Some((MachineCastSpelling::UInt32From64, ..)))
        {
            let value = self.bitvector_operand(value, None, depth)?;
            return Some(cast("int32", value).text);
        }
        if let Some((MachineIntegerType::UInt32, value)) = value.written_literal_bits() {
            return Some(constant_u32(value).to_string());
        }
        if let Some(value) = value.written_word32_bits() {
            return match signed {
                Some(true) => Some((constant_u32(value) as i32).to_string()),
                Some(false) => Some(constant_u32(value).to_string()),
                None if constant_u32(value) <= i32::MAX as u32 => {
                    Some(constant_u32(value).to_string())
                }
                None => None,
            };
        }
        self.bitvector_operand(value, None, depth)
            .map(|spelling| operand(comparison_operand(value, spelling), SHIFT))
    }

    /// `value` read as `hint`: a constant written in that type and any
    /// other operand of another known type converted with a cast.
    fn as_type(
        &mut self,
        value: MachineOperandView<'_>,
        hint: Hint,
        depth: usize,
    ) -> Option<Spelled> {
        let literal = matches!(
            value.written_literal_bits(),
            Some((
                crate::kernel::MachineIntegerType::Int32
                    | crate::kernel::MachineIntegerType::UInt32
                    | crate::kernel::MachineIntegerType::Int64
                    | crate::kernel::MachineIntegerType::UInt64,
                _
            ))
        );
        let own = self.hint_of(value);
        let needs_cast = !literal
            && match (hint, own) {
                // An operand of unknown type in an unsigned order is shown
                // converted, since an `int32` reading is the default.
                (Hint::Unsigned32, None) => true,
                (_, None) => false,
                (Hint::Signed32, Some(Hint::Narrow { .. })) => false,
                (Hint::Unsigned32, Some(Hint::Narrow { signed: false })) => false,
                (wanted, Some(own)) => wanted != own,
            };
        // A value of unknown type shown converted keeps its own constants
        // plain: `(x + 1) as uint32`.
        let inner_hint = if hint == Hint::Unsigned32 && own.is_none() && !literal {
            None
        } else {
            Some(hint)
        };
        let spelled_value = match value.written_literal_bits() {
            // A constant in a 64-bit comparison is written in that type.
            Some((MachineIntegerType::Int64, bits)) if hint == Hint::UInt64 => {
                atom(format!("{}u64", constant_i64(bits) as u64))
            }
            Some((MachineIntegerType::UInt64, bits)) if hint == Hint::Int64 => {
                atom(format!("{}i64", constant_u64(bits) as i64))
            }
            _ => self.operand_as(value, inner_hint, depth)?,
        };
        if !needs_cast {
            return Some(spelled_value);
        }
        let name = match hint {
            Hint::Signed32 => "int32",
            Hint::Unsigned32 => "uint32",
            Hint::Int64 => "int64",
            Hint::UInt64 => "uint64",
            Hint::Narrow { .. } => return Some(spelled_value),
        };
        Some(cast(name, spelled_value))
    }

    /// `value` spelled as an operand read as `hint`. A 64-bit load is
    /// signless, so the type its place states decides whether the operand
    /// shows a conversion: a `size_t` field in an `int64` sum is
    /// `(b->offset as int64) + 1i64`.
    fn operand_as(
        &mut self,
        value: MachineOperandView<'_>,
        hint: Option<Hint>,
        depth: usize,
    ) -> Option<Spelled> {
        self.spelled_load_type = None;
        let spelled_value = self.bitvector_operand(value, hint, depth)?;
        let wanted = match hint {
            Some(Hint::Int64) => "int64",
            Some(Hint::UInt64) => "uint64",
            _ => return Some(spelled_value),
        };
        let converted = (value.read_kind() == Some(crate::kernel::LoadKind::Bits64))
            && self
                .spelled_load_type
                .and_then(Hint::of_type)
                .is_some_and(|spelled| Some(spelled) != hint);
        Some(if converted {
            cast(wanted, spelled_value)
        } else {
            spelled_value
        })
    }

    /// The source type of a term, where it shows.
    fn hint_of(&mut self, value: MachineOperandView<'_>) -> Option<Hint> {
        if let MachineOperandView::Shared(root) = value {
            if let Some(hint) = self.machine_hints.get(&root.id()) {
                return *hint;
            }
            let hint = self.written_hint(value);
            self.machine_hints.insert(root.id(), hint);
            return hint;
        }
        self.written_hint(value)
    }

    fn written_hint(&mut self, value: MachineOperandView<'_>) -> Option<Hint> {
        use crate::kernel::WrittenMachineLeaf as Leaf;
        use MachineIntegerType as T;
        let value = value.written_input_view();
        match value.written_leaf() {
            Some(Leaf::Literal(T::Int64, _)) => return Some(Hint::Int64),
            Some(Leaf::Literal(T::UInt64, _)) => return Some(Hint::UInt64),
            Some(Leaf::Literal(T::UInt32, _)) => return Some(Hint::Unsigned32),
            Some(Leaf::Variable(variable)) => {
                return self
                    .labels
                    .source_types
                    .get(&variable)
                    .and_then(|ty| Hint::of_type(*ty))
                    .or_else(|| {
                        crate::kernel::registered_load_kind_for_variable(&variable)
                            .and_then(Hint::of_load)
                    });
            }
            Some(_) => return None,
            None => {}
        }
        if let Some(kind) = value.read_kind() {
            return Hint::of_load(kind);
        }
        if let Some((_, _, destination, _)) = value.cast() {
            return Hint::of_machine(destination);
        }
        if let Some(destination) = value.integer_conversion_destination() {
            return Hint::of_machine(destination);
        }
        if let Some((_, [yes, no])) = value.conditional_view() {
            return self.hint_of(yes).or_else(|| self.hint_of(no));
        }
        if let Some((format, MachineUnaryOp::BitwiseNot, inner)) = value.unary() {
            return match format {
                T::Int64 | T::UInt64 => Hint::of_machine(format),
                T::Int32 => self.hint_of(inner),
                _ => None,
            };
        }
        let (format, operator, [left, right]) = value.binary()?;
        match (format, operator) {
            (T::Int64 | T::UInt64, _) => Hint::of_machine(format),
            (
                T::UInt32,
                MachineBinaryOp::Divide | MachineBinaryOp::Remainder | MachineBinaryOp::ShiftRight,
            ) => Some(Hint::Unsigned32),
            _ => self.hint_of(left).or_else(|| self.hint_of(right)),
        }
    }

    fn constant(&self, value: u32, hint: Option<Hint>) -> Option<Spelled> {
        match hint {
            Some(Hint::Unsigned32) if self.source_mode() => {
                Some(atom(typed_literal(value.to_string(), "u32")))
            }
            Some(Hint::Narrow { signed: false }) | Some(Hint::Unsigned32) => {
                Some(atom(value.to_string()))
            }
            _ if self.source_mode() || value <= i32::MAX as u32 => {
                let value = value as i32;
                Some(if value < 0 {
                    spelled(value.to_string(), UNARY)
                } else {
                    atom(value.to_string())
                })
            }
            _ => None,
        }
    }

    fn term(&mut self, term: &Term, depth: usize) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        match term {
            Term::Bitvector32(value) => {
                self.bitvector_operand(value.operand_view(), None, depth + 1)
            }
            Term::Integer(value) => {
                if let Some(observation) = value
                    .root()
                    .and_then(crate::kernel::KernelTerm::exact_shared_integer_observation)
                {
                    if let Err(elided) = self.enter(depth + 1) {
                        return elided;
                    }
                    self.integer_observation(&observation, depth + 2)
                } else {
                    self.native_integer(value.old_form(), depth + 1)
                }
            }
            Term::Condition(condition)
                if let Some(value) = condition.producer_view().constant() =>
            {
                Some(atom(value.to_string()))
            }
            Term::ProgramValue(value) => self.stored_cvalue(value.retained(), depth + 1),
            Term::Algebraic(value) => self.algebraic(value.old_form(), depth + 1),
            Term::Sequence(value) => self.sequence(value, depth + 1),
            _ if !self.source_mode() => None,
            Term::Condition(condition) => {
                self.condition_operand(condition.producer_view(), true, depth + 1)
            }
            Term::PointerOffset(offset) => Some(atom(self.offset(offset.root(), depth + 1))),
            Term::ArrayReadPoint(point) => {
                Some(atom(self.state_phrase(point.seen_memory().memory())))
            }
            Term::ExecutionState(state) => Some(atom(self.state_phrase(state.memory()))),
        }
    }

    fn sequence(
        &mut self,
        sequence: &crate::kernel::SequenceTerm,
        depth: usize,
    ) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        use crate::kernel::SequenceTermNode;
        match sequence.node.as_ref() {
            SequenceTermNode::Literal(values) => {
                let mut elements = Vec::new();
                for index in 0..values.len() {
                    if self.remaining == 0 {
                        if !self.source_mode() {
                            return None;
                        }
                        elements.push("…".into());
                        break;
                    }
                    let value = match values.retained_element(index) {
                        Some(value) => self.stored_cvalue(value, depth + 1),
                        None => self.cvalue(values.get(index)?, depth + 1),
                    }?;
                    elements.push(value.text);
                }
                Some(atom(format!("[{}]", elements.join(", "))))
            }
            SequenceTermNode::Concat(left, right) => Some(spelled(
                format!(
                    "{} ++ {}",
                    operand(self.sequence(left, depth + 1)?, ADD),
                    operand(self.sequence(right, depth + 1)?, ADD + 1)
                ),
                ADD,
            )),
        }
    }

    fn offset(&mut self, offset: &crate::kernel::SharedAddressOffset, depth: usize) -> String {
        match offset.written_offset_view() {
            OffsetView::Constant(bytes) => bytes.to_string(),
            OffsetView::Variable(variable) => self
                .variable_name(variable)
                .unwrap_or_else(|| self.unnamed_variable(variable)),
            OffsetView::Add(left, right) => format!(
                "{} + {}",
                self.offset(left, depth + 1),
                self.offset(right, depth + 1)
            ),
            OffsetView::Int32Scaled { index, byte_width }
            | OffsetView::Int64Scaled {
                index, byte_width, ..
            } => {
                let value = self
                    .bitvector_operand(index.operand_view_preserving_casts(), None, depth + 1)
                    .map_or_else(|| "…".into(), |value| operand(value, MULTIPLY));
                if byte_width == 1 {
                    value
                } else {
                    format!("{value} * {byte_width}")
                }
            }
        }
    }

    /// Keep the float type and exact bits in every literal operand.
    fn float_operand(
        &mut self,
        value: &OldMachineTerm,
        single: bool,
        depth: usize,
    ) -> Option<Spelled> {
        if !value.written_literal_bits().is_some() {
            return self.bitvector(value, None, depth);
        }
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let value = if single {
            crate::kernel::float32(value.clone())
        } else {
            crate::kernel::float64(value.clone())
        };
        crate::surface::diagnostics::exact_float_literal_spelling(&value).map(atom)
    }

    /// A float operand, spelled from its retained root.
    fn float_root(
        &mut self,
        view: crate::kernel::FloatOperandView<'_>,
        depth: usize,
    ) -> Option<Spelled> {
        use crate::kernel::{FloatOperandView, KernelTermNode as Node};
        let root = match view {
            // Transitional: a native payload is its supplied word.
            FloatOperandView::Native(_, word) => return self.bitvector(word, None, depth),
            FloatOperandView::Shared(root) => root,
        };
        match root.node() {
            // Transitional: an imported scalar is its supplied word.
            Node::ImportedScalar(input) => return self.bitvector(input.value(), None, depth),
            // Transitional: an argument is its selected producer's word.
            Node::ObservedArgument(_) | Node::CallArgument(_) => {
                return self.bitvector(view.written_operand()?, None, depth);
            }
            // Transitional: no retained float match is spelled yet.
            Node::Match(_) => return self.bitvector(view.written_operand()?, None, depth),
            _ => {}
        }
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let depth = depth + 1;
        match root.node() {
            Node::FloatLiteral { carrier, bits } => {
                self.machine_leaf(WrittenMachineLeaf::Literal(*carrier, *bits), None, depth)
            }
            Node::Variable(variable) => {
                self.machine_leaf(WrittenMachineLeaf::Variable(*variable), None, depth)
            }
            Node::FloatRead(read) => {
                let (point, address) = read.parts();
                self.named_load_at(
                    point,
                    &address.export().ok()?,
                    view.format().load_kind(),
                    depth,
                )
            }
            Node::FloatConvert { .. } => {
                if !self.source_mode() {
                    return None;
                }
                let (name, source) = view.written_conversion()?;
                let float = FloatOperandView::from_shared(source);
                if name == "c_float32_to_float64" {
                    let child = self.float_child(float?, depth)?;
                    return Some(cast("double", child));
                }
                let argument = match float {
                    Some(float) => self.float_root(float, depth)?,
                    None => {
                        self.bitvector_operand(MachineOperandView::Shared(source), None, depth)?
                    }
                };
                Some(atom(format!("{name}({})", argument.text)))
            }
            Node::FloatNegate { .. } => {
                if !self.source_mode() {
                    return None;
                }
                let inner = self.float_child(view.negate()?, depth)?;
                Some(spelled(format!("-{}", operand(inner, UNARY)), UNARY))
            }
            Node::FloatBinary { .. } => {
                if !self.source_mode() {
                    return None;
                }
                let (operator, [left, right]) = view.binary()?;
                let operator = match view.format() {
                    crate::kernel::KernelFloatType::Float32 => {
                        crate::kernel::BitvectorBinaryOp::Float32(operator)
                    }
                    crate::kernel::KernelFloatType::Float64 => {
                        crate::kernel::BitvectorBinaryOp::Float64(operator)
                    }
                };
                let left = self.float_child(left, depth)?;
                let right = self.float_child(right, depth)?;
                Some(binary_spelling(operator.program_symbol(), left, right))
            }
            Node::FloatCall(_) => {
                if !self.source_mode() {
                    return None;
                }
                let (name, arguments) = view.call()?;
                self.kernel_call(name, arguments, depth)
            }
            Node::ImportedScalar(_)
            | Node::ObservedArgument(_)
            | Node::CallArgument(_)
            | Node::Match(_) => unreachable!("spelled above"),
            _ => unreachable!("not a float node"),
        }
    }

    /// An operand of a float operation keeps a literal's type and exact bits.
    fn float_child(
        &mut self,
        view: crate::kernel::FloatOperandView<'_>,
        depth: usize,
    ) -> Option<Spelled> {
        if view.literal().is_none() {
            return self.float_root(view, depth);
        }
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        crate::surface::diagnostics::exact_float_operand_spelling(view).map(atom)
    }

    /// A Click call over retained argument terms.
    fn kernel_call(
        &mut self,
        name: &str,
        arguments: &[crate::kernel::KernelTerm],
        depth: usize,
    ) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        if name.len() > 256 {
            return None;
        }
        if name.starts_with('$') && self.source_mode() {
            self.labels.count_placeholder();
        }
        let mut spelled_arguments = Vec::new();
        for argument in arguments {
            spelled_arguments.push(self.kernel_argument(argument, depth + 1)?.text);
        }
        self.spelled_call(name, &spelled_arguments)
    }

    /// A call argument, spelled as a value of its type.
    fn kernel_argument(
        &mut self,
        argument: &crate::kernel::KernelTerm,
        depth: usize,
    ) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        if let Ok(value) = crate::kernel::KernelTermExport::float(argument) {
            return self.cvalue(&value, depth + 1);
        }
        if let crate::kernel::KernelType::Program(ty) = argument.ty()
            && let Some(format) = MachineIntegerType::from_program_type(*ty)
        {
            if let Err(elided) = self.enter(depth + 1) {
                return elided;
            }
            return self.machine_cvalue(format, MachineOperandView::Shared(argument), depth + 2);
        }
        // Transitional: other argument types are spelled from their stored value.
        let stored = crate::kernel::StoredProgramValue::from(
            crate::kernel::ExecutionValue::Shared(argument.clone()),
        );
        self.cvalue(stored.retained().old_form(), depth + 1)
    }

    fn bitvector(
        &mut self,
        value: &OldMachineTerm,
        hint: Option<Hint>,
        depth: usize,
    ) -> Option<Spelled> {
        self.bitvector_operand(MachineOperandView::Old(value), hint, depth)
    }

    fn bitvector_operand(
        &mut self,
        view: MachineOperandView<'_>,
        hint: Option<Hint>,
        depth: usize,
    ) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let depth = depth + 1;
        let view = Renderer::written_machine_view(view);
        if let MachineOperandView::Shared(root) = view
            && root.ty() == &crate::kernel::KernelType::Bool
        {
            let guard = BooleanOperandView::Shared(root);
            if let Some(truth) = guard.constant() {
                return self.machine_leaf(
                    WrittenMachineLeaf::Literal(MachineIntegerType::UInt8, u128::from(truth)),
                    hint,
                    depth,
                );
            }
            return if self.source_mode() {
                self.condition_operand(guard, true, depth)
            } else {
                None
            };
        }
        if let Some(application) = view.counted_application() {
            return self.application_count(application, depth);
        }
        if let Some(leaf) = view.written_leaf() {
            return self.machine_leaf(leaf, hint, depth);
        }
        if let Some((accumulator, item, [start, end, initial, body])) = view.fold() {
            let start = self.bitvector_operand(start, None, depth)?;
            let end = self.bitvector_operand(end, None, depth)?;
            let initial = self.bitvector_operand(initial, hint, depth)?;
            let accumulator = self.written_binder(accumulator, Some("acc"));
            let item = self.written_binder(item, Some("k"));
            let body = self.bitvector_operand(body, hint, depth);
            self.bound.pop();
            self.bound.pop();
            return Some(atom(format!(
                "({}..{}).fold({}, |{accumulator}, {item}| {{ {} }})",
                operand(start, ADD),
                operand(end, ADD),
                initial.text,
                body?.text,
            )));
        }
        if let Some((spelling, from, to, child)) = view.cast() {
            use MachineCastSpelling as C;
            if !self.source_mode() && spelling != C::UInt32From64 {
                return None;
            }
            let inner_hint = match spelling {
                C::Int64FromUInt32 | C::UInt64From32 => Some(Hint::Unsigned32),
                C::Int64From32 | C::UInt64FromInt32 => Some(Hint::Signed32),
                C::UInt64FromInt64 => Some(Hint::Int64),
                C::Generic => Hint::of_machine(from),
                C::UInt32From64 => None,
            };
            // The operand is read as the conversion's source type. A word of
            // the other signedness, such as the `uint64` address difference
            // a pointer subtraction reads as `ptrdiff_t`, shows that reading:
            // `((a - b) as int64) as uint64`, which lowers back to the same
            // two conversions.
            let inner = match inner_hint {
                Some(inner_hint) => self.as_type(child, inner_hint, depth)?,
                None => self.bitvector_operand(child, inner_hint, depth)?,
            };
            return Some(cast(machine_type_spelling(to), inner));
        }
        if let Some((to, value)) = view.boolean_conversion() {
            if !self.source_mode() {
                return None;
            }
            let condition = self.condition_operand(value.producer_view(), true, depth)?;
            return if to == crate::kernel::MachineIntegerType::UInt8 {
                Some(condition)
            } else {
                // A cast of a comparison, `(x != 0) as int32`, keeps the
                // comparison together.
                let view = value.producer_view();
                let condition = if view.variable().is_some()
                    || view.constant().is_some()
                    || view.call_name().is_some()
                {
                    condition
                } else {
                    atom(format!("({})", condition.text))
                };
                Some(cast(machine_type_spelling(to), condition))
            };
        }
        if let Some((destination, operand)) = view.stored_integer_conversion() {
            if !self.source_mode() {
                return None;
            }
            let value = self.integer(&operand, depth)?;
            return Some(atom(format!(
                "to_{}({})",
                machine_type_spelling(destination),
                value.text
            )));
        }
        if let Some((guard, [yes, no])) = view.conditional_view() {
            if !self.source_mode() {
                return None;
            }
            let guard = self.condition_operand(guard, true, depth)?;
            let yes = self.bitvector_operand(yes, hint, depth)?;
            let no = self.bitvector_operand(no, hint, depth)?;
            return Some(spelled(
                format!(
                    "if {} {{ {} }} else {{ {} }}",
                    guard.text, yes.text, no.text
                ),
                0,
            ));
        }
        if let Some((point, address, kind)) = view.written_read_point()
            && kind != crate::kernel::LoadKind::SliceCount
        {
            return self.named_load_at(point, &address, kind, depth);
        }
        if let Some((format, op, [left, right])) = view.binary() {
            use MachineBinaryOp as Op;
            if (format, op) == (MachineIntegerType::Int64, Op::Subtract)
                && let Some(difference) = self.parameter_pointer_difference(left, right)
            {
                return Some(difference);
            }
            if !self.source_mode()
                && !matches!(
                    (format, op),
                    (
                        MachineIntegerType::Int32,
                        Op::Add | Op::Subtract | Op::Multiply
                    ) | (
                        MachineIntegerType::UInt64,
                        Op::Add | Op::Subtract | Op::Multiply | Op::Divide | Op::Remainder
                    )
                )
            {
                return None;
            }
            let symbol = crate::kernel::BitvectorBinaryOp::Machine(format, op).program_symbol();
            let operand_hint = self.hint_of(view).or(hint);
            let right_hint = if matches!(symbol, "<<" | ">>") {
                None
            } else {
                operand_hint
            };
            let left = self.operand_as(left, operand_hint, depth)?;
            let right = self.operand_as(right, right_hint, depth)?;
            return Some(binary_spelling(symbol, left, right));
        }
        if let Some((_, MachineUnaryOp::BitwiseNot, child)) = view.unary() {
            if !self.source_mode() {
                return None;
            }
            let child = self.bitvector_operand(child, hint, depth)?;
            return Some(spelled(format!("~{}", operand(child, UNARY)), UNARY));
        }
        if view.is_match() {
            if !self.source_mode() {
                return None;
            }
            let matched = view.matched()?;
            let scrutinee = self.algebraic(matched.scrutinee, depth)?;
            let arms = matched.arms();
            let single_arm = arms.len() == 1;
            let mut spelled_arms = Vec::new();
            for arm in arms {
                let bindings = arm.written_bindings()?;
                if single_arm
                    && let Some(body) = arm.body.variable()
                    && let Some(index) = projected_binding(arm.variant, &bindings, *body)
                {
                    return Some(atom(crate::surface::tuples::spell_projection(
                        &scrutinee.text,
                        index,
                    )));
                }
                let (pattern, bound) = self.arm_pattern(arm.variant, &bindings, arm.binding_names);
                let body = self.bitvector_operand(arm.body, hint, depth);
                self.bound.truncate(self.bound.len() - bound);
                spelled_arms.push(format!("{pattern} => {}", body?.text));
            }
            return Some(atom(format!(
                "match {} {{ {} }}",
                scrutinee.text,
                spelled_arms.join(", ")
            )));
        }
        if let Some((name, words)) = view.word_call() {
            if !self.source_mode() {
                return None;
            }
            if let Some(layout) = crate::kernel::layout_term_spelling(name, words.len()) {
                return Some(atom(crate::languages::display_source_names(&layout)));
            }
            if name == "c_float32_to_float64" && words.len() == 1 {
                let child = words.iter().next()?;
                let child = match child.literal() {
                    Some(literal) => self.float_operand(&literal, true, depth)?,
                    None => self.bitvector_operand(child, None, depth)?,
                };
                return Some(cast("double", child));
            }
            let arguments = words
                .iter()
                .map(|word| {
                    self.bitvector_operand(word, None, depth)
                        .map(|value| value.text)
                })
                .collect::<Option<Vec<_>>>()?;
            return Some(atom(format!("{name}({})", arguments.join(", "))));
        }
        if let MachineOperandView::Shared(root) = view
            && let crate::kernel::KernelTermNode::Call { name, arguments } = root.node()
        {
            if !self.source_mode() {
                return None;
            }
            let arguments = arguments
                .iter()
                .map(|slot| slot.boolean_call_argument_descriptor().ok())
                .collect::<Option<Vec<_>>>()?;
            return self.call(name, &arguments, depth);
        }
        if let Some(address) = view.integer_address() {
            if !self.source_mode() {
                return None;
            }
            return Some(cast(
                "uint64",
                self.pointer(&address.export().ok()?, depth)?,
            ));
        }
        let written = view.written_predicate_operand();
        let value = written.as_ref();
        use OldMachineTerm as B;
        if let B::MemoryLoad(_, read, crate::kernel::LoadKind::SliceCount) = value {
            let place = self.place_at(read.load().cell(), depth);
            return Some(atom(slice_component("len", &place, false)));
        }
        if !self.source_mode() {
            return None;
        }
        if let Some((operator, left, right)) = value.as_binary() {
            use crate::kernel::BitvectorBinaryOp as Op;
            let single = match operator {
                Op::Float32(_) => true,
                Op::Float64(_) => false,
                Op::Machine(..) => return self.bitvector(value, hint, depth),
            };
            let left = self.float_operand(left, single, depth)?;
            let right = self.float_operand(right, single, depth)?;
            return Some(binary_spelling(operator.program_symbol(), left, right));
        }
        if let Some((operator, inner)) = value.as_unary() {
            use crate::kernel::BitvectorUnaryOp as U;
            let single = match operator {
                U::Float32Negate => true,
                U::Float64Negate => false,
                _ => return self.bitvector(value, hint, depth),
            };
            let inner = self.float_operand(inner, single, depth)?;
            return Some(spelled(format!("-{}", operand(inner, UNARY)), UNARY));
        }
        match value {
            B::RangeFold { .. } => {
                self.bitvector_operand(MachineOperandView::Old(value), hint, depth)
            }
            B::ClickFunctionApplication {
                name, arguments, ..
            } => self.call(name, arguments, depth),
            _ => self.placeholder(|_| "<value>".into()),
        }
    }

    fn machine_leaf(
        &mut self,
        leaf: WrittenMachineLeaf,
        hint: Option<Hint>,
        depth: usize,
    ) -> Option<Spelled> {
        match leaf {
            WrittenMachineLeaf::Literal(MachineIntegerType::Int32, bits) => {
                self.constant(bits as u32, hint)
            }
            WrittenMachineLeaf::Literal(MachineIntegerType::UInt32, bits) => {
                self.constant(bits as u32, Some(Hint::Unsigned32))
            }
            WrittenMachineLeaf::Literal(format, bits) => {
                let value =
                    crate::kernel::MachineIntegerConstant::from_term_bits(format.format(), bits)
                        .to_integer();
                let width = format.format().bits();
                if width < 32 {
                    Some(atom(value.to_string()))
                } else {
                    let sign = if format.format().is_signed() {
                        'i'
                    } else {
                        'u'
                    };
                    Some(atom(format!("{value}{sign}{width}")))
                }
            }
            WrittenMachineLeaf::Variable(variable) => self.machine_variable(&variable, depth),
            WrittenMachineLeaf::ThreadHandle(_) => self.placeholder(|_| "<value>".into()),
        }
    }

    /// `x - y` for two named pointer parameters of one element width. Their
    /// addresses share the external-argument base and keep their coordinates
    /// as `int32` element indices, so lowering `x - y` subtracts the two
    /// sign-extended coordinates: the term this spelling is asked about.
    fn parameter_pointer_difference(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> Option<Spelled> {
        let coordinate = |view: MachineOperandView<'_>| match view.cast()? {
            (MachineCastSpelling::Int64From32, _, _, child) => child.variable().copied(),
            _ => None,
        };
        let coordinates = [coordinate(left)?, coordinate(right)?];
        let mut found = [None, None];
        for (pointer, name) in &self.labels.pointer_sources {
            if pointer.base != crate::kernel::AddressBase::ExternalArgument {
                continue;
            }
            let OffsetView::Int32Scaled { index, byte_width } = pointer.offset.view() else {
                continue;
            };
            let Some(variable) = index.operand_view().variable().copied() else {
                continue;
            };
            for (slot, wanted) in found.iter_mut().zip(coordinates) {
                // Prefer the shortest, then first, name for one parameter so
                // the spelling does not depend on map order.
                if variable == wanted
                    && slot.is_none_or(|(current, _): (&str, _)| {
                        (name.len(), name.as_str()) < (current.len(), current)
                    })
                {
                    *slot = Some((name.as_str(), byte_width));
                }
            }
        }
        let [Some((left, left_width)), Some((right, right_width))] = found else {
            return None;
        };
        (left_width == right_width).then(|| spelled(format!("{left} - {right}"), ADD))
    }

    fn machine_variable(&mut self, variable: &Variable, depth: usize) -> Option<Spelled> {
        if variable.counted_slice().is_some() {
            return self.slice_count_variable(*variable, depth);
        }
        if self.mode == Mode::ExactIdentity && crate::kernel::is_load_variable(variable) {
            return None;
        }
        if let Some(name) = self.variable_name(*variable) {
            return Some(atom(name));
        }
        // A value no binder, current local or recent state names is
        // spelled at the recorded point that introduced it, instead of
        // `<unnamed A>`. This only fills gaps in the older name tables above;
        // which source should win belongs to routing this renderer through
        // the canonical raiser.
        if let Some(name) = self.labels.introduced_variable_name(*variable) {
            return Some(atom(name));
        }
        if let Some((memory, pointer)) = crate::kernel::registered_load_for_variable(variable) {
            return self.load(
                memory.memory(),
                &pointer,
                crate::kernel::registered_load_kind_for_variable(variable)?,
                depth,
            );
        }
        if let Some(origin) = self.labels.model_field_origin(*variable) {
            return match origin
                .entry_surface()
                .or_else(|| self.labels.raised_model_field(*variable, false))
            {
                Some(field) => Some(atom(field)),
                None => self.placeholder(|printer| printer.unnamed_variable(*variable)),
            };
        }
        let entry_count = self.labels.population_entry_count(*variable);
        if let Some(count) = &entry_count
            && let Some(member) = &count.member
        {
            let member = self.resource_arguments(&count.family, &member.clone().into());
            return Some(atom(format!("old(count({member}))")));
        }
        if let Some(count) = entry_count
            && let Some(anchor) = self.pointer(&count.anchor, depth + 1)
        {
            let wildcards = ", _".repeat(count.wildcards);
            return Some(atom(format!(
                "old(count({}({}{wildcards})))",
                count.family, anchor.text
            )));
        }
        self.placeholder(|printer| printer.unnamed_variable(*variable))
    }

    /// The place `pointer` addresses, without a state qualifier: a source
    /// cell where the naming tables have one, else a dereference.
    fn place_at(&mut self, pointer: &Address, depth: usize) -> String {
        if let Some(referent) = self.reference_referent(pointer) {
            return referent;
        }
        let tables = self.labels.naming.clone();
        if let Some((parameters, arguments)) = tables.as_deref()
            && let Some(cell) = crate::surface::diagnostics::diagnostic_source_cell(
                pointer,
                ParameterBinding::new(parameters, arguments),
            )
        {
            return cell;
        }
        match self.pointer(pointer, depth) {
            Some(address) => dereference(address),
            None => "…".into(),
        }
    }

    fn named_load_at(
        &mut self,
        point: &crate::kernel::ProgramPoint,
        address: &Address,
        kind: crate::kernel::LoadKind,
        depth: usize,
    ) -> Option<Spelled> {
        if self.source_mode()
            && !self.labels.source_read_names.is_empty()
            && let Some(name) = self.labels.source_read_name_for((
                crate::kernel::KernelMemoryRead::at(point.clone(), address),
                kind,
            ))
        {
            return Some(atom(name.to_owned()));
        }
        self.load_at(point, address, kind, depth)
    }

    fn load_at(
        &mut self,
        point: &crate::kernel::ProgramPoint,
        address: &Address,
        kind: crate::kernel::LoadKind,
        depth: usize,
    ) -> Option<Spelled> {
        // A detached memory can remember where it first occurred. Only a
        // read on a path selected a point of its own.
        let Some(id) = point.read_version_id() else {
            return self.load(point.seen_memory().memory(), address, kind, depth);
        };
        if self.mode == Mode::ExactIdentity {
            return None;
        }
        // A report may give one point several source selectors. The established
        // memory spelling keeps the first such selector and its declarations.
        // A current view can also still select the same untouched cell version.
        let memory_name = self
            .labels
            .source_memory_context(point.seen_memory().memory())
            .map(|(name, _)| name);
        let selected_name = self
            .labels
            .source_points
            .get(&id)
            .map(|(name, _)| name.as_str());
        if memory_name.is_some() && memory_name == selected_name
            || memory_name == Some(ENTRY_POINT) && point.is_entry_read()
            || memory_name == Some("current")
                && self.labels.current_state.as_ref().is_some_and(|state| {
                    let current = state.program_point();
                    current.names_read_view(point)
                        || kind
                            .scalar_read_type()
                            .and_then(|ty| current.read_version(address, ty))
                            .is_some_and(|version| version.names_read_view(point))
                })
        {
            return self.load(point.seen_memory().memory(), address, kind, depth);
        }
        // Detached and projected memories can carry a legacy origin that no
        // recorded view names. They use the established memory spelling.
        let Some((point, naming)) = self.labels.source_read_context(point) else {
            return self.load(point.seen_memory().memory(), address, kind, depth);
        };
        let outer = self.before_return;
        self.before_return = outer || point.is_some();
        let outer_naming = std::mem::replace(&mut self.labels.naming, naming.clone());
        let place = if self.source_mode()
            && let Some(referent) = self.reference_referent(address)
        {
            Some(atom(referent))
        } else {
            self.load_place(&naming, address, kind, depth)
        };
        self.labels.naming = outer_naming;
        self.before_return = outer;
        let place = place?;
        Some(match point.as_deref() {
            None | Some("current") => place,
            Some(ENTRY_POINT) => atom(format!("old({})", place.text)),
            Some(point) if point.len() <= 256 => atom(format!("at({point}, {})", place.text)),
            _ => return None,
        })
    }

    fn load(
        &mut self,
        memory: &SymbolicMemory,
        pointer: &Address,
        kind: crate::kernel::LoadKind,
        depth: usize,
    ) -> Option<Spelled> {
        if self.mode == Mode::ExactIdentity {
            return None;
        }
        let context = self
            .labels
            .source_memory_context(memory)
            .map(|(point, naming)| (point.len() <= 256, std::sync::Arc::new(naming.clone())));
        if !self.source_mode() && context.is_none() {
            return None;
        }
        if self.source_mode()
            && let Some(referent) = self.reference_referent(pointer)
        {
            return self.qualify(memory, atom(referent));
        }
        let naming = match &context {
            Some((true, naming)) => Some(naming.clone()),
            Some((false, _)) => return None,
            None => self.labels.naming.clone(),
        };
        self.place_read_in(memory, |printer| {
            printer.load_place(&naming, pointer, kind, depth)
        })
    }

    /// The place a load reads, before its memory qualifies it.
    fn load_place(
        &mut self,
        naming: &Option<std::sync::Arc<NamingTables>>,
        pointer: &Address,
        kind: crate::kernel::LoadKind,
        depth: usize,
    ) -> Option<Spelled> {
        let cell = naming.as_deref().and_then(|naming| {
            if let Some(model) = crate::surface::diagnostics::diagnostic_model_load_cell(
                pointer,
                kind,
                ParameterBinding::new(&naming.0, &naming.1),
            ) {
                return Some((model, None));
            }
            if let Some((field, field_type)) =
                crate::surface::diagnostics::diagnostic_aggregate_parameter_load_cell(
                    pointer,
                    kind,
                    ParameterBinding::new(&naming.0, &naming.1),
                )
            {
                return Some((field, Some(field_type)));
            }
            // An address spelling alone does not establish the type of a
            // read. Keep only bases whose declared element has this exact
            // load kind.
            let (names, values): (Vec<_>, Vec<_>) = naming
                .0
                .iter()
                .zip(&naming.1)
                .filter(|(name, _)| name.name().len() <= 256)
                .filter(|(_, value)| match value {
                    crate::kernel::ProgramExpression::Value(literal_value)
                        if let Some(base) = literal_value.value().pointer() =>
                    {
                        base.program_type()
                            .pointee_type()
                            .and_then(crate::kernel::LoadKind::of_type)
                            .is_some_and(|read| read.reads_word_of(kind))
                    }
                    _ => true,
                })
                .map(|(name, value)| (name.clone(), value.clone()))
                .unzip();
            crate::surface::diagnostics::diagnostic_source_load_cell(
                pointer,
                kind,
                ParameterBinding::new(&names, &values),
            )
            .or_else(|| {
                crate::surface::diagnostics::diagnostic_loaded_field_load_cell(
                    pointer,
                    kind,
                    ParameterBinding::new(&naming.0, &naming.1),
                )
            })
            .map(|cell| (cell, None))
        });
        // The type a typed read's own spelling states, `*(p as (int64 *))`.
        let typed_read =
            (kind == crate::kernel::LoadKind::Bits64).then_some(crate::kernel::ProgramType::Int64);
        let (place, spelled_type) = match cell {
            Some((cell, field_type)) if !(self.source_mode() && cell.contains('+')) => {
                (atom(cell), field_type)
            }
            None if !self.source_mode() => return None,
            _ => {
                let address = self.pointer(pointer, depth)?;
                if let Some(place) = address.text.strip_prefix("the caller's ") {
                    // A by-value aggregate argument's field is a place of
                    // the caller's.
                    (atom(format!("the caller's {place}")), None)
                } else if address.text.starts_with("(char *)") && kind.byte_width() != 1 {
                    // A read at a byte offset reads the load's own type.
                    (
                        atom(format!(
                            "*({} *)({})",
                            load_type_spelling(kind),
                            address.text
                        )),
                        typed_read,
                    )
                } else if self.source_mode()
                    && Self::declared_element_differs(naming, pointer, kind)
                {
                    // A read whose type is not the named pointer's own
                    // element, a `uint8` read through a plain `char *`,
                    // states its type: a bare `*` reads the element type.
                    (
                        atom(format!(
                            "*({} as ({} *))",
                            address.text,
                            load_type_spelling(kind)
                        )),
                        typed_read,
                    )
                } else {
                    (atom(dereference(address)), None)
                }
            }
        };
        self.spelled_load_type = spelled_type;
        Some(place)
    }

    /// Whether a named pointer with this address's base declares an element
    /// that a `kind` read does not read.
    fn declared_element_differs(
        naming: &Option<std::sync::Arc<NamingTables>>,
        pointer: &Address,
        kind: crate::kernel::LoadKind,
    ) -> bool {
        naming.as_deref().is_some_and(|naming| {
            naming.1.iter().any(|value| match value {
                crate::kernel::ProgramExpression::Value(literal_value)
                    if let Some(base) = literal_value.value().pointer()
                        && base.address().base == pointer.base =>
                {
                    base.program_type()
                        .pointee_type()
                        .and_then(crate::kernel::LoadKind::of_type)
                        .is_some_and(|read| !read.reads_word_of(kind))
                }
                _ => false,
            })
        })
    }

    /// `place` read in `memory`.
    /// A fact checked in `memory`, spelled as a proof writes it: when the
    /// report has a current state and `memory` is another recorded point,
    /// `at(point, fact)`; otherwise bare. Unlike a read, a fact at entry is
    /// `at(function.entry, fact)`: `old` takes a value.
    fn qualify_fact(&mut self, memory: &SymbolicMemory, fact: Spelled) -> Option<Spelled> {
        let has_current = self
            .labels
            .source_memories
            .iter()
            .any(|(_, point, _)| point == "current");
        let point = self
            .labels
            .source_memory_context(memory)
            .map(|(point, _)| point.to_owned());
        Some(match point.as_deref() {
            Some(point) if has_current && point != "current" => {
                atom(format!("at({point}, {})", fact.text))
            }
            _ => fact,
        })
    }

    fn qualify(&mut self, memory: &SymbolicMemory, place: Spelled) -> Option<Spelled> {
        let point = self
            .labels
            .source_memory_context(memory)
            .map(|(point, _)| point.to_owned());
        Some(match point.as_deref() {
            Some("current") => place,
            Some(ENTRY_POINT) => atom(format!("old({})", place.text)),
            Some(point) => atom(format!("at({point}, {})", place.text)),
            None if self.source_mode() => {
                let state = self.labels.state_label(memory);
                atom(format!("at({state}, {})", place.text))
            }
            None => return None,
        })
    }

    /// An address in source terms.
    fn pointer(&mut self, pointer: &Address, depth: usize) -> Option<Spelled> {
        if pointer == &Address::null() {
            return Some(atom("0"));
        }
        // A slice binder's data pointer is `s.as_ptr()`, and an address past
        // it that pointer plus an element offset.
        if let crate::kernel::AddressBase::Symbolic(variable) = &pointer.base
            && let Some(element) = self.slice_bound.get(variable).copied()
            && let Some(name) = self.variable_name(*variable)
        {
            let data = atom(slice_component(
                "as_ptr",
                &name,
                element == crate::kernel::SliceElement::Str,
            ));
            let width = element
                .thin_pointer_type()
                .pointee_type()
                .map(|element| i64::from(element.byte_width()))
                .filter(|width| *width != 0)?;
            return Some(match pointer.offset.view() {
                OffsetView::Constant(0) => data,
                OffsetView::Constant(bytes) if bytes % width == 0 => {
                    spelled(format!("{} + {}", operand(data, ADD), bytes / width), ADD)
                }
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                    let index = self.bitvector_operand(
                        index.operand_view_preserving_casts(),
                        None,
                        depth + 1,
                    )?;
                    spelled(
                        format!("{} + {}", operand(data, ADD), operand(index, MULTIPLY)),
                        ADD,
                    )
                }
                _ => {
                    let offset = self.offset(pointer.offset.shared(), depth + 1);
                    atom(format!("byte_offset({}, {offset})", data.text))
                }
            });
        }
        if let Some(name) = self.labels.pointer_sources.get(pointer) {
            // A reference parameter's carrier is spelled `&value`.
            let precedence = if name.starts_with('&') { UNARY } else { ATOM };
            return Some(spelled(name.clone(), precedence));
        }
        if let Some((name, _)) = super::c_library_pointer_name(pointer) {
            return Some(
                if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
                    atom(name)
                } else {
                    let offset = self.offset(pointer.offset.shared(), depth + 1);
                    atom(format!("byte_offset({name}, {offset})"))
                },
            );
        }
        // A pointer read from memory is the place it was read from.
        if let Some(read) = pointer.as_loaded_value() {
            let place = self.pointer_cell(&read.point, &read.defining_address, depth);
            return Some(match read.displacement.view() {
                OffsetView::Constant(0) => place,
                // An element index past the read pointer is that pointer
                // plus the index, `b->content + b->offset`: `byte_offset`
                // takes only a constant byte count.
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                    let index = self.bitvector_operand(
                        index.operand_view_preserving_casts(),
                        None,
                        depth + 1,
                    )?;
                    spelled(
                        format!("{} + {}", operand(place, ADD), operand(index, MULTIPLY)),
                        ADD,
                    )
                }
                _ => {
                    let offset = self.offset(read.displacement.shared(), depth);
                    atom(format!("byte_offset({}, {offset})", place.text))
                }
            });
        }
        // The result of a pointer-valued pure call is that call, and an
        // address past it is that call plus an element offset, or a byte
        // offset from it.
        if let crate::kernel::AddressBase::PureFunctionApplication(application) = &pointer.base {
            let call = self.call(application.name(), application.arguments(), depth + 1)?;
            // A slice-valued call is the slice; its data pointer is
            // `f(x).as_ptr()`.
            let slice_element =
                crate::surface::diagnostics::slice_result_element(application.name());
            let call = match slice_element {
                Some(element) => atom(slice_component(
                    "as_ptr",
                    &call.text,
                    element == crate::kernel::SliceElement::Str,
                )),
                None => call,
            };
            return Some(match pointer.offset.view() {
                OffsetView::Constant(0) => call,
                OffsetView::Int32Scaled { index, .. } | OffsetView::Int64Scaled { index, .. } => {
                    let index = self.bitvector_operand(
                        index.operand_view_preserving_casts(),
                        None,
                        depth + 1,
                    )?;
                    spelled(
                        format!("{} + {}", operand(call, ADD), operand(index, MULTIPLY)),
                        ADD,
                    )
                }
                OffsetView::Constant(bytes)
                    if let Some(width) = slice_element
                        .and_then(|element| element.thin_pointer_type().pointee_type())
                        .map(|element| i64::from(element.byte_width()))
                        .filter(|width| *width != 0)
                        .or_else(|| instance_element_width(application.name()))
                        && bytes % width == 0 =>
                {
                    spelled(format!("{} + {}", operand(call, ADD), bytes / width), ADD)
                }
                _ => {
                    let offset = self.offset(pointer.offset.shared(), depth + 1);
                    atom(format!("byte_offset({}, {offset})", call.text))
                }
            });
        }
        if !self.source_mode() {
            return None;
        }
        if let Some(definition) = crate::surface::proof_trace::pointer_definition(pointer)
            && let Some((point, address, _)) = definition.borrowed_read_descriptor()
        {
            return Some(self.pointer_cell(point, address, depth));
        }
        let tables = self.labels.naming.clone();
        if let Some((parameters, arguments)) = tables.as_deref() {
            let binding = ParameterBinding::new(parameters, arguments);
            if let Some(cell) =
                crate::surface::diagnostics::diagnostic_source_cell(pointer, binding)
                && !cell.contains('+')
            {
                return Some(spelled(format!("&{cell}"), UNARY));
            }
            let address = crate::surface::diagnostics::describe_pointer(pointer, binding);
            // Storage the source never named, such as the object a by-value
            // struct argument is copied into, has no source address: it is
            // raised from where it came from instead.
            let unnamed_storage = matches!(
                &pointer.base,
                crate::kernel::AddressBase::AutomaticLocal { binding, .. }
                    if binding.is_temporary() || binding.is_return_place()
            );
            if !unnamed_storage
                && !address.contains("the pointer value at this program point")
                && !address.contains('…')
            {
                let precedence = if address
                    .chars()
                    .all(|c| c.is_alphanumeric() || "_.[]&".contains(c))
                {
                    if address.starts_with('&') {
                        UNARY
                    } else {
                        ATOM
                    }
                } else {
                    0
                };
                return Some(spelled(address, precedence));
            }
        }
        if self.before_return
            && self
                .labels
                .state_pointer_name(pointer)
                .is_some_and(names_result)
        {
            return Some(atom(self.labels.placeholder_pointer(pointer)));
        }
        // An address past a pointer parameter by a term the structural
        // spellings cannot name, such as a quantifier binder, is an element
        // of that parameter, `&dst[k]`, or a byte offset from it.
        if let Some(tables) = tables.as_deref()
            && let Some(spelled) = self.parameter_relative_pointer(pointer, depth, tables)
        {
            return Some(spelled);
        }
        // An address inside an allocation a local held is spelled from that
        // local: `(char *)at(region(2).exit, p) + k * 4`.
        if self.labels.state_pointer_name(pointer).is_none()
            && !matches!(pointer.offset.view(), OffsetView::Constant(0))
            && let Some(base) = self.labels.block_base_name(pointer).map(str::to_owned)
            && base.len() <= 256
        {
            let offset = self.offset(pointer.offset.shared(), depth);
            return Some(spelled(format!("(char *){base} + {offset}"), 0));
        }
        Some(atom(self.labels.unnamed_pointer(pointer)))
    }

    /// Spell the pointer cell with the declarations at its selected read.
    fn pointer_cell(
        &mut self,
        point: &crate::kernel::ProgramPoint,
        address: &Address,
        depth: usize,
    ) -> Spelled {
        if let Some((selector, naming)) = self.labels.source_read_context(point) {
            let outer_naming = std::mem::replace(&mut self.labels.naming, naming);
            let outer_before_return = self.before_return;
            self.before_return |= selector.is_some();
            let place = self.pointer_cell_place(address, depth);
            self.before_return = outer_before_return;
            self.labels.naming = outer_naming;
            return match selector.as_deref() {
                None | Some("current") => place,
                Some(ENTRY_POINT) => atom(format!("old({})", place.text)),
                Some(selector) => atom(format!("at({selector}, {})", place.text)),
            };
        }
        self.place_read_in(point.seen_memory().memory(), |printer| {
            Some(printer.pointer_cell_place(address, depth))
        })
        .unwrap_or_else(|| atom("…"))
    }

    fn pointer_cell_place(&mut self, address: &Address, depth: usize) -> Spelled {
        let tables = self.labels.naming.clone();
        let cell = tables.as_deref().and_then(|(parameters, arguments)| {
            let binding = ParameterBinding::new(parameters, arguments);
            if let Some(cell) =
                crate::surface::diagnostics::diagnostic_source_pointer_cell(address, binding, None)
            {
                return Some(cell);
            }
            // A pointer read of a field declared with another type is a typed
            // load, `load<Pointer>(p)`, as the raiser spells it: the field's
            // own name, `p->word`, reads the field's type.
            if crate::surface::diagnostics::diagnostic_source_field_is_not_pointer(address, binding)
            {
                return None;
            }
            crate::surface::diagnostics::diagnostic_source_cell(address, binding)
                .or_else(|| {
                    crate::surface::diagnostics::diagnostic_loaded_pointer_field_cell(
                        address, binding,
                    )
                })
                .or_else(|| {
                    address.as_loaded_value()?;
                    crate::surface::diagnostics::diagnostic_load_place(address, binding)
                })
        });
        match cell {
            Some(cell) => atom(cell),
            None => match self.pointer(address, depth) {
                Some(pointer)
                    if tables.as_deref().is_some_and(|(parameters, arguments)| {
                        crate::surface::diagnostics::diagnostic_source_field_is_not_pointer(
                            address,
                            ParameterBinding::new(parameters, arguments),
                        )
                    }) =>
                {
                    atom(format!(
                        "load<{}>({})",
                        crate::surface::diagnostics::typed_load_type_argument(
                            crate::kernel::ProgramType::Pointer,
                            false,
                            false,
                        ),
                        pointer.text
                    ))
                }
                Some(address) => atom(dereference(address)),
                None => atom("…"),
            },
        }
    }

    /// A byte range as Click writes a viewable range: in elements of the
    /// base's declared type when its width divides the byte count, and in
    /// bytes otherwise.
    fn byte_range(
        &mut self,
        base: &Address,
        bytes: MachineOperandView<'_>,
        wide: bool,
        depth: usize,
    ) -> String {
        let referent = self.reference_referent(base);
        let address = self.pointer(base, depth).unwrap_or_else(|| atom("…"));
        let hint = if wide {
            Some(Hint::UInt64)
        } else {
            Some(Hint::Signed32)
        };
        // A range from an element of a named pointer, `&p[i]`, reads as
        // `p[i..i + n]`.
        let element = address
            .text
            .strip_prefix('&')
            .and_then(|place| place.strip_suffix(']'))
            .and_then(|place| place.split_once('['))
            .filter(|(name, _)| name.chars().all(|c| c.is_alphanumeric() || c == '_'))
            .and_then(|(name, index)| {
                Some((
                    name.to_owned(),
                    index.to_owned(),
                    self.named_element_width(name)?,
                ))
            });
        let width = match &element {
            Some((_, _, width)) => Some(*width),
            None => self.element_width(base),
        };
        let count = match width {
            Some(1) => self.bitvector_operand(bytes, hint, depth),
            Some(width) => {
                if let Some(bits) = bytes.written_word32()
                    && i64::from(bits) % width == 0
                {
                    Some(atom((i64::from(bits) / width).to_string()))
                } else if let Some((MachineIntegerType::UInt64, value)) =
                    bytes.written_literal_bits()
                    && (constant_u64(value) as i64) % width == 0
                {
                    Some(atom(format!("{}u64", constant_u64(value) as i64 / width)))
                } else if let Some((
                    MachineIntegerType::Int32 | MachineIntegerType::UInt64,
                    MachineBinaryOp::Multiply,
                    [left, right],
                )) = bytes.binary()
                {
                    if right.word32_constant().map(i64::from) == Some(width) {
                        self.bitvector_operand(left, hint, depth)
                    } else if left.word32_constant().map(i64::from) == Some(width) {
                        self.bitvector_operand(right, hint, depth)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            None => None,
        };
        match (count, element) {
            // The whole referent of a reference parameter is the referent.
            (Some(count), _) if referent.is_some() && count.text == "1" => {
                referent.unwrap_or_default()
            }
            (Some(count), Some((name, index, _))) => {
                let end = match (index.parse::<i64>(), count.text.parse::<i64>()) {
                    (Ok(index), Ok(count)) => (index + count).to_string(),
                    _ => format!("{index} + {}", operand(count, ADD + 1)),
                };
                format!("{name}[{index}..{end}]")
            }
            (Some(count), None) => format!("{}[0..{}]", operand(address, ATOM), count.text),
            (None, _) => {
                let bytes = self
                    .bitvector_operand(bytes, hint, depth)
                    .map_or_else(|| "…".into(), |bytes| bytes.text);
                format!("({} as (uint8 *))[0..{bytes}]", operand(address, CAST))
            }
        }
    }

    /// The referent a C++ reference parameter names when `pointer` is the
    /// address it carries: `value` for `int32& value`, and the field at its
    /// start for a struct referent. The sidecar writes the referent, never
    /// the carrier.
    fn reference_referent(&self, pointer: &Address) -> Option<String> {
        let tables = self.labels.naming.as_deref()?;
        tables
            .0
            .iter()
            .zip(&tables.1)
            .find_map(|(parameter, value)| {
                let base = value.pointer_literal()?;
                if !parameter.is_reference() || base.address() != pointer {
                    return None;
                }
                let referent = parameter.name();
                match parameter
                    .pointee_struct_layout()
                    .or_else(|| parameter.struct_layout())
                {
                    None => Some(referent.to_owned()),
                    Some(layout) => layout
                        .leaf_field_offsets()
                        .find(|(_, offset)| *offset == 0)
                        .map(|(field, _)| format!("{referent}.{field}")),
                }
            })
    }

    /// The element width of the pointer parameter or local called `name`.
    fn named_element_width(&self, name: &str) -> Option<i64> {
        let tables = self.labels.naming.as_deref()?;
        tables
            .0
            .iter()
            .zip(&tables.1)
            .find_map(|(parameter, value)| match value {
                crate::kernel::ProgramExpression::Value(literal_value)
                    if let Some(_) = literal_value.value().pointer()
                        && parameter.name() == name =>
                {
                    Some(crate::surface::diagnostics::diagnostic_parameter_element_width(parameter))
                }
                _ => None,
            })
            .filter(|width| *width > 0)
    }

    /// `pointer` as an element of, or a byte offset from, a pointer
    /// parameter whose value is `pointer` less one added offset term.
    fn parameter_relative_pointer(
        &mut self,
        pointer: &Address,
        depth: usize,
        tables: &NamingTables,
    ) -> Option<Spelled> {
        let OffsetView::Add(base_offset, extra) = pointer.offset.view() else {
            return None;
        };
        let parameter =
            tables
                .0
                .iter()
                .zip(&tables.1)
                .find_map(|(parameter, value)| match value {
                    crate::kernel::ProgramExpression::Value(literal_value)
                        if let Some(base) = literal_value.value().pointer()
                            && base.address().base == pointer.base
                            && base.address().offset == *base_offset
                            && parameter.name().len() <= 256 =>
                    {
                        Some(parameter)
                    }
                    _ => None,
                })?;
        let name = parameter.name();
        let width = crate::surface::diagnostics::diagnostic_parameter_element_width(parameter);
        let index = match extra.view() {
            OffsetView::Int32Scaled { index, byte_width }
            | OffsetView::Int64Scaled {
                index, byte_width, ..
            } if byte_width == width && width > 0 => {
                self.bitvector_operand(index.operand_view_preserving_casts(), None, depth + 1)
            }
            _ => None,
        };
        Some(match index {
            Some(index) => spelled(format!("&{name}[{}]", index.text), UNARY),
            // A slice's byte offsets are from its data pointer.
            None if matches!(
                parameter.interface_type(),
                crate::languages::interface::InterfaceType::Slice(_)
            ) =>
            {
                spelled(
                    format!(
                        "(char *){name}.as_ptr() + {}",
                        self.offset(extra.shared(), depth + 1)
                    ),
                    0,
                )
            }
            None => spelled(
                format!(
                    "(char *){name} + {}",
                    self.offset(extra.shared(), depth + 1)
                ),
                0,
            ),
        })
    }

    /// The element width of the pointer a naming table binds to `base`.
    fn element_width(&self, base: &Address) -> Option<i64> {
        let tables = self.labels.naming.as_deref()?;
        tables
            .0
            .iter()
            .zip(&tables.1)
            .find_map(|(parameter, value)| match value {
                crate::kernel::ProgramExpression::Value(literal_value)
                    if let Some(pointer) = literal_value.value().pointer()
                        && pointer.address() == base =>
                {
                    Some(crate::surface::diagnostics::diagnostic_parameter_element_width(parameter))
                }
                _ => None,
            })
            .filter(|width| *width > 0)
    }

    fn resource_fact(&mut self, fact: &ResourceFact) -> String {
        if !self.source_mode() {
            return super::render_resource_fact_labeled(fact, self.labels);
        }
        if matches!(fact.resource(), Resource::ConditionalMutexGuard(_)) {
            return self.resource(fact.resource());
        }
        let text = self.resource(fact.resource());
        match fact {
            ResourceFact::View(_) => format!("views {text}"),
            ResourceFact::Own(_, quantity) if quantity.as_const() == Some(1) => {
                format!("owns {text}")
            }
            ResourceFact::Own(_, quantity) => {
                let quantity = self
                    .bitvector_operand(quantity.operand_view(), None, 0)
                    .map_or_else(|| "…".into(), |v| v.text);
                format!("owns {text} (quantity {quantity})")
            }
        }
    }

    fn resource_arguments(&mut self, name: &str, arguments: &ResourceFieldValues) -> String {
        let mut spelled = Vec::new();
        for index in 0..arguments.len() {
            if self.remaining == 0 {
                spelled.push(format!(
                    "… {} more arguments omitted",
                    arguments.len() - index
                ));
                break;
            }
            spelled.push(self.resource_field(arguments, index));
        }
        format!("{name}({})", spelled.join(", "))
    }

    fn resource_field(&mut self, fields: &ResourceFieldValues, index: usize) -> String {
        let spelling = if let Some(value) = fields.retained_program_slot(index) {
            self.stored_cvalue(value, 0)
        } else {
            match fields.get(index).expect("displayed resource field") {
                ResourceFieldValue::Program(value) => self.cvalue(value, 0),
                ResourceFieldValue::Integer(value) => self.native_integer(value, 0),
                ResourceFieldValue::Algebraic(value) => self.algebraic(value, 0),
            }
        };
        spelling.map_or_else(|| "…".into(), |v| v.text)
    }

    /// The hidden record of a resource that declares no fields: the fields
    /// it keeps for its named children, `record { first.v: <unnamed A> }`,
    /// spelled as a fold's field map is. `None` for an instance with a
    /// declared field, whose fields the reader names.
    fn hidden_record(
        &mut self,
        schema: &[(String, crate::kernel::ResourceFieldType)],
        fields: &ResourceFieldValues,
    ) -> Option<String> {
        let names = schema
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>();
        hidden_record_fields(&names)?;
        let mut entries = Vec::new();
        for (index, name) in names.iter().take(fields.len()).enumerate() {
            if self.remaining == 0 {
                entries.push(format!("… {} more fields omitted", names.len() - index));
                break;
            }
            let value = self.resource_field(fields, index);
            entries.push(format!("{name}: {value}"));
        }
        Some(format!("record {{ {} }}", entries.join(", ")))
    }

    fn resource_subject(&mut self, resource: &Resource) -> String {
        match resource {
            Resource::Memory(_) => format!("memory({})", self.resource(resource)),
            Resource::Star(pair) => format!(
                "({} * {})",
                self.resource_subject(&pair.0),
                self.resource_subject(&pair.1),
            ),
            _ => self.resource(resource),
        }
    }

    fn resource(&mut self, resource: &Resource) -> String {
        if !self.source_mode() {
            let text = super::render_resource_fact_labeled(
                &ResourceFact::View(resource.clone()),
                self.labels,
            );
            return text.strip_prefix("views ").unwrap_or(&text).to_owned();
        }
        let tables = self.labels.naming.clone();
        let (parameters, arguments) = tables
            .as_deref()
            .map_or((&[][..], &[][..]), |(p, a)| (p.as_slice(), a.as_slice()));
        let binding = ParameterBinding::new(parameters, arguments);
        match resource {
            Resource::Emp => "separation::emp".into(),
            Resource::Star(pair) => {
                format!("({} * {})", self.resource(&pair.0), self.resource(&pair.1))
            }
            Resource::Footprint(fp) => fp.source.clone(),
            Resource::Parameter(v) => self
                .variable_name(*v)
                .unwrap_or_else(|| self.unnamed_variable(*v)),
            Resource::Memory(range) => {
                let text = crate::surface::diagnostics::describe_memory_range(range, binding);
                // The tables name parameters but not proof binders, so an
                // index such as an introduced `k` elides there. One element
                // is the cell at its base, spelled as the printer spells any
                // read of it: `src[k]`.
                if text.contains('…')
                    && range.constant_start() == Some(0)
                    && range.constant_end() == Some(1)
                {
                    // Only where the table chose the same base and element
                    // type: a byte view `((char *)p)[…]` is no `p[k]`.
                    let cell = self.place_at(range.base(), 0);
                    let base_of =
                        |spelling: &str| spelling.split_once('[').map(|(base, _)| base.to_owned());
                    if !cell.contains('…')
                        && base_of(&cell).is_some()
                        && base_of(&cell) == base_of(&text)
                    {
                        return cell;
                    }
                }
                if !text.starts_with('…') {
                    return text;
                }
                // A base only a recorded state names, a call's result.
                let (parameters, arguments) = self.labels.naming_with_state_values();
                let text = crate::surface::diagnostics::describe_memory_range(
                    range,
                    ParameterBinding::new(&parameters, &arguments),
                );
                // A base the tables cannot name, such as a pointer read
                // through a proof binding (`iid->right`), is spelled as the
                // printer spells any address, so the owner is named.
                match text.strip_prefix('…') {
                    Some(elements) => match self.pointer(range.base(), 0) {
                        // `*p` binds looser than indexing, so a
                        // dereferenced base is parenthesized.
                        Some(base) if base.text.starts_with(['*', '&']) => {
                            format!("({}){elements}", base.text)
                        }
                        Some(base) => format!("{}{elements}", operand(base, ATOM)),
                        None => text,
                    },
                    None => text,
                }
            }
            Resource::Instance(instance) => {
                let application = self.resource_arguments(instance.name(), instance.arguments());
                match self.hidden_record(instance.schema().fields(), instance.fields()) {
                    Some(record) => format!("{application} {record}"),
                    None => application,
                }
            }
            Resource::Composite { name, arguments } | Resource::Token { name, arguments } => {
                self.resource_arguments(&crate::languages::display_source_names(name), arguments)
            }
            Resource::ConditionalMutexGuard(carrier) => {
                let condition = self
                    .condition_operand(carrier.condition().operand_view(), true, 0)
                    .expect("scalar loop condition has source syntax")
                    .text;
                let mutex =
                    crate::surface::diagnostics::describe_mutex_pointer(carrier.mutex(), binding);
                format!("if {condition} {{ owns mutex_guard({mutex}); }}")
            }
            Resource::MutexGuard(identity) => format!(
                "mutex_guard({})",
                crate::surface::diagnostics::describe_mutex_pointer(identity.mutex(), binding)
            ),
            Resource::MutexLive(identity) => format!(
                "mutex_live({})",
                crate::surface::diagnostics::describe_mutex_pointer(identity.mutex(), binding)
            ),
            Resource::MutexUse(identity) => {
                let mutex =
                    crate::surface::diagnostics::describe_mutex_pointer(identity.mutex(), binding);
                match identity.protected_type() {
                    Some(ty) => {
                        let protected = self.resource_arguments(ty.family(), ty.arguments());
                        format!("mutex_use({mutex}, {protected})")
                    }
                    None => format!("mutex_use({mutex})"),
                }
            }
            Resource::Publication(right) => {
                let flag =
                    crate::surface::diagnostics::describe_mutex_pointer(right.flag(), binding);
                let payload =
                    self.resource_arguments(right.payload().family(), right.payload().arguments());
                let mut text = format!("{}({flag}, {payload})", right.side().keyword());
                if right.observed().is_some() {
                    text.push_str(
                        ", read by an acquire load whose value no C branch has tested yet",
                    );
                }
                text
            }
            Resource::PopulationAuthority(description) => {
                let mut text =
                    self.resource_arguments(description.family(), description.arguments());
                if let Some(arity) = description.population_arity() {
                    text.pop();
                    for _ in 1..arity {
                        text.push_str(", _");
                    }
                    text.push(')');
                }
                format!("authority({text})")
            }
            Resource::Iterated(iterated) => {
                crate::surface::diagnostics::describe_iterated_memory(iterated, binding)
            }
        }
    }

    fn stored_cvalue(
        &mut self,
        value: &crate::kernel::RetainedProgramValue,
        depth: usize,
    ) -> Option<Spelled> {
        if let Some(root) = value.root()
            && let Some(float) = crate::kernel::FloatOperandView::from_shared(root)
        {
            if let Some(spelling) = crate::surface::diagnostics::exact_float_operand_spelling(float)
            {
                if let Err(elided) = self.enter(depth) {
                    return elided;
                }
                return self.source_mode().then(|| atom(spelling));
            }
            if let crate::kernel::KernelTermNode::FloatRead(read) = root.node() {
                if let Err(elided) = self.enter(depth) {
                    return elided;
                }
                if !self.source_mode() {
                    return None;
                }
                if let Err(elided) = self.enter(depth + 1) {
                    return elided;
                }
                let (point, cell) = read.parts();
                return self.named_load_at(
                    point,
                    cell.written().ok()?,
                    float.format().load_kind(),
                    depth + 2,
                );
            }
        }
        if let Some(spelling) = with_stored_machine_operand(value, |format, word| {
            if let Err(elided) = self.enter(depth) {
                return elided;
            }
            self.machine_cvalue(format, word.written_input_view(), depth + 1)
        }) {
            return spelling;
        }
        if let Some(word) = stored_bool_operand(value) {
            if let Err(elided) = self.enter(depth) {
                return elided;
            }
            return self.bool_cvalue(word, depth + 1);
        }
        self.cvalue(value.old_form(), depth)
    }

    fn bool_cvalue(&mut self, word: MachineOperandView<'_>, depth: usize) -> Option<Spelled> {
        if let Some((MachineIntegerType::UInt8, bits @ 0..=1)) = word.written_literal_bits() {
            return Some(atom(if bits == 0 { "false" } else { "true" }));
        }
        let hint = self.source_mode().then_some(Hint::Narrow { signed: false });
        self.bitvector_operand(word, hint, depth)
    }

    fn machine_cvalue(
        &mut self,
        format: MachineIntegerType,
        word: MachineOperandView<'_>,
        depth: usize,
    ) -> Option<Spelled> {
        use MachineIntegerType as T;
        if !self.source_mode() {
            return match format {
                T::Int64 | T::UInt64 => self.bitvector_operand(word, None, depth),
                T::Int32 | T::UInt32 => self
                    .exact_operand(word, Some(format == T::Int32), depth)
                    .map(|text| spelled(text, SHIFT)),
                _ => None,
            };
        }
        let rendered = self.bitvector_operand(word, Hint::of_machine(format), depth)?;
        let suffix = match format {
            T::Int8 => "i8",
            T::Int16 => "i16",
            T::UInt8 => "u8",
            T::UInt16 => "u16",
            _ => return Some(rendered),
        };
        Some(if word.literal().is_some() {
            atom(typed_literal(rendered.text, suffix))
        } else {
            rendered
        })
    }

    fn cvalue(&mut self, value: &crate::kernel::ProgramValue, depth: usize) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let depth = depth + 1;
        use crate::kernel::ProgramValue;
        if (self.source_mode() || !matches!(value, ProgramValue::PointerInteger(_)))
            && let Some((format, word)) = value.numeric_value().written_integer_operand()
        {
            return self.machine_cvalue(format, word, depth);
        }
        if !self.source_mode() {
            return match value {
                ProgramValue::Bool(value) => self.bool_cvalue(value.operand_view(), depth),
                ProgramValue::Pointer(pointer) => {
                    let naming = self.labels.naming.clone()?;
                    self.exact_pointer_value(pointer, &naming).map(atom)
                }
                _ => None,
            };
        }
        match value.numeric_value() {
            ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
            ProgramValue::Parameter(term) => self.algebraic(term, depth),
            ProgramValue::Void => Some(atom("void")),
            ProgramValue::Bool(value) => self.bool_cvalue(value.operand_view(), depth),
            crate::kernel::integer_c_value!(_) => unreachable!("integer rendered above"),
            value @ (ProgramValue::Float32(_) | ProgramValue::Float64(_))
                if crate::surface::diagnostics::exact_float_literal_spelling(value).is_some() =>
            {
                Some(atom(
                    crate::surface::diagnostics::exact_float_literal_spelling(value).unwrap(),
                ))
            }
            ProgramValue::Float32(value) => self.float_root(value.float_view(), depth),
            ProgramValue::Float64(value) => self.float_root(value.float_view(), depth),
            ProgramValue::Pointer(pointer) if pointer.is_wide() => self.slice(pointer, depth),
            // A pointer converted from an integer word is the written
            // conversion, `(word as (struct node *))`, as the raiser spells it.
            ProgramValue::Pointer(pointer)
                if crate::surface::diagnostics::integer_pointer_cast(pointer).is_some() =>
            {
                self.integer_pointer_cast(pointer, depth)
            }
            ProgramValue::Pointer(pointer) => self.pointer(pointer.address(), depth),
        }
    }

    /// A slice (`design/rust-slice-values.md`): the one value that names
    /// it, where one does (a binder or parameter, a slice-valued pure call,
    /// a slice cell's place), a subslice the kernel recorded where it was
    /// built as written, `bytes[a..b]`, and any other slice as its
    /// construction, `slice::from_raw_parts(p, n)`.
    fn slice(&mut self, slice: &crate::kernel::Pointer, depth: usize) -> Option<Spelled> {
        let string = slice.program_type()
            == crate::kernel::ProgramType::SlicePointer(crate::kernel::SliceElement::Str);
        let spelled = self.slice_at_own_type(slice, depth)?;
        // A slice whose type is not its name's is that name retyped
        // (`design/rust-slice-values.md`, "String slices").
        Some(match (spelled.1, string) {
            (true, false) => atom(str_operation("as_bytes", &spelled.0.text)),
            (false, true) => atom(str_operation("from_utf8_unchecked", &spelled.0.text)),
            _ => spelled.0,
        })
    }

    /// A slice as the value that names it or its construction, with whether
    /// that spelling's own type is the string slice `Str`.
    fn slice_at_own_type(
        &mut self,
        slice: &crate::kernel::Pointer,
        depth: usize,
    ) -> Option<(Spelled, bool)> {
        let string = slice.program_type()
            == crate::kernel::ProgramType::SlicePointer(crate::kernel::SliceElement::Str);
        // A parameter's own slice is its name.
        if let Some(naming) = self.labels.naming.clone()
            && let Some(name) = self.exact_pointer_value(slice, &naming)
        {
            return Some((atom(name), string));
        }
        if let Some(application) = slice.whole_slice_application() {
            let named = crate::surface::diagnostics::slice_result_element(application.name())
                .map_or(string, |element| {
                    element == crate::kernel::SliceElement::Str
                });
            return Some((
                self.call(application.name(), application.arguments(), depth + 1)?,
                named,
            ));
        }
        let count = slice.shared().element_count_operand()?;
        let thin = slice.as_ptr();
        let address = thin.address();
        if matches!(address.offset.view(), OffsetView::Constant(0)) {
            match (&address.base, count.written_input_view().variable()) {
                (crate::kernel::AddressBase::Symbolic(variable), Some(counted))
                    if counted.counted_slice() == Some(*variable) =>
                {
                    let named = self.slice_bound.get(variable).map_or(string, |element| {
                        *element == crate::kernel::SliceElement::Str
                    });
                    // A slice a recorded state held is that local, not its
                    // data pointer's spelling.
                    if let Some((name, _)) = self.labels.recorded_slice_name(counted) {
                        return Some((atom(name), named));
                    }
                    return Some((self.pointer(address, depth)?, named));
                }
                (crate::kernel::AddressBase::SliceData(load), _)
                    if count.names_slice_load(load) =>
                {
                    return Some((atom(self.place_at(load.cell(), depth)), string));
                }
                _ => {}
            }
        }
        let data = self.slice_data(address, depth)?.text;
        let count = self
            .bitvector_operand(count, Some(Hint::UInt64), depth)?
            .text;
        // A subslice the kernel recorded where it was built, whose bounds
        // were owed there, is spelled as written.
        if crate::surface::diagnostics::rust_spelling()
            && crate::kernel::is_required_construction(slice)
            && let Some(subslice) = crate::surface::diagnostics::subslice_spelling(&data, &count)
        {
            return Some((atom(subslice), false));
        }
        let name = if crate::surface::diagnostics::rust_spelling() {
            crate::surface::RUST_SLICE_FROM_RAW_PARTS
        } else {
            "slice::from_raw_parts"
        };
        Some((atom(format!("{name}({data}, {count})")), false))
    }

    /// A slice's data pointer: `s.as_ptr()` of a slice cell's place, else
    /// the thin pointer's own spelling.
    fn slice_data(&mut self, address: &Address, depth: usize) -> Option<Spelled> {
        if let crate::kernel::AddressBase::SliceData(load) = &address.base
            && matches!(address.offset.view(), OffsetView::Constant(0))
        {
            let place = self.place_at(load.cell(), depth);
            return Some(atom(slice_component("as_ptr", &place, false)));
        }
        self.pointer(address, depth)
    }

    fn application_count(
        &mut self,
        application: &crate::kernel::SharedPureApplication,
        depth: usize,
    ) -> Option<Spelled> {
        let slice = self.call(application.name(), application.arguments(), depth + 1)?;
        let string = crate::surface::diagnostics::slice_result_element(application.name())
            == Some(crate::kernel::SliceElement::Str);
        Some(atom(slice_component("len", &slice.text, string)))
    }

    fn slice_count_variable(&mut self, count: Variable, depth: usize) -> Option<Spelled> {
        if let Some(naming) = &self.labels.naming
            && let Some((name, element)) = counted_slice_name(count, naming)
        {
            let length = slice_component("len", &name, element == crate::kernel::SliceElement::Str);
            return Some(atom(self.labels.spelled_in_scope(&name, length)));
        }
        if let Some((point, name, string)) = self.labels.recorded_slice(&count) {
            let value = slice_component("len", name, string);
            return Some(atom(match point {
                Some(point) => format!("at({point}, {value})"),
                None => value,
            }));
        }
        let variable = count.counted_slice()?;
        let slice = self.pointer(&Address::symbolic(variable), depth)?.text;
        let string = self.slice_bound.get(&variable) == Some(&crate::kernel::SliceElement::Str);
        Some(atom(slice_component("len", &slice, string)))
    }

    fn exact_pointer_value(
        &self,
        pointer: &crate::kernel::Pointer,
        naming: &NamingTables,
    ) -> Option<String> {
        if self.mode == Mode::ExactIdentity
            && crate::surface::proof_trace::pointer_definition(pointer.address()).is_some()
        {
            return None;
        }
        naming
            .0
            .iter()
            .zip(&naming.1)
            .find_map(|(name, value)| match value {
                crate::kernel::ProgramExpression::Value(literal_value)
                    if let Some(base) = literal_value.value().pointer()
                        && base == pointer
                        && (!pointer.is_wide() || base.same_written_slice_components(pointer))
                        && base.program_type() == pointer.program_type()
                        && name.name().len() <= 256 =>
                {
                    Some(name.name().to_owned())
                }
                _ => None,
            })
    }

    /// Print the word at its call argument type. A narrow argument may carry
    /// its sign- or zero-extended 32-bit word.
    fn machine_argument_leaf(
        &mut self,
        carrier: MachineIntegerType,
        leaf: WrittenMachineLeaf,
        depth: usize,
    ) -> Option<Spelled> {
        use MachineIntegerType as M;
        if !self.source_mode() && !matches!(carrier, M::Int32 | M::UInt32 | M::Int64 | M::UInt64) {
            return None;
        }
        let WrittenMachineLeaf::Literal(format, bits) = leaf else {
            return self.machine_leaf(leaf, Hint::of_machine(carrier), depth);
        };
        let format = if format.format().bits() == 32 {
            match carrier {
                M::Int64 | M::UInt64 | M::Int128 | M::UInt128 => M::Int32,
                other => other,
            }
        } else {
            format
        };
        if !self.source_mode() && format == M::Int32 && carrier == M::Int32 {
            return Some(atom((bits as u32 as i32).to_string()));
        }
        let literal = WrittenMachineLeaf::Literal(format, bits & format.format().mask());
        let spelling = self.machine_leaf(literal, Hint::of_machine(carrier), depth)?;
        Some(match carrier {
            M::Int8 => atom(typed_literal(spelling.text, "i8")),
            M::UInt8 => atom(typed_literal(spelling.text, "u8")),
            M::Int16 => atom(typed_literal(spelling.text, "i16")),
            M::UInt16 => atom(typed_literal(spelling.text, "u16")),
            _ => spelling,
        })
    }

    /// A pointer converted from an integer word is the written conversion,
    /// `(word as (struct node *))`, spelled from what the raiser spells it
    /// from ([`integer_pointer_cast`](crate::surface::diagnostics::integer_pointer_cast)).
    fn integer_pointer_cast(
        &mut self,
        pointer: &crate::kernel::Pointer,
        depth: usize,
    ) -> Option<Spelled> {
        let (word, target_type, pointee_struct) =
            crate::surface::diagnostics::integer_pointer_cast(pointer)?;
        let word = self.stored_cvalue(word, depth + 1)?;
        let target = crate::surface::diagnostics::cast_target_spelling(
            target_type,
            pointee_struct.as_deref(),
            false,
            false,
        );
        Some(atom(format!(
            "({})",
            crate::surface::diagnostics::click_cast(&word.text, &target)
        )))
    }

    fn pure_argument(&mut self, argument: &PureFunctionArgument, depth: usize) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        match argument {
            PureFunctionArgument::Value(value) => self.cvalue(value, depth + 1),
            PureFunctionArgument::SharedMachine(value)
                if let Some(leaf) = value.operand_view().written_leaf() =>
            {
                self.machine_argument_leaf(value.ty(), leaf, depth + 1)
            }
            PureFunctionArgument::SharedMachine(value) => {
                if let Err(elided) = self.enter(depth + 1) {
                    return elided;
                }
                self.machine_cvalue(value.ty(), value.operand_view(), depth + 2)
            }
            PureFunctionArgument::Integer(value) => self.integer(value, depth + 1),
            PureFunctionArgument::Algebraic(value) => self.algebraic(value, depth + 1),
            PureFunctionArgument::ArrayRef {
                point: memory,
                pointer: crate::kernel::ProgramValue::Pointer(pointer),
                element_type,
            } => {
                if !self.source_mode() {
                    if pointer.program_type().pointee_type() != Some(*element_type)
                        || self.mode == Mode::ExactIdentity
                    {
                        return None;
                    }
                    // An array read at no state is named as at the current one.
                    let Some(memory) = memory else {
                        let naming = self.labels.current_naming()?.clone();
                        return Some(atom(self.exact_pointer_value(pointer, &naming)?));
                    };
                    let (point, naming) = self
                        .labels
                        .source_memory_context(memory.seen_memory().memory())?;
                    let (point, naming) = (point.to_owned(), naming.clone());
                    let name = self.exact_pointer_value(pointer, &naming)?;
                    return Some(atom(if point == "current" {
                        name
                    } else {
                        format!("at({point}, {name})")
                    }));
                }
                if crate::surface::diagnostics::integer_pointer_cast(pointer).is_some() {
                    return self.integer_pointer_cast(pointer, depth + 1);
                }
                match memory {
                    Some(memory) => self.place_read_in(memory.seen_memory().memory(), |printer| {
                        printer.pointer(pointer.address(), depth + 1)
                    }),
                    None => self.pointer(pointer.address(), depth + 1),
                }
            }
            PureFunctionArgument::ArrayRef { .. } => self.placeholder(|_| "<array>".into()),
        }
    }

    fn call(
        &mut self,
        name: &str,
        arguments: &[PureFunctionArgument],
        depth: usize,
    ) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        if name.len() > 256 {
            return None;
        }
        // A verifier-internal function, such as the integer-to-pointer
        // conversion `$integer-address`, has no Click spelling: a report
        // shows the fact's round-tripping Surface form instead.
        if name.starts_with('$') && self.source_mode() {
            self.labels.count_placeholder();
        }
        let mut spelled_arguments = Vec::new();
        for argument in arguments {
            spelled_arguments.push(self.pure_argument(argument, depth + 1)?.text);
        }
        self.spelled_call(name, &spelled_arguments)
    }

    fn spelled_call(&mut self, name: &str, spelled_arguments: &[String]) -> Option<Spelled> {
        if let Some(text) =
            crate::surface::diagnostics::slice_call_spelling(name, spelled_arguments)
        {
            return Some(atom(text));
        }
        let text = format!("{name}({})", spelled_arguments.join(", "));
        (text.len() <= 2048 || self.source_mode()).then(|| atom(text))
    }

    fn algebraic(&mut self, value: &AlgebraicTerm, depth: usize) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        match &value.node {
            AlgebraicTermNode::Variable(variable) => self
                .variable_name(*variable)
                .or_else(|| {
                    // This alias is for reports. Exact modes require their
                    // own checked source spellings.
                    self.source_mode()
                        .then(|| self.labels.current_algebraic_field_name(*variable, value))
                        .flatten()
                })
                .or_else(|| self.labels.model_field_origin(*variable)?.entry_surface())
                .map(atom)
                .or_else(|| self.placeholder(|printer| printer.unnamed_variable(*variable))),
            AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
                self.call(name, arguments, depth + 1)
            }
            AlgebraicTermNode::MemoryLoad {
                point: memory,
                pointer,
            } => self.bitvector(
                &AlgebraicTermNode::memory_load_carrier(memory, pointer, &value.algebraic_type),
                None,
                depth + 1,
            ),
            AlgebraicTermNode::Constructor { variant, fields } => {
                if value.algebraic_type.name.len() + variant.len() > 256 {
                    return None;
                }
                let mut spelled_fields = Vec::new();
                for field in fields {
                    spelled_fields.push(
                        match field {
                            AlgebraicValue::Program(value) => self.cvalue(value, depth + 1),
                            AlgebraicValue::Integer(value) => self.native_integer(value, depth + 1),
                            AlgebraicValue::Algebraic(value) => self.algebraic(value, depth + 1),
                        }?
                        .text,
                    );
                }
                // A struct's value, `*p` or a literal of its fields.
                if value.algebraic_type.name == *variant
                    && value.algebraic_type.arguments.is_empty()
                    && let Some(spelled) = crate::surface::struct_values::spell(
                        &value.algebraic_type.name,
                        &spelled_fields,
                    )
                {
                    return Some(atom(spelled));
                }
                if crate::surface::tuples::arity(variant).is_some() {
                    return Some(atom(crate::surface::tuples::spell(&spelled_fields)));
                }
                let name = format!("{}::{variant}", value.algebraic_type.name);
                Some(atom(if spelled_fields.is_empty() {
                    name
                } else {
                    format!("{name}({})", spelled_fields.join(", "))
                }))
            }
            AlgebraicTermNode::If {
                condition,
                then_term,
                else_term,
            } => {
                let condition =
                    self.condition_operand(condition.producer_view(), true, depth + 1)?;
                let then_term = self.algebraic(then_term, depth + 1)?;
                let else_term = self.algebraic(else_term, depth + 1)?;
                Some(spelled(
                    format!(
                        "if {} {{ {} }} else {{ {} }}",
                        condition.text, then_term.text, else_term.text
                    ),
                    0,
                ))
            }
            AlgebraicTermNode::Match { scrutinee, arms } => {
                if !self.source_mode() {
                    return None;
                }
                let scrutinee = self.algebraic(scrutinee, depth + 1)?;
                if let [arm] = arms.as_slice()
                    && let AlgebraicTermNode::Variable(body) = arm.body.node
                    && let Some(index) = projected_binding(&arm.variant, &arm.bindings, body)
                {
                    return Some(atom(crate::surface::tuples::spell_projection(
                        &scrutinee.text,
                        index,
                    )));
                }
                let mut spelled_arms = Vec::new();
                for arm in arms {
                    let (pattern, bound) =
                        self.arm_pattern(&arm.variant, &arm.bindings, &arm.binding_names);
                    let body = self.algebraic(&arm.body, depth + 1);
                    self.bound.truncate(self.bound.len() - bound);
                    spelled_arms.push(format!("{pattern} => {}", body?.text));
                }
                Some(atom(format!(
                    "match {} {{ {} }}",
                    scrutinee.text,
                    spelled_arms.join(", ")
                )))
            }
        }
    }

    fn integer_observation(
        &mut self,
        value: &crate::kernel::SharedMachineIntegerTerm,
        depth: usize,
    ) -> Option<Spelled> {
        if !self.source_mode() {
            return None;
        }
        let hint = Hint::of_machine(value.ty());
        let value = self.operand_as(value.operand_view(), hint, depth)?;
        Some(atom(format!("to_integer({})", value.text)))
    }

    /// Spell a native Integer value. Its node is interned first, so the
    /// printer walks only shared kernel nodes.
    fn native_integer(&mut self, value: &IntegerTerm, depth: usize) -> Option<Spelled> {
        self.integer(&SharedIntegerTerm::from(value.clone()), depth)
    }

    fn integer(&mut self, value: &SharedIntegerTerm, depth: usize) -> Option<Spelled> {
        if let Err(elided) = self.enter(depth) {
            return elided;
        }
        let depth = depth + 1;
        match value.node() {
            IntegerNode::Constant(value) if value.bits() <= 256 => {
                let text = value.to_string();
                Some(if text.starts_with('-') {
                    spelled(text, UNARY)
                } else {
                    atom(text)
                })
            }
            IntegerNode::Constant(value) => {
                self.placeholder(|_| format!("<{}-bit integer>", value.bits()))
            }
            IntegerNode::Variable(variable)
                if self.variable_name(variable).is_none()
                    && self.labels.model_field_origin(variable).is_some() =>
            {
                match self
                    .labels
                    .model_field_origin(variable)
                    .and_then(crate::kernel::model_fields::ModelFieldOrigin::entry_surface)
                    .or_else(|| self.labels.raised_model_field(variable, true))
                {
                    Some(field) => Some(atom(field)),
                    None => self.placeholder(|printer| printer.unnamed_variable(variable)),
                }
            }
            IntegerNode::Variable(variable) => match self
                .bound
                .iter()
                .rev()
                .find(|(bound, _)| *bound == variable)
                .map(|(_, name)| name.clone())
                .or_else(|| self.labels.integer_name_for(variable).map(str::to_owned))
                .or_else(|| self.variable_name(variable))
                .or_else(|| self.labels.model_field_surface(variable))
                .or_else(|| self.labels.raised_model_field(variable, true))
            {
                Some(name) => Some(atom(name)),
                None => self.placeholder(|printer| printer.unnamed_variable(variable)),
            },
            IntegerNode::Application(application) => {
                self.call(application.name(), application.arguments(), depth)
            }
            IntegerNode::Negate(value) => {
                let value = self.integer(&value, depth)?;
                Some(spelled(format!("-{}", operand(value, UNARY)), UNARY))
            }
            IntegerNode::Binary(
                operator @ (KernelIntegerOperator::Add
                | KernelIntegerOperator::Subtract
                | KernelIntegerOperator::Multiply),
                a,
                b,
            ) => {
                let (op, precedence) = match operator {
                    KernelIntegerOperator::Add => ("+", ADD),
                    KernelIntegerOperator::Subtract => ("-", ADD),
                    _ => ("*", MULTIPLY),
                };
                let left = self.integer(&a, depth)?;
                let right = self.integer(&b, depth)?;
                Some(spelled(
                    format!(
                        "{} {op} {}",
                        operand(left, precedence),
                        operand(right, precedence + 1)
                    ),
                    precedence,
                ))
            }
            IntegerNode::Machine(value) => self.integer_observation(&value, depth),
            _ if !self.source_mode() => None,
            IntegerNode::Binary(operator, a, b) => {
                let op = if operator == KernelIntegerOperator::TruncatingQuotient {
                    "/"
                } else {
                    "%"
                };
                let left = self.integer(&a, depth)?;
                let right = self.integer(&b, depth)?;
                Some(spelled(
                    format!(
                        "{} {op} {}",
                        operand(left, MULTIPLY),
                        operand(right, MULTIPLY + 1)
                    ),
                    MULTIPLY,
                ))
            }
            IntegerNode::If {
                guard,
                then_term,
                else_term,
            } => {
                let condition = crate::kernel::StoredConditionTerm::from_root(guard.clone())
                    .expect("Integer conditional guard");
                let condition = self.condition_operand(condition.producer_view(), true, depth)?;
                let then_term = self.integer(&then_term, depth)?;
                let else_term = self.integer(&else_term, depth)?;
                // Parenthesized wherever it is an operand, as a machine
                // conditional is.
                Some(spelled(
                    format!(
                        "if {} {{ {} }} else {{ {} }}",
                        condition.text, then_term.text, else_term.text
                    ),
                    0,
                ))
            }
            IntegerNode::Match(matched) => self.integer_match(matched, depth),
            IntegerNode::Fold(fold) => self.integer_fold(fold, depth),
        }
    }

    // Kept out of `integer`, which recurses: these build parts whose
    // frames would otherwise sit on every level of the walk.
    #[inline(never)]
    fn integer_match(
        &mut self,
        matched: &crate::kernel::KernelMatch,
        depth: usize,
    ) -> Option<Spelled> {
        let (scrutinee, arms) = matched.integer_parts().expect("Integer match parts");
        let scrutinee = self.algebraic(&scrutinee, depth)?;
        if let [arm] = arms.as_slice()
            && let Some(body) = arm.body.as_variable()
            && let Some(index) = projected_binding(&arm.variant, &arm.bindings, body)
        {
            return Some(atom(crate::surface::tuples::spell_projection(
                &scrutinee.text,
                index,
            )));
        }
        let mut spelled_arms = Vec::new();
        for arm in arms {
            let (pattern, bound) =
                self.arm_pattern(&arm.variant, &arm.bindings, &arm.binding_names);
            let body = self.integer(&arm.body, depth);
            self.bound.truncate(self.bound.len() - bound);
            spelled_arms.push(format!("{pattern} => {}", body?.text));
        }
        Some(atom(format!(
            "match {} {{ {} }}",
            scrutinee.text,
            spelled_arms.join(", ")
        )))
    }

    #[inline(never)]
    fn integer_fold(&mut self, fold: &crate::kernel::KernelFold, depth: usize) -> Option<Spelled> {
        let IntegerFoldNode {
            index,
            initial,
            accumulator,
            item,
            body,
        } = fold.integer_parts().expect("Integer fold parts");
        let (start, end) = match &index {
            IntegerRangeFoldIndex::Int32 { start, end }
            | IntegerRangeFoldIndex::UInt64 { start, end } => (
                self.bitvector(start.value(), None, depth)?,
                self.bitvector(end.value(), None, depth)?,
            ),
            IntegerRangeFoldIndex::Integer { start, end } => {
                (self.integer(start, depth)?, self.integer(end, depth)?)
            }
        };
        let initial = self.integer(&initial, depth)?;
        self.bound.push((accumulator, "acc".into()));
        self.bound.push((item, "k".into()));
        let body = self.integer(&body, depth);
        self.bound.pop();
        self.bound.pop();
        Some(atom(format!(
            "({}..{}).fold({}, |acc, k| {{ {} }})",
            operand(start, ADD),
            operand(end, ADD),
            initial.text,
            body?.text
        )))
    }
}

fn load_type_spelling(kind: crate::kernel::LoadKind) -> &'static str {
    use crate::kernel::LoadKind as K;
    match kind {
        K::Int8 => "int8",
        K::UInt8 => "uint8",
        K::Int16 => "int16",
        K::UInt16 => "uint16",
        K::Int32 => "int32",
        K::UInt32 => "uint32",
        // An algebraic read keeps the spelling of the eight-byte stand-in it
        // had before it was decoded at its own type (`design/loads.md`, step
        // 3b PR 2); a `load<T>` spelling is open question 1's to settle.
        K::Bits64 | K::Algebraic(_) => "int64",
        K::Int128 => "int128",
        K::UInt128 => "uint128",
        K::Float32 => "float",
        K::Float64 => "double",
        // A slice's count is `s.len()` of the slice read
        // (`Printer::slice_count`); it is never a typed read of a word of the
        // cell, so no read spells this type.
        K::SliceCount => "usize",
    }
}

/// `s.len()` or `s.as_ptr()` of the slice spelled `slice`, in the Rust
/// spelling where the function is written in Rust syntax and as the
/// library call elsewhere.
/// A slice's component, `len` or `as_ptr`, as Rust's method or the
/// library function of its type: `str::len(s)` for a string slice.
fn slice_component(component: &str, slice: &str, string: bool) -> String {
    if string {
        str_operation(component, slice)
    } else if crate::surface::diagnostics::rust_spelling() {
        format!("{slice}.{component}()")
    } else {
        format!("slice::{component}({slice})")
    }
}

/// A string slice operation of `click::rust::str` applied to `operand`, as
/// Rust's method, `s.as_bytes()`, or the library call.
fn str_operation(operation: &str, operand: &str) -> String {
    match (crate::surface::diagnostics::rust_spelling(), operation) {
        (true, "from_utf8_unchecked") => {
            format!("click::rust::str::from_utf8_unchecked({operand})")
        }
        (true, _) => format!("{operand}.{operation}()"),
        (false, _) => format!("str::{operation}({operand})"),
    }
}

fn algebraic_type_spelling(name: &str, arguments: &[AlgebraicValueType]) -> String {
    if arguments.is_empty() {
        return name.to_owned();
    }
    let arguments = arguments
        .iter()
        .map(|argument| match argument {
            AlgebraicValueType::Parameter(name) => name.clone(),
            AlgebraicValueType::ObjectPointer(_, class) => format!("{}*", class.spelling()),
            AlgebraicValueType::Program(ty) => crate::kernel::program_type_spelling(*ty).to_owned(),
            AlgebraicValueType::Integer => "Integer".to_owned(),
            AlgebraicValueType::Algebraic { name, arguments } => {
                algebraic_type_spelling(name, arguments)
            }
        })
        .collect::<Vec<_>>();
    format!("{name}<{}>", arguments.join(", "))
}

/// `not P`, with a compound `P` parenthesized for the reader even where
/// precedence would not require it: `not (xs == ys)`.
fn negation(body: Spelled) -> Spelled {
    let text = if body.precedence == ATOM && !body.text.contains(' ') {
        body.text
    } else {
        format!("({})", body.text)
    };
    spelled(format!("not {text}"), NOT)
}

/// The place at `address`: `*p` for a plain pointer, `x` for `&x`.
/// Whether a registered source name is the function outcome's `result`.
fn names_result(name: &str) -> bool {
    matches!(name, "result" | "&result")
}

/// The element width of the pointer a generic pure function's instance
/// returns, read from its instance name: one byte for
/// `click::rust::slice::as_ptr::<uint8>`.
fn instance_element_width(name: &str) -> Option<i64> {
    let (_, instance) = name.split_once("::<")?;
    Some(match instance.strip_suffix('>')? {
        "int8" | "uint8" => 1,
        "int16" | "uint16" => 2,
        "int32" | "uint32" => 4,
        "int64" | "uint64" => 8,
        _ => return None,
    })
}

fn dereference(address: Spelled) -> String {
    // `&` applies to one place: a space may only separate the arguments of
    // an index or call inside it, as in `&input[at(loop(0).head, i)]`.
    if address.precedence == UNARY
        && let Some(place) = address.text.strip_prefix('&')
        && !has_top_level_space(place)
    {
        return place.to_owned();
    }
    // An element of a slice value, read through its data pointer, is
    // written as Rust writes it: `x[i]`.
    if let Some(slice) = address.text.strip_suffix(".as_ptr()")
        && address.precedence == ATOM
    {
        return format!("{slice}[0]");
    }
    if address.precedence == ADD
        && let Some((slice, index)) = address.text.split_once(".as_ptr() + ")
        && !index.contains(' ')
    {
        return format!("{slice}[{index}]");
    }
    format!("*{}", operand(address, UNARY))
}

/// Whether `text` has a space outside every bracket and parenthesis.
fn has_top_level_space(text: &str) -> bool {
    let mut depth = 0usize;
    for c in text.chars() {
        match c {
            '(' | '[' => depth += 1,
            ')' | ']' => depth = depth.saturating_sub(1),
            ' ' if depth == 0 => return true,
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod dereference_tests {
    use super::*;

    /// A read through the address of a place prints as the place, also when
    /// the place's index is a point-selected value whose arguments are
    /// separated by a space; an address of several words keeps its `*`.
    #[test]
    fn a_read_through_a_place_address_prints_as_the_place() {
        let read = |text: &str| dereference(spelled(text.to_owned(), UNARY));
        assert_eq!(read("&input[i]"), "input[i]");
        assert_eq!(
            read("&input[at(loop(0).head, i)]"),
            "input[at(loop(0).head, i)]"
        );
        assert_eq!(read("&p->items[f(a, b)]"), "p->items[f(a, b)]");
        assert_eq!(read("&a b"), "*&a b");
    }
}

/// A numeric literal written in its type; a name or a compound expression
/// keeps its spelling.
fn typed_literal(text: String, suffix: &str) -> String {
    let magnitude = text.strip_prefix('-').unwrap_or(&text);
    if !magnitude.is_empty() && magnitude.chars().all(|c| c.is_ascii_digit()) {
        format!("{text}{suffix}")
    } else {
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{AddressBase, LoadKind, Pointer, ProgramType, ProgramValue};

    #[test]
    fn shared_argument_leaves_keep_source_and_exact_spellings_without_export() {
        use crate::kernel::{KernelTermExport, KernelTermImport, SharedMachineIntegerTerm};
        use MachineIntegerType as M;

        let _session = crate::kernel::VerificationSession::enter();
        for (carrier, written, bits) in [
            (M::Int8, M::Int32, u128::from(u32::MAX)),
            (M::UInt16, M::UInt16, u128::from(u16::MAX)),
            (M::Int32, M::UInt32, u128::from(u32::MAX)),
            (M::UInt32, M::Int32, u128::from(u32::MAX)),
            (M::Int64, M::Int64, u128::from(u64::MAX)),
            (M::UInt128, M::UInt128, u128::MAX),
        ] {
            let literal = OldMachineTerm::literal_word(written, bits);
            let root = KernelTermImport::default().machine(carrier, &literal);
            let word = SharedMachineIntegerTerm::from_shared(carrier, root).unwrap();
            let shared = PureFunctionArgument::SharedMachine(word.clone());
            let native = PureFunctionArgument::Value(
                carrier
                    .value_from_term(literal)
                    .expect("test value admits its written operand"),
            );
            for mode in [Mode::Source, Mode::Exact, Mode::ExactIdentity] {
                let mut labels = MemoryStateLabels::default();
                let mut printer = printer(&mut labels, mode);
                let expected = printer.pure_argument(&native, 0).map(|v| v.text);
                let before = KernelTermExport::machine_export_count();
                let boxed_before = word.has_boxed_operand();
                assert_eq!(printer.pure_argument(&shared, 0).map(|v| v.text), expected);
                assert_eq!(KernelTermExport::machine_export_count(), before);
                assert_eq!(word.has_boxed_operand(), boxed_before);
            }
        }
    }

    #[test]
    fn stored_conditionals_print_both_narrow_literal_arms_in_their_written_format() {
        use crate::kernel::{KernelTerm, KernelTermImport, MachineIntegerType as M};
        let _session = crate::kernel::VerificationSession::enter();
        for (format, yes, no, expected) in [
            (M::Int8, 0x80, 0x81, "if true { -128 } else { -127 }"),
            (M::UInt8, 0x80, 0x81, "if true { 128 } else { 129 }"),
            (M::Int16, 0xffff, 0x8000, "if true { -1 } else { -32768 }"),
            (
                M::UInt16,
                0xffff,
                0x8000,
                "if true { 65535 } else { 32768 }",
            ),
        ] {
            let literal = |bits| {
                KernelTermImport::for_exact_field_inputs()
                    .machine(format, &OldMachineTerm::literal_word(format, bits))
            };
            let root = KernelTerm::machine_if_shared(
                format,
                [KernelTerm::boolean_literal(true), literal(yes), literal(no)],
            );
            let mut labels = MemoryStateLabels::default();
            let text = printer(&mut labels, Mode::Source)
                .bitvector_operand(MachineOperandView::Shared(&root), None, 0)
                .expect("source conditional")
                .text;
            assert_eq!(text, expected);
            let observed = crate::kernel::SharedMachineIntegerTerm::from_shared(
                M::Int32,
                root.with_machine_observation_type(M::Int32),
            )
            .unwrap();
            let offset = AddressOffset::int32_scaled(observed.clone(), 4);
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let rendered = printer(&mut labels, Mode::Source).offset(offset.shared(), 0);
            assert!(rendered.contains(expected), "{rendered}");
            assert!(rendered.ends_with(" * 4"), "{rendered}");
            let pointer = Address::new(crate::kernel::AddressBase::ExternalArgument, offset);
            let legend = labels.legend_pointer(&pointer);
            assert!(
                legend.contains("int32(") && legend.contains(" * 4 bytes"),
                "{legend}"
            );
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
            assert!(!observed.has_boxed_operand());
        }
    }

    fn equality(value: OldMachineTerm) -> Proposition {
        Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&value, &OldMachineTerm::constant(0)].map(MachineOperandView::Old),
            ),
            true,
        )
    }

    #[test]
    fn float_diagnostics_keep_names_widths_and_exact_bits() {
        let parameters = [
            crate::languages::interface::ImportedParameter::new(
                crate::languages::interface::InterfaceType::Float64,
                "d".into(),
                None,
            ),
            crate::languages::interface::ImportedParameter::new(
                crate::languages::interface::InterfaceType::Float32,
                "f".into(),
                None,
            ),
        ];
        let arguments = [
            crate::kernel::ProgramExpression::value(crate::kernel::float64(OldMachineTerm::var(
                Variable(7),
            ))),
            crate::kernel::ProgramExpression::value(crate::kernel::float32(OldMachineTerm::var(
                Variable(8),
            ))),
        ];
        let mut labels = MemoryStateLabels::naming(ParameterBinding::new(&parameters, &arguments));
        for (value, expected) in [
            (
                -2147483648.0_f64,
                "d >= float64_from_bits(0xc1e0000000000000u64)",
            ),
            (
                2147483648.0,
                "d >= float64_from_bits(0x41e0000000000000u64)",
            ),
            (-0.0, "d >= float64_from_bits(0x8000000000000000u64)"),
            (0.0, "d >= float64_from_bits(0x0000000000000000u64)"),
            (1.5, "d >= float64_from_bits(0x3ff8000000000000u64)"),
        ] {
            let fact = Proposition::condition_is(
                crate::kernel::KernelFloatType::Float64.written_predicate(
                    &crate::kernel::FloatCondition::Comparison {
                        operator: crate::kernel::ComparisonOperator::GreaterEqual,
                        left: Box::new(OldMachineTerm::var(Variable(7))),
                        right: Box::new(OldMachineTerm::uint64_constant(value.to_bits())),
                    },
                ),
                true,
            );
            assert_eq!(source(&fact, &mut labels), expected);
        }
        let fact = Proposition::condition_is(
            crate::kernel::KernelFloatType::Float32.written_predicate(
                &crate::kernel::FloatCondition::Comparison {
                    operator: crate::kernel::ComparisonOperator::LessThan,
                    left: Box::new(crate::kernel::KernelFloatType::Float32.written_binary(
                        crate::kernel::FloatBinaryOperator::Add,
                        [
                            &OldMachineTerm::var(Variable(8)),
                            &OldMachineTerm::constant(1.5_f32.to_bits()),
                        ],
                    )),
                    right: Box::new(OldMachineTerm::constant(2.0_f32.to_bits())),
                },
            ),
            true,
        );
        assert_eq!(
            source(&fact, &mut labels),
            "f + float32_from_bits(0x3fc00000) < float32_from_bits(0x40000000)"
        );
        let widened = Proposition::condition_is(
            crate::kernel::KernelFloatType::Float64.comparison(
                OldMachineTerm::PureFunctionApplication {
                    name: "c_float32_to_float64".into(),
                    arguments: vec![crate::kernel::KernelFloatType::Float32.written_binary(
                        crate::kernel::FloatBinaryOperator::Multiply,
                        [
                            &OldMachineTerm::var(Variable(8)),
                            &OldMachineTerm::constant(2.0_f32.to_bits()),
                        ],
                    )],
                },
                OldMachineTerm::uint64_constant(16.0_f64.to_bits()),
                crate::kernel::ComparisonOperator::LessThan,
            ),
            true,
        );
        assert_eq!(
            source(&widened, &mut labels),
            "(f * float32_from_bits(0x40000000)) as double < float64_from_bits(0x4030000000000000u64)"
        );
        let integer = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::uint64_constant(1.5_f64.to_bits()),
                    &OldMachineTerm::var(Variable(9)),
                ]
                .map(MachineOperandView::Old),
            ),
            true,
        );
        assert!(source(&integer, &mut labels).contains("4609434218613702656u64"));
    }

    /// A single tuple arm whose body is its second binding's variable is
    /// the projection `t.1` in a diagnostic, read from the arm's structure;
    /// a body that is no binding stays a match (`design/tuples.md`).
    #[test]
    fn a_tuple_arm_that_yields_a_binding_prints_as_its_projection() {
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, AlgebraicSchemas, AlgebraicType, AlgebraicValue,
            AlgebraicValueType, AlgebraicVariantType, BindingNames,
        };
        let name = crate::surface::tuples::type_name(2);
        let arguments = vec![AlgebraicValueType::Program(ProgramType::Int32); 2];
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
            name: name.clone(),
            fields: arguments.clone(),
        }]
        .into();
        let tuple_type = AlgebraicType {
            rigid: false,
            name: name.clone(),
            arguments: arguments.clone(),
            variants: variants.clone(),
            schemas: std::sync::Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from(
                [(
                    AlgebraicValueType::Algebraic {
                        name: name.clone(),
                        arguments,
                    },
                    variants,
                )],
            ))),
        };
        let tuple = AlgebraicTerm {
            algebraic_type: tuple_type,
            node: AlgebraicTermNode::Variable(Variable(1)),
        };
        let matched = |body: OldMachineTerm| OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(tuple.clone()),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: name.clone(),
                bindings: vec![
                    AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(2)),
                    AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(3)),
                ],
                body,
                binding_names: BindingNames::written(&["_0".into(), "_1".into()]),
            }],
        };
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(1), "t".into());
        // Diagnostics spell a match in source mode; the exact modes refuse
        // every match, a projection included.
        assert_eq!(
            source(
                &equality(matched(OldMachineTerm::var(Variable(3)))),
                &mut labels
            ),
            "t.1 == 0"
        );
        let rendered = source(&equality(matched(OldMachineTerm::constant(7))), &mut labels);
        assert!(
            rendered.starts_with("match t {") && !rendered.contains("t.1"),
            "{rendered}"
        );
    }

    #[test]
    fn named_pure_function_facts_keep_their_surface_arguments() {
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(7), "r".into());
        let application = crate::kernel::SharedPureApplication::intern(
            "size".into(),
            vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_variable_value(7),
            )],
        );
        let fact = Proposition::Equal(
            Term::Integer(IntegerTerm::PureFunctionApplication(application).into()),
            Term::Integer(IntegerTerm::from(3).into()),
        );
        assert_eq!(render(&fact, &mut labels), Some("size(r) == 3".into()));
    }

    #[test]
    fn unnamed_operands_keep_their_context_without_becoming_exact_citations() {
        let mut labels = MemoryStateLabels::default();
        for depth in [0, 16, 64, 256] {
            let mut term = OldMachineTerm::var(Variable(999));
            for _ in 0..depth {
                term = binary_node!(Int32, Add, term, OldMachineTerm::constant(1));
            }
            let fact = equality(term);
            assert!(render(&fact, &mut labels).is_none());
            let text = super::super::render_proposition_labeled(&fact, &mut labels);
            if depth <= 16 {
                assert!(text.contains("<unnamed A>"), "{text}");
            } else {
                assert!(text.contains('…'), "{text}");
            }
            assert!(!text.contains("no exact Click spelling"), "{text}");
            assert!(text.len() < 32 * 1024);
        }
    }

    #[test]
    fn source_facts_share_placeholder_identities_within_one_report() {
        let mut labels = MemoryStateLabels::default();
        let first = equality(OldMachineTerm::var(Variable(998)));
        let second = equality(OldMachineTerm::var(Variable(999)));
        assert_eq!(source(&first, &mut labels), "<unnamed A> == 0");
        assert_eq!(source(&second, &mut labels), "<unnamed B> == 0");
        assert_eq!(source(&first, &mut labels), "<unnamed A> == 0");
        assert!(render(&first, &mut labels).is_none());
    }

    /// A contract's entry model is spelled `old(owner.field)`, which always
    /// denotes it. A model a call replaced has no point-free spelling and keeps
    /// its placeholder.
    #[test]
    fn a_contract_entry_model_field_is_spelled_with_old() {
        use crate::kernel::model_fields::{ModelFieldOrigin, ModelMint};
        let _session = crate::kernel::VerificationSession::enter();
        let instance = crate::kernel::InstanceId::from_variable(Variable(901_000));
        let origin = |variable, minted_by| {
            (
                Variable(variable),
                ModelFieldOrigin {
                    identity: instance,
                    field: "count".into(),
                    field_index: 0,
                    minted_by,
                    minted_at: None,
                    mint_id: None,
                    holder: None,
                },
            )
        };
        // The rendered state's path minted both.
        let mut state = ExecutionState::new();
        state.record_model_field_origins([
            origin(901_001, ModelMint::ContractEntry { owner: "up".into() }),
            origin(
                901_002,
                ModelMint::CallReturn {
                    callee: "refill".into(),
                    by_proof_step: false,
                },
            ),
        ]);
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &state);
        let entry = equality(OldMachineTerm::var(Variable(901_001)));
        let replaced = equality(OldMachineTerm::var(Variable(901_002)));
        assert_eq!(source(&entry, &mut labels), "old(up.count) == 0");
        assert_eq!(source(&replaced, &mut labels), "<unnamed A> == 0");
    }

    #[test]
    fn narrowed_wide_values_keep_the_signed_comparison_view() {
        let state = ExecutionState::new().with_local(
            "size",
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                OldMachineTerm::var(Variable(94)),
            )),
        );
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &state);
        let value = OldMachineTerm::legacy_cast(
            MachineCastSpelling::UInt32From64,
            Box::new(OldMachineTerm::var(Variable(94))),
        );
        let fact = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&value, &OldMachineTerm::constant(0)].map(MachineOperandView::Old),
            ),
            true,
        );
        assert_eq!(
            render(&fact, &mut labels).unwrap(),
            "size as uint32 as int32 < 0"
        );
        assert_eq!(source(&fact, &mut labels), "size as uint32 as int32 < 0");
    }

    #[test]
    fn source_constants_print_in_the_type_of_their_comparison() {
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(7), "a".into());
        labels.source_name(Variable(8), "u".into());
        labels.source_types.insert(Variable(8), ProgramType::UInt32);
        let signed = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::var(Variable(7)),
                    &OldMachineTerm::constant((-56i32) as u32),
                ]
                .map(MachineOperandView::Old),
            ),
            true,
        );
        assert_eq!(source(&signed, &mut labels), "a == -56");
        let unsigned = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &OldMachineTerm::var(Variable(8)),
                    &OldMachineTerm::constant((-56i32) as u32),
                ]
                .map(MachineOperandView::Old),
            ),
            false,
        );
        assert_eq!(source(&unsigned, &mut labels), "u != 4294967240u32");
        // An unsigned order over an `int32` value converts it.
        let order = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::UInt32,
                CompareRelation::LessEqual,
                [
                    &OldMachineTerm::var(Variable(7)),
                    &OldMachineTerm::constant(1073741823),
                ]
                .map(MachineOperandView::Old),
            ),
            true,
        );
        assert_eq!(source(&order, &mut labels), "a as uint32 <= 1073741823u32");
    }

    #[test]
    fn stored_overflow_bounds_print_the_written_operation_and_polarity() {
        use crate::kernel::{KernelTerm, KernelTermImport, KernelType, StoredConditionTerm};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut labels = MemoryStateLabels::default();
        let a = Variable(994745);
        labels.source_name(a, "a".into());
        labels.source_types.insert(a, ProgramType::Int32);
        let variable = KernelTerm::variable(KernelType::Program(ProgramType::Int32), a);
        let minus_one =
            KernelTermImport::default().machine(ty, &OldMachineTerm::constant(u32::MAX));
        for (op, truth, expected) in [
            (OverflowOperation::Add, false, "a >= -2147483647"),
            (OverflowOperation::Subtract, true, "a > 2147483646"),
        ] {
            let root =
                KernelTerm::boolean_overflow_raw(ty, op, [variable.clone(), minus_one.clone()]);
            let field = StoredConditionTerm::from_root(root.clone()).unwrap();
            let fact = Proposition::condition_is(field, truth);
            assert_eq!(source(&fact, &mut labels), expected);
            assert_eq!(render(&fact, &mut labels).as_deref(), Some(expected));
        }
    }

    #[test]
    fn machine_arithmetic_comparisons_preserve_their_observations() {
        for (format, source_type) in [
            (MachineIntegerType::Int32, ProgramType::Int32),
            (MachineIntegerType::UInt32, ProgramType::UInt32),
            (MachineIntegerType::Int64, ProgramType::Int64),
            (MachineIntegerType::UInt64, ProgramType::UInt64),
        ] {
            let mut labels = MemoryStateLabels::default();
            labels.source_name(Variable(7), "a".into());
            labels.source_name(Variable(8), "b".into());
            labels.source_types.insert(Variable(7), source_type);
            labels.source_types.insert(Variable(8), source_type);
            for (op, symbol) in [
                (MachineBinaryOp::Add, "+"),
                (MachineBinaryOp::Subtract, "-"),
                (MachineBinaryOp::Multiply, "*"),
            ] {
                let arithmetic = OldMachineTerm::written_binary(
                    if format == MachineIntegerType::UInt32 {
                        MachineIntegerType::Int32
                    } else {
                        format
                    },
                    op,
                    OldMachineTerm::var(Variable(7)),
                    OldMachineTerm::var(Variable(8)),
                );
                let fact = Proposition::condition_is(
                    StoredConditionTerm::written_machine_comparison(
                        format,
                        CompareRelation::LessThan,
                        [&arithmetic, &arithmetic].map(MachineOperandView::Old),
                    ),
                    false,
                );
                let expected = format!("to_integer(a {symbol} b) >= to_integer(a {symbol} b)");
                assert_eq!(source(&fact, &mut labels), expected);
                if format == MachineIntegerType::Int32 {
                    assert_eq!(render(&fact, &mut labels).unwrap(), expected);
                }
            }
        }
    }

    #[test]
    fn source_spelling_uses_minimal_parentheses_and_click_connectives() {
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(7), "a".into());
        labels.source_name(Variable(8), "b".into());
        let a = || OldMachineTerm::var(Variable(7));
        let b = || OldMachineTerm::var(Variable(8));
        let product = binary_node!(
            Int32,
            Multiply,
            binary_node!(Int32, Add, a(), b()),
            binary_node!(Int32, Subtract, a(), b()),
        );
        let less = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&product, &a()].map(MachineOperandView::Old),
            ),
            false,
        );
        let masked = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &binary_node!(Int32, BitwiseAnd, a(), b()),
                    &OldMachineTerm::constant(0),
                ]
                .map(MachineOperandView::Old),
            ),
            true,
        );
        let fact = Proposition::Implies(
            Box::new(Proposition::And(Box::new(less), Box::new(masked.clone()))),
            Box::new(Proposition::Not(Box::new(masked))),
        );
        assert_eq!(
            source(&fact, &mut labels),
            "to_integer((a + b) * (a - b)) >= a and (a & b) == 0 implies not ((a & b) == 0)"
        );
    }

    #[test]
    fn definedness_distinguishes_points_with_identical_memory() {
        use crate::surface::{ProgramPointSelector, RecordedStates};

        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Address::symbolic(Variable(7));
        let pointer_value =
            ProgramValue::Pointer(Pointer::new(pointer.clone(), ProgramType::Int32Pointer));
        let before = ExecutionState::new()
            .with_local("before_ptr", pointer_value.clone())
            .with_memory(SymbolicMemory::new());
        let current = ExecutionState::new()
            .with_local("current_ptr", pointer_value)
            .with_memory(before.memory().clone());
        assert!(before.memory().same_storage_roots(current.memory()));
        assert!(before.observation_point_id().is_some());
        assert!(current.observation_point_id().is_some());
        assert_ne!(
            before.observation_point_id(),
            current.observation_point_id()
        );

        let mut recorded = RecordedStates::new();
        recorded.insert(
            ProgramPointSelector::test_entry("before".into()),
            before.clone(),
        );
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &current);
        labels.recorded_states(&recorded);
        let defined_at = |state: &ExecutionState| Proposition::MemoryReadDefined {
            point: Default::default(),
            at: state.observation_point_id(),
            memory: before.memory().clone(),
            pointer: pointer.clone(),
            value_type: ProgramType::Int32,
        };
        let historical = source(&defined_at(&before), &mut labels);
        assert!(
            historical.starts_with("at(before.entry, defined("),
            "{historical}"
        );
        assert!(historical.contains("before_ptr"), "{historical}");
        let now = source(&defined_at(&current), &mut labels);
        assert!(now.starts_with("defined("), "{now}");
        assert!(now.contains("current_ptr"), "{now}");
    }

    #[test]
    fn pointer_cell_spelling_uses_the_declaration_at_its_selected_point() {
        use crate::surface::{ProgramPointSelector, RecordedStates};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(986_518));
        let pointer =
            ProgramValue::Pointer(Pointer::new(cell.clone(), ProgramType::Int32PointerPointer));
        let entry = ExecutionState::new().begin_function_entry_memory();
        let before = entry.clone().with_local("before_slot", pointer.clone());
        let current = entry
            .begin_function_entry_memory()
            .with_local("current_slot", pointer);
        assert!(before.memory().same_storage_roots(current.memory()));
        assert_ne!(
            before.observation_point_id(),
            current.observation_point_id()
        );
        let mut recorded = RecordedStates::new();
        recorded.insert(
            ProgramPointSelector::test_entry("before".into()),
            before.clone(),
        );
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &current);
        labels.recorded_states(&recorded);
        let fact = |state: &ExecutionState| {
            let load = Address::loaded_value_at(&state.program_point(), &cell);
            Proposition::condition_is(
                StoredConditionTerm::address_equal(&load, &Address::null()),
                true,
            )
        };
        let historical = source(&fact(&before), &mut labels);
        assert!(
            historical.contains("at(before.entry,") && historical.contains("before_slot"),
            "{historical}"
        );
        let now = source(&fact(&current), &mut labels);
        assert!(
            now.contains("current_slot") && !now.contains("at(before.entry,"),
            "{now}"
        );
    }

    #[test]
    fn retained_float_reads_take_the_name_for_the_selected_point_and_load_kind() {
        use crate::kernel::{
            ExecutionValue, KernelFloatType, KernelMemoryRead, KernelTerm, KernelTermImport,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let mut labels = MemoryStateLabels::ambient();
        let points = [(); 2].map(|()| {
            ExecutionState::new()
                .begin_function_entry_memory()
                .program_point()
                .entry_integer_version(&cell, LoadKind::Int32)
                .unwrap()
        });
        assert_ne!(points[0].read_version_id(), points[1].read_version_id());
        for (i, point) in points.iter().enumerate() {
            for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
                labels.fallback_read_name(
                    (
                        KernelMemoryRead::at(point.clone(), &cell),
                        format.load_kind(),
                    ),
                    format!("point_{i}_{format:?}"),
                );
            }
        }
        for (i, point) in points.iter().enumerate().rev() {
            for format in [KernelFloatType::Float64, KernelFloatType::Float32] {
                let root = KernelTerm::float_read(format, point.clone(), cell.shared().clone());
                let value = ExecutionValue::Shared(root.clone()).into();
                assert_eq!(
                    source_stored_value(&value, &mut labels),
                    format!("point_{i}_{format:?}")
                );
                assert!(!root.has_cached_native_argument());
            }
        }
        let root = KernelTermImport::default().float(
            KernelFloatType::Float64,
            &OldMachineTerm::uint64_constant(0x7ff8_0000_0000_0412),
        );
        let value = ExecutionValue::Shared(root.clone()).into();
        assert_eq!(
            source_stored_value(&value, &mut labels),
            "float64_from_bits(0x7ff8000000000412u64)"
        );
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn retained_loads_name_the_selected_point_when_the_memory_is_shared() {
        use crate::kernel::{KernelTerm, KernelTermExport, MachineIntegerType};
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::new(
            crate::kernel::AddressBase::ExternalArgument,
            crate::kernel::AddressOffset::constant(0),
        );
        let pointer = ProgramValue::typed_pointer(address.clone(), ProgramType::Int32Pointer);
        let before = ExecutionState::new()
            .with_local("before_ptr", pointer.clone())
            .begin_function_entry_memory();
        let now = ExecutionState::new()
            .with_local("current_ptr", pointer)
            .begin_function_entry_memory();
        assert_ne!(before.observation_point_id(), now.observation_point_id());
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &now);
        labels.source_state(&before, "before".into());
        let exports = KernelTermExport::machine_export_count();
        let [earlier, current] = [&before, &now].map(|state| {
            KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                &state
                    .program_point()
                    .entry_integer_version(&address, LoadKind::Int32)
                    .expect("selected entry read"),
                &address,
                LoadKind::Int32,
            )
            .unwrap()
        });
        for (root, name) in [(&earlier, "before_ptr"), (&current, "current_ptr")] {
            let text = printer(&mut labels, Mode::Source)
                .bitvector_operand(MachineOperandView::Shared(root), Some(Hint::Signed32), 0)
                .unwrap()
                .text;
            assert!(text.contains(name), "{text}");
            assert_eq!(
                text.starts_with("at(before, "),
                name == "before_ptr",
                "{text}"
            );
            assert!(!root.has_cached_machine_leaf());
        }
        let [before_offset, current_offset] = [&earlier, &current].map(|root| {
            let index = crate::kernel::SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int32,
                root.clone(),
            )
            .unwrap();
            crate::kernel::StoredPointerOffset::from(AddressOffset::int32_scaled(index, 4))
        });
        let offsets = Proposition::Equal(
            Term::PointerOffset(before_offset.clone()),
            Term::PointerOffset(current_offset.clone()),
        );
        let text = source(&offsets, &mut labels);
        assert!(
            text.contains("at(before, ") && text.contains("before_ptr"),
            "{text}"
        );
        assert!(text.contains("current_ptr"), "{text}");
        assert!(!before_offset.has_cached_native_offset());
        assert!(!current_offset.has_cached_native_offset());
        assert!(!earlier.has_cached_machine_leaf());
        assert!(!current.has_cached_machine_leaf());
        let difference = KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Subtract,
            [current, earlier],
        );
        let text = printer(&mut labels, Mode::Source)
            .bitvector_operand(
                MachineOperandView::Shared(&difference),
                Some(Hint::Signed32),
                0,
            )
            .unwrap()
            .text;
        let (left, right) = text.split_once(" - ").expect("written subtraction");
        assert!(left.contains("current_ptr"), "{text}");
        assert!(
            right.contains("at(before, ") && right.contains("before_ptr"),
            "{text}"
        );
        assert!(!difference.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn predicate_array_arguments_keep_their_individual_states() {
        let pointer = ProgramValue::Pointer(Pointer::new(
            Address::new(
                AddressBase::Concrete("global:cells".into()),
                AddressOffset::constant(0),
            ),
            ProgramType::Int32Pointer,
        ));
        let before = ExecutionState::new()
            .with_local("cells", pointer.clone())
            .with_memory(SymbolicMemory::new().with_block("global:cells", 4));
        let copied = before
            .clone()
            .with_memory(SymbolicMemory::new().with_block("global:cells", 8));
        let current = before
            .clone()
            .with_memory(SymbolicMemory::new().with_block("global:cells", 16));
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &current);
        labels.source_state(&before, ENTRY_POINT.into());
        labels.source_state(&copied, "copied".into());
        let predicate = |memories: [&SymbolicMemory; 3]| Proposition::Predicate {
            name: "same".into(),
            arguments: std::iter::once(Term::ExecutionState(Box::new(before.clone())))
                .chain(memories.into_iter().flat_map(|memory| {
                    [
                        Term::ArrayReadPoint(crate::kernel::ProgramPoint::of_memory(memory)),
                        Term::ProgramValue(pointer.clone().into()),
                    ]
                }))
                .collect(),
        };
        assert_eq!(
            source(
                &predicate([before.memory(), copied.memory(), current.memory()]),
                &mut labels,
            ),
            "same(old(cells), at(copied, cells), cells)"
        );
        let fact = predicate([current.memory(); 3]);
        assert_eq!(source(&fact, &mut labels), "same(cells, cells, cells)");
        assert_eq!(source(&fact, &mut labels), "same(cells, cells, cells)");
    }

    #[test]
    fn reserved_predicates_print_the_click_spelling_that_lowers_to_them() {
        let cell = |name: &str| {
            ProgramValue::Pointer(Pointer::new(
                Address::new(
                    AddressBase::Concrete(format!("global:{name}")),
                    AddressOffset::constant(0),
                ),
                ProgramType::Int32Pointer,
            ))
        };
        let state = ExecutionState::new()
            .with_local("m", cell("m"))
            .with_local("p", cell("p"))
            .with_memory(SymbolicMemory::new().with_block("global:m", 4));
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &state);
        let fact = |name: String, arguments: Vec<Term>| Proposition::Predicate { name, arguments };
        let same = fact(
            crate::kernel::SAME_ALLOCATION_PREDICATE_NAME.into(),
            vec![
                Term::ProgramValue((cell("m")).into()),
                Term::ProgramValue((cell("p")).into()),
            ],
        );
        assert_eq!(source(&same, &mut labels), "same_allocation(m, p)");
        let contract = fact(
            crate::kernel::FunctionContract::predicate_name_for("ordered"),
            vec![
                Term::ExecutionState(Box::new(state.clone())),
                Term::ProgramValue((cell("p")).into()),
            ],
        );
        assert_eq!(source(&contract, &mut labels), "ordered(p)");
        for (premise, internal) in [(&same, false), (&contract, false)] {
            assert_eq!(
                crate::surface::proof_diagnostics::is_internal_premise(premise),
                internal
            );
        }
        let covers = fact(
            format!("{}4", crate::kernel::SUBOBJECT_COVERS_PREDICATE_PREFIX),
            vec![],
        );
        assert!(crate::surface::proof_diagnostics::is_internal_premise(
            &covers
        ));
        let composition = Proposition::ResourceComposition(crate::kernel::ResourceContext::new());
        assert!(crate::surface::proof_diagnostics::is_internal_premise(
            &composition
        ));
    }

    #[test]
    fn the_contract_result_local_prints_as_result() {
        let state = ExecutionState::new().with_local(
            crate::kernel::CONTRACT_RESULT,
            crate::kernel::test_terms::int32_variable_value(7),
        );
        let mut labels = MemoryStateLabels::with_state(ParameterBinding::default(), &state);
        assert_eq!(
            source(&equality(OldMachineTerm::var(Variable(7))), &mut labels),
            "result == 0"
        );
    }

    #[test]
    fn reassigned_parameters_do_not_rename_their_old_value_as_current() {
        let entry = ExecutionState::new()
            .with_local("i", crate::kernel::test_terms::int32_variable_value(7));
        let current = entry
            .clone()
            .with_local("i", crate::kernel::test_terms::int32_variable_value(8));
        let (names, values) = crate::surface::diagnostics::local_naming_tables(&entry);
        let mut labels =
            MemoryStateLabels::with_state(ParameterBinding::new(&names, &values), &current);
        assert_eq!(
            render(&equality(OldMachineTerm::var(Variable(7))), &mut labels),
            Some("old(i) == 0".into())
        );
        assert_eq!(
            render(&equality(OldMachineTerm::var(Variable(8))), &mut labels),
            Some("i == 0".into())
        );
    }
}

/// The name in `naming` that holds a slice whose count is `count`, with the
/// slice's element.
fn counted_slice_name(
    count: Variable,
    naming: &NamingTables,
) -> Option<(String, crate::kernel::SliceElement)> {
    naming
        .0
        .iter()
        .zip(&naming.1)
        .find_map(|(name, value)| match value {
            crate::kernel::ProgramExpression::Value(value)
                if let Some(held) = value.value().pointer()
                    && held.is_wide()
                    && held.shared().element_count_operand().is_some_and(|word| {
                        word.written_input_view().variable() == Some(&count)
                    })
                    && name.name().len() <= 256 =>
            {
                let crate::kernel::ProgramType::SlicePointer(element) = held.program_type() else {
                    return None;
                };
                Some((name.name().to_owned(), element))
            }
            _ => None,
        })
}

#[cfg(test)]
mod resource_tests {
    use super::*;
    use crate::kernel::{
        AddressBase, AlgebraicType, ExecutionState, LoadKind, ProgramType, ProgramValue,
    };

    #[test]
    fn resource_diagnostics_keep_each_selected_read_and_its_written_literal() {
        use crate::kernel::{KernelTermExport, RetainedProgramValue, StoredResourceField};
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
        let points = [(); 2].map(|()| {
            ExecutionState::new()
                .begin_function_entry_memory()
                .program_point()
                .entry_integer_version(&cell, kind)
                .unwrap()
        });
        assert_ne!(points[0].read_version_id(), points[1].read_version_id());
        assert_eq!(points[0].seen_memory(), points[1].seen_memory());
        let reads = points.each_ref().map(|point| {
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                OldMachineTerm::read_named(point.clone(), cell.clone(), kind),
            ))
        });
        let slots = reads.clone().map(RetainedProgramValue::from);
        let literal =
            crate::kernel::uint8(OldMachineTerm::literal_word(MachineIntegerType::UInt8, 251));
        let token = |arguments| {
            ResourceFact::View(Resource::Token {
                name: "pair".into(),
                arguments,
            })
        };
        let retained = token(ResourceFieldValues::from_stored([
            StoredResourceField::Program(slots[0].clone()),
            StoredResourceField::Input(AlgebraicValue::Program(literal.clone())),
            StoredResourceField::Program(slots[1].clone()),
        ]));
        let [first, second] = reads;
        let native = token([first, literal, second].map(AlgebraicValue::Program).into());
        let labels = || {
            let mut labels = MemoryStateLabels::default();
            for (point, name) in points.iter().zip(["first", "second"]) {
                labels.fallback_read_name(
                    (KernelMemoryRead::at(point.clone(), &cell), kind),
                    name.into(),
                );
            }
            labels
        };
        assert_eq!(
            source_resource_fact(&retained, &mut labels()),
            "views pair(first, 251u8, second)"
        );
        let expected = render_resource_fact_labeled(&native, &mut labels());
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            render_resource_fact_labeled(&retained, &mut labels()),
            expected
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(slots.iter().all(|slot| !slot.has_written_machine_output()));
        slots[0].old_form();
        assert!(slots[0].has_written_machine_output());
    }

    mod scaling_tests {
        use super::*;
        include!("../../../scaling_tests/surface/proof_diagnostics/render/resource_fields.rs");
    }

    #[test]
    fn resource_model_arguments_remain_distinct_and_quantities_survive() {
        let resource = |id| Resource::Token {
            name: "tree".into(),
            arguments: vec![AlgebraicValue::Algebraic(AlgebraicTerm {
                algebraic_type: AlgebraicType::parameter("Tree".into()),
                node: AlgebraicTermNode::Variable(Variable(id)),
            })]
            .into(),
        };
        let mut labels = MemoryStateLabels::default();
        labels.source_name(Variable(987551), "left_model".into());
        labels.source_name(Variable(987552), "right_model".into());
        let left = ResourceFact::own_quantity(resource(987551), OldMachineTerm::constant(2));
        let right = ResourceFact::View(resource(987552));
        assert_eq!(
            source_resource_fact(&left, &mut labels),
            "owns tree(left_model) (quantity 2)"
        );
        assert_eq!(
            source_resource_fact(&right, &mut labels),
            "views tree(right_model)"
        );
        assert_eq!(
            source(
                &Proposition::ResourceSeparate {
                    left: Box::new(left.resource().clone()),
                    right: Box::new(right.resource().clone())
                },
                &mut labels
            ),
            "separate(tree(left_model), tree(right_model))"
        );
    }
}

/// The variable a match binding declares, when it is one. A wide slice
/// binding is read by [`Printer::arm_pattern`] itself.
fn binding_variable(binding: &crate::kernel::AlgebraicValue) -> Option<Variable> {
    use crate::kernel::AlgebraicValue as V;
    match binding {
        V::Program(value) => match value.numeric_value() {
            crate::kernel::ProgramValue::Parameter(term) => match term.node {
                AlgebraicTermNode::Variable(variable) => Some(variable),
                _ => None,
            },
            value => super::diagnostic_value_variable(value),
        },
        V::Integer(IntegerTerm::Variable(variable)) => Some(*variable),
        V::Algebraic(term) => match term.node {
            AlgebraicTermNode::Variable(variable) => Some(variable),
            _ => None,
        },
        V::Integer(_) => None,
    }
}

/// The component a single tuple arm projects: the index of the binding
/// whose declared variable is the arm's body, so the match is `t.index`
/// (`design/tuples.md`). Read from the arm's retained structure.
fn projected_binding(
    variant: &str,
    bindings: &[crate::kernel::AlgebraicValue],
    body: Variable,
) -> Option<usize> {
    crate::surface::tuples::arity(variant)?;
    bindings
        .iter()
        .rposition(|binding| binding_variable(binding) == Some(body))
}

#[cfg(test)]
mod float_value_tests {
    use super::*;

    #[test]
    fn float_values_print_from_their_retained_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let printed = super::super::float_value_tests::float_shapes()
            .into_iter()
            .map(|(name, value)| {
                let mut labels = MemoryStateLabels::default();
                let source = printer(&mut labels, Mode::Source).cvalue(&value, 0);
                let mut labels = MemoryStateLabels::default();
                let report = printer(&mut labels, Mode::Exact).cvalue(&value, 0);
                format!(
                    "{name}: {} | {:?}",
                    source.expect("source spelling").text,
                    report.map(|spelled| spelled.text)
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            printed,
            [
                "Float32/var: <unnamed A> | None",
                "Float32/literal: float32_from_bits(0x3fc00000) | None",
                "Float32/read: at(<state A>, *<pointer A>) | None",
                "Float32/negate: -<unnamed A> | None",
                "Float32/add: <unnamed A> + <unnamed B> | None",
                "Float32/multiply: -<unnamed A> * at(<state A>, *<pointer A>) | None",
                "Float32/add_literal: <unnamed A> + float32_from_bits(0x3fc00000) | None",
                "Float32/call: sqrtf(<unnamed A>) | None",
                "Float32/convert: c_int32_to_float32(<unnamed A>) | None",
                "Float64/var: <unnamed A> | None",
                "Float64/literal: float64_from_bits(0x3ff8000000000000u64) | None",
                "Float64/read: at(<state A>, *<pointer A>) | None",
                "Float64/negate: -<unnamed A> | None",
                "Float64/add: <unnamed A> + <unnamed B> | None",
                "Float64/multiply: -<unnamed A> * at(<state A>, *<pointer A>) | None",
                "Float64/add_literal: <unnamed A> + float64_from_bits(0x3ff8000000000000u64) | None",
                "Float64/call: sqrtf(<unnamed A>) | None",
                "Float64/convert: c_int32_to_float64(<unnamed A>) | None",
                "Float64/widen: <unnamed A> as double | None",
                "Float64/widen_literal: float32_from_bits(0x3fc00000) as double | None",
                "Float32/imported: <unnamed A> + 1 | None",
            ]
        );
    }
}
