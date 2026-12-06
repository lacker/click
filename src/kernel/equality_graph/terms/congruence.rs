//! Congruence signatures, not function evaluation or predicate search.
//! Curried application nodes have shallow keys and indexed parent uses. A late
//! operand merge therefore updates precisely the applications depending on it.
use super::*;
use crate::kernel::MachineIntegerType;
use crate::kernel::WrittenPointerEquality;
use crate::kernel::binary_term;
use crate::kernel::machine_integer::comparison::integer_comparison_field;
use crate::kernel::machine_integer::representation;
use crate::kernel::{
    BitvectorUnaryOp as U, CarrierWidth as W, OldMachineTerm as T, ProgramType, ProgramValue,
    PureFunctionArgument as A, SharedPureApplication, StoredConditionTerm as C,
};
use crate::kernel::{CompareRelation, OverflowOperation};
use crate::kernel::{IntegerComparisonOperator, MachineBinaryOp, SharedIntegerTerm};
use crate::kernel::{MachineCastSpelling, cast_op};

enum CallInput<'a> {
    Captured(&'a SharedPureApplication),
    TypedMachine(&'a str, &'a [A]),
}

impl<'a> CallInput<'a> {
    fn name(&self) -> &'a str {
        match self {
            Self::Captured(application) => application.name(),
            Self::TypedMachine(name, _) => name,
        }
    }

    fn arity(&self) -> usize {
        match self {
            Self::Captured(application) => application.arity(),
            Self::TypedMachine(_, arguments) => arguments.len(),
        }
    }

    fn argument(&self, index: usize) -> &'a A {
        match self {
            Self::Captured(application) => application.argument(index),
            Self::TypedMachine(_, arguments) => &arguments[index],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum ArgumentTag {
    Value(ProgramType),
    /// The array's read state, none for an array read at no state.
    Array(Option<crate::kernel::program_point::ReadKey>, ProgramType),
    Algebraic,
    ProvenanceRead(ReadKey),
    PointerBoundsRead(ReadKey),
    PointerRootBounds,
    PointerSubobjectBounds,
    PointerCallProvenance,
    PointerCallBounds,
    Integer,
    /// The element count of a slice-valued pure application, a projection
    /// of its identity as provenance and bounds are
    /// (`design/rust-slice-values.md`, step 2b-iii-b-ii).
    PointerCallCount,
}

fn pointer_domain_read_key(read: &crate::kernel::LoadedPointerView) -> ReadKey {
    read.point.congruence_read_key()
}

/// The head an interned call gets: a pointer function's value, its
/// identity, or a `-> Bool` function's application.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::kernel::equality_graph) enum CallHead {
    Pointer,
    PointerIdentity,
    Bool,
    Machine(W),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(in crate::kernel::equality_graph) enum ConditionKind {
    Int32Eq,
    Int32Lt,
    Int32Le,
    Int32Gt,
    Int32Ge,
    Int32AddOverflow,
    UInt64Eq,
    Int64Lt,
    Int64Le,
    Int64Gt,
    Int64Ge,
    UInt64Lt,
    UInt64Le,
    UInt64Gt,
    UInt64Ge,
    AddressEq,
    PointerEq,
    OffsetEq,
    AlgebraicEq,
    IntegerEq,
    IntegerNe,
    IntegerLt,
    IntegerLe,
    IntegerGt,
    IntegerGe,
    UInt32Lt,
    UInt32Le,
    UInt32Gt,
    UInt32Ge,
    /// The logical equality of two `Bool` values (rule L-Eq).
    BoolEq,
    /// A fact about a `Bool` value that is not a comparison: an
    /// application, a conditional or a read. Its truth is the annotation of
    /// the value's class, which can also arrive through an L-Eq merge.
    BoolValue,
}

/// Shared classification for registration and the opaque-atom lookup fast path.
/// An expression with indexed operands must never be queried as an opaque atom.
pub(in crate::kernel::equality_graph) fn has_machine_operands(term: &T) -> bool {
    matches!(
        term,
        T::RetainedBinary { .. }
            | T::RetainedUnary(_)
            | T::Cast { .. }
            | T::ClickFunctionApplication { .. }
            | T::PureApplicationCount(_)
            | T::IntegerToMachine { .. }
            | T::MemoryLoad(..)
    ) || matches!(term, T::RetainedVariable(variable) if crate::kernel::is_load_variable(variable.variable()))
}

/// A local wrapping identity used only by the comparison graph. Literal
/// matching examines two operation roots and leaves their source terms intact.
fn add_sub_cancel_operand(term: &T) -> Option<&T> {
    let T::RetainedBinary {
        format,
        op,
        left,
        right,
    } = term
    else {
        return None;
    };
    if !matches!(format.format().bits(), 32 | 64) {
        return None;
    }
    let view = crate::kernel::MachineOperandView::Shared(left.root());
    let (inner_format, inner_op, [_, added]) = view.binary()?;
    if *format != inner_format
        || !matches!(
            (op, inner_op),
            (MachineBinaryOp::Add, MachineBinaryOp::Subtract)
                | (MachineBinaryOp::Subtract, MachineBinaryOp::Add)
        )
    {
        return None;
    }
    let literal = added.written_literal_bits()?;
    if !matches!(literal.0.format().bits(), 32 | 64)
        || crate::kernel::MachineOperandView::Shared(right.root()).written_literal_bits()
            != Some(literal)
    {
        return None;
    }
    let T::RetainedBinary { left: base, .. } = left.written() else {
        return None;
    };
    Some(base.written())
}

impl TermClasses {
    /// Walk mixed-width machine applications once. In particular, a nested
    /// pure call does not recursively canonicalize every enclosing subtree.
    pub(super) fn intern_machine(&mut self, term: &T, wide: bool) -> u64 {
        self.intern_typed_machine(term, if wide { W::Bits64 } else { W::Bits32 })
    }

    pub(super) fn intern_typed_machine(&mut self, term: &T, width: W) -> u64 {
        self.intern_expression(Some((term, width)), None, None, None, None)
    }

    /// Admits `left == right` between two native values of `width`.
    #[cfg(test)]
    pub(in crate::kernel::equality_graph) fn add_typed_equality(
        &mut self,
        width: W,
        left: &T,
        right: &T,
    ) -> bool {
        let left = self.intern_typed_machine(left, width);
        let right = self.intern_typed_machine(right, width);
        left != right && self.close(vec![(left, right)])
    }

    /// Interns a native value of `width` and drains the registrations it
    /// queued (load applications, sign relations), as a comparison does.
    #[cfg(test)]
    pub(in crate::kernel::equality_graph) fn register_typed(&mut self, width: W, term: &T) -> u64 {
        let id = self.intern_typed_machine(term, width);
        self.register_pending_loads();
        id
    }

    /// Whether two native values of `width` are one class.
    #[cfg(test)]
    pub(in crate::kernel::equality_graph) fn are_typed_equal(
        &mut self,
        width: W,
        left: &T,
        right: &T,
    ) -> bool {
        let left = self.intern_typed_machine(left, width);
        let right = self.intern_typed_machine(right, width);
        self.root(left) == self.root(right)
    }

    pub(super) fn intern_algebraic(&mut self, term: &crate::kernel::AlgebraicTerm) -> u64 {
        self.intern_expression(None, Some(term), None, None, None)
    }

    pub(super) fn intern_integer(&mut self, term: &crate::kernel::IntegerTerm) -> u64 {
        self.intern_expression(None, None, Some(term), None, None)
    }

    pub(in crate::kernel::equality_graph) fn add_integer_equality(
        &mut self,
        left: &crate::kernel::IntegerTerm,
        right: &crate::kernel::IntegerTerm,
    ) -> bool {
        let a = self.intern_integer(left);
        let b = self.intern_integer(right);
        self.register_pending_loads();
        self.close(vec![(a, b)])
    }

    /// Read an admitted observation through its carrier without exporting it.
    /// The caller retains the original Integer source for restriction/replay.
    pub(in crate::kernel::equality_graph) fn admit_observation_comparison(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
    ) -> bool {
        let mut next = Some(view.clone());
        let mut changed = false;
        while let Some(view) = next {
            next = view.cancelled_equality();
            changed = self.admit_observation_comparison_leaf(&view) || changed;
        }
        changed
    }

    fn admit_observation_comparison_leaf(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
    ) -> bool {
        use crate::kernel::machine_integer::Relation;
        if matches!(view.relation, Relation::Less | Relation::LessEqual)
            && let Some(widened) = view.widened()
        {
            return self.admit_observation_comparison(&widened);
        }
        let operands = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let (relation, truth) = match view.relation {
            Relation::Equal => (CompareRelation::Equal, true),
            Relation::NotEqual => (CompareRelation::Equal, false),
            Relation::Less => (CompareRelation::LessThan, true),
            Relation::LessEqual => (CompareRelation::LessEqual, true),
        };
        let format =
            if relation == CompareRelation::Equal && view.format == MachineIntegerType::UInt64 {
                MachineIntegerType::Int64
            } else {
                view.format
            };
        if relation == CompareRelation::Equal && truth {
            let width = Self::machine_comparison_width(format, relation, operands);
            let [left, right] = operands.map(|operand| match operand {
                crate::kernel::MachineOperandView::Shared(term) => {
                    self.intern_shared_machine(term, width)
                }
                crate::kernel::MachineOperandView::Old(term) => {
                    self.intern_typed_machine(term, width)
                }
            });
            self.register_pending_loads();
            self.close(vec![(left, right)])
        } else {
            self.admit_machine_comparison(format, relation, operands, truth)
        }
    }

    /// Equality of Integers implies equality of their 32-bit residues.
    /// Visit only the rule's bounded Integer skeleton; machine observations
    /// register their existing shared graph, never a boxed expansion.
    pub(in crate::kernel::equality_graph) fn add_modular_integer_equality(
        &mut self,
        left: &crate::kernel::IntegerTerm,
        right: &crate::kernel::IntegerTerm,
    ) -> bool {
        let (mut remaining, mut observed) = (64, false);
        let mut pending = Vec::new();
        let Some(left) =
            self.modular_integer_word32(left, &mut remaining, &mut observed, &mut pending)
        else {
            return false;
        };
        let Some(right) =
            self.modular_integer_word32(right, &mut remaining, &mut observed, &mut pending)
        else {
            return false;
        };
        if !observed {
            return false;
        }
        self.register_pending_loads();
        pending.push((left, right));
        self.close(pending)
    }

    fn modular_integer_word32(
        &mut self,
        term: &crate::kernel::IntegerTerm,
        remaining: &mut usize,
        observed: &mut bool,
        pending: &mut Vec<(u64, u64)>,
    ) -> Option<u64> {
        use crate::kernel::machine_integer::Operation;
        use crate::kernel::{IntegerTerm as I, MachineOperandView as V};
        use num_traits::ToPrimitive;
        crate::instrumentation::record_deterministic_work(1);
        *remaining = remaining.checked_sub(1)?;
        Some(match term {
            I::Machine(machine) if machine.ty().format().bits() == 32 => {
                *observed = true;
                match machine.operand_view() {
                    V::Shared(term) => self.intern_shared_machine(term, W::Bits32),
                    V::Old(term) => self.intern_int32(term),
                }
            }
            I::Constant(value) => {
                let modulus = num_bigint::BigInt::from(1u64 << 32);
                let residue = ((value % &modulus) + &modulus) % &modulus;
                self.intern_int32(&T::constant(residue.to_u32()?))
            }
            I::Negate(inner) => {
                let inner = self.modular_integer_word32(inner, remaining, observed, pending)?;
                let zero = self.intern_int32(&T::constant(0));
                self.modular_word_operation(MachineBinaryOp::Subtract, zero, inner, pending)
            }
            _ => {
                let (operation, left, right) = Operation::of_exact(term)?;
                let left = self.modular_integer_word32(left, remaining, observed, pending)?;
                let right = self.modular_integer_word32(right, remaining, observed, pending)?;
                let op = match operation {
                    Operation::Add => MachineBinaryOp::Add,
                    Operation::Subtract => MachineBinaryOp::Subtract,
                    Operation::Multiply => MachineBinaryOp::Multiply,
                };
                self.modular_word_operation(op, left, right, pending)
            }
        })
    }

    /// The old residue map used folded word constructors. Preserve those
    /// identities in checking, using indexed graph nodes rather than exporting
    /// operands. Cancellation follows one smaller operation at a time and memoizes
    /// every visited pair, including shared prefixes across admissions.
    fn modular_word_operation(
        &mut self,
        op: MachineBinaryOp,
        mut left: u64,
        mut right: u64,
        pending: &mut Vec<(u64, u64)>,
    ) -> u64 {
        use crate::kernel::BitvectorBinaryOp as B;
        use MachineBinaryOp::{Add, Multiply, Subtract};
        let mut visited = Vec::new();
        let result = loop {
            crate::instrumentation::record_deterministic_work(1);
            let key = (op, left, right);
            // Keep the structural operation connected to its folded result.
            // These are checking equalities, never replacement stored terms.
            let raw = self.intern_node(if op == Add {
                Node::Int32Add(left, right)
            } else {
                Node::Int32Binary(
                    Int32Binary::Other(B::Machine(MachineIntegerType::Int32, op)),
                    left,
                    right,
                )
            });
            if let Some(&known) = self.modular_word_operations.get(&key) {
                pending.push((raw, known));
                break known;
            }
            visited.push((key, raw));
            let constant = |id| {
                self.int32_constants
                    .get(&self.root(id))
                    .copied()
                    .map(|v| v as u32)
            };
            let (a, b) = (constant(left), constant(right));
            if let (Some(a), Some(b)) = (a, b) {
                let bits = match op {
                    Add => a.wrapping_add(b),
                    Subtract => a.wrapping_sub(b),
                    Multiply => a.wrapping_mul(b),
                    _ => unreachable!(),
                };
                break self.intern_int32(&T::constant(bits));
            }
            let addition = |id| match self.applications.get(&id) {
                Some(Application::Int32Add(a, b)) => Some((*a, *b)),
                _ => None,
            };
            let subtraction = |id| match self.applications.get(&id) {
                Some(Application::Int32Binary(
                    Int32Binary::Other(B::Machine(MachineIntegerType::Int32, Subtract)),
                    a,
                    b,
                )) => Some((*a, *b)),
                _ => None,
            };
            match op {
                Add => {
                    if b == Some(0) {
                        break left;
                    }
                    if a == Some(0) {
                        break right;
                    }
                    if let Some((base, removed)) = subtraction(right)
                        && removed == left
                    {
                        break base;
                    }
                    if let Some((base, removed)) = subtraction(left)
                        && removed == right
                    {
                        break base;
                    }
                    let mut cancelled = None;
                    for (negation, sum) in [(left, right), (right, left)] {
                        if let (Some((zero, removed)), Some((a, b))) =
                            (subtraction(negation), addition(sum))
                            && constant(zero) == Some(0)
                        {
                            if removed == a {
                                cancelled = Some(b);
                            }
                            if removed == b {
                                cancelled = Some(a);
                            }
                        }
                    }
                    if let Some(id) = cancelled {
                        break id;
                    }
                }
                Subtract => {
                    if b == Some(0) {
                        break left;
                    }
                    if left == right {
                        break self.intern_int32(&T::constant(0));
                    }
                    let (l, r) = (addition(left), addition(right));
                    if let (Some((a, b)), Some((c, d))) = (l, r) {
                        let next = if a == c {
                            Some((b, d))
                        } else if a == d {
                            Some((b, c))
                        } else if b == c {
                            Some((a, d))
                        } else if b == d {
                            Some((a, c))
                        } else {
                            None
                        };
                        if let Some((a, b)) = next {
                            left = a;
                            right = b;
                            continue;
                        }
                    }
                    if let Some((a, b)) = l {
                        if a == right {
                            break b;
                        }
                        if b == right {
                            break a;
                        }
                    }
                    if let Some((a, b)) = r {
                        let remaining = if a == left {
                            Some(b)
                        } else if b == left {
                            Some(a)
                        } else {
                            None
                        };
                        if let Some(remaining) = remaining {
                            left = self.intern_int32(&T::constant(0));
                            right = remaining;
                            continue;
                        }
                    }
                }
                Multiply => {
                    if a == Some(0) || b == Some(0) {
                        break self.intern_int32(&T::constant(0));
                    }
                    if a == Some(1) {
                        break right;
                    }
                    if b == Some(1) {
                        break left;
                    }
                }
                _ => unreachable!(),
            }
            break self.intern_node(if op == Add {
                Node::Int32Add(left, right)
            } else {
                Node::Int32Binary(
                    Int32Binary::Other(B::Machine(MachineIntegerType::Int32, op)),
                    left,
                    right,
                )
            });
        };
        for (key, raw) in visited {
            self.modular_word_operations.insert(key, result);
            pending.push((raw, result));
        }
        result
    }

    pub(in crate::kernel::equality_graph) fn are_integer_equal(
        &mut self,
        left: &crate::kernel::IntegerTerm,
        right: &crate::kernel::IntegerTerm,
    ) -> bool {
        let a = self.intern_integer(left);
        let b = self.intern_integer(right);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    pub(super) fn intern_pointer_call(&mut self, application: &SharedPureApplication) -> u64 {
        self.intern_expression(
            None,
            None,
            None,
            None,
            Some((CallInput::Captured(application), CallHead::Pointer)),
        )
    }

    pub(super) fn intern_pointer_call_identity(
        &mut self,
        application: &SharedPureApplication,
    ) -> u64 {
        self.intern_expression(
            None,
            None,
            None,
            None,
            Some((CallInput::Captured(application), CallHead::PointerIdentity)),
        )
    }

    pub(super) fn intern_captured_machine_call(
        &mut self,
        application: &SharedPureApplication,
        width: W,
    ) -> u64 {
        self.intern_expression(
            None,
            None,
            None,
            None,
            Some((CallInput::Captured(application), CallHead::Machine(width))),
        )
    }

    pub(super) fn intern_retained_machine_call(
        &mut self,
        name: &str,
        arguments: &[crate::kernel::KernelTerm],
        width: W,
    ) -> u64 {
        let arguments =
            crate::kernel::KernelTermExport::default().machine_call_arguments(arguments);
        self.intern_expression(
            None,
            None,
            None,
            None,
            Some((
                CallInput::TypedMachine(name, &arguments),
                CallHead::Machine(width),
            )),
        )
    }

    /// The class of a `-> Bool` pure function's application: its head and
    /// argument classes, so applications to equal arguments are congruent.
    pub(super) fn intern_bool_call(&mut self, application: &SharedPureApplication) -> u64 {
        self.intern_expression(
            None,
            None,
            None,
            None,
            Some((CallInput::Captured(application), CallHead::Bool)),
        )
    }

    pub(super) fn intern_observation_round_trip(
        &mut self,
        format: MachineIntegerType,
        operand: u64,
    ) -> u64 {
        let observe = self.intern_node(Node::IntegerOperation(IntegerOperation::Observe(format)));
        let observed = self.intern_node(Node::Apply(observe, operand));
        let convert = self.intern_node(Node::IntegerToMachine(format));
        let converted = self.intern_node(Node::Apply(convert, observed));
        self.close(vec![(converted, operand)]);
        converted
    }

    fn intern_expression(
        &mut self,
        machine: Option<(&T, W)>,
        algebraic: Option<&crate::kernel::AlgebraicTerm>,
        integer: Option<&crate::kernel::IntegerTerm>,
        value: Option<&ProgramValue>,
        application: Option<(CallInput<'_>, CallHead)>,
    ) -> u64 {
        enum Binary {
            Int32Add,
            Int32(Int32Binary),
            UInt64(UInt64Binary),
        }
        enum Work<'a> {
            Application(CallInput<'a>, CallHead),
            Algebraic(&'a crate::kernel::AlgebraicTerm),
            Integer(&'a crate::kernel::IntegerTerm),
            RememberInteger(crate::kernel::SharedIntegerTerm),
            Field(&'a crate::kernel::AlgebraicValue),
            Machine(&'a T, W),
            RetainedMachine(&'a crate::kernel::SharedMachineIntegerTerm, W),
            OpaqueCount(&'a T),
            Argument(&'a A),
            Value(&'a ProgramValue),
            Wrap(ArgumentTag),
            Call(u64, usize),
            /// Exact observation followed by conversion back to its own type.
            /// Keep both written application nodes and join their word value.
            ObservationRoundTrip(crate::kernel::MachineIntegerType),
            Binary(Binary),
            Unary(Int32Unary, bool),
            /// A conversion into an 8- or 16-bit format, whose operand's
            /// class is on the value stack: the cast node, joined with its
            /// rule-K7 word.
            NarrowCast {
                source: MachineIntegerType,
                destination: MachineIntegerType,
                inverse: bool,
            },
        }
        let mut pending = if let Some(value) = value {
            vec![Work::Value(value)]
        } else if let Some((term, width)) = machine {
            vec![Work::Machine(term, width)]
        } else if let Some(term) = integer {
            vec![Work::Integer(term)]
        } else if let Some((call, head)) = application {
            vec![Work::Application(call, head)]
        } else {
            vec![Work::Algebraic(algebraic.expect("expression"))]
        };
        // Shared Integer children form a DAG: process each selected node once,
        // including when a source uses the same large child twice.
        let mut integer_values = std::collections::BTreeMap::new();
        let mut values = Vec::new();
        while let Some(work) = pending.pop() {
            // Preserve existing scalar work accounting; new argument/call
            // nodes are charged once each, like the old wide traversal.
            if !matches!(
                &work,
                Work::Machine(_, W::Bits32) | Work::Binary(Binary::Int32Add | Binary::Int32(_))
            ) {
                crate::instrumentation::record_deterministic_work(1);
            }
            // A 64-bit read, for its call-kept source once interned.
            let mut uint64_read_cell = None;
            let scalar_source = match &work {
                Work::Machine(term, W::Bits32) if matches!(term, T::If { .. }) => Some(*term),
                _ => None,
            };
            let node = match work {
                Work::Application(application, identity) => {
                    if let CallHead::Machine(width) = identity {
                        let symbol = SharedPureApplication::intern(
                            format!("click:{}", application.name()),
                            vec![],
                        );
                        let arity = application.arity();
                        let head = self.intern_node(Node::Function(symbol, width, arity));
                        pending.push(Work::Call(head, arity));
                        pending.extend(
                            (0..arity)
                                .rev()
                                .map(|index| Work::Argument(application.argument(index))),
                        );
                        continue;
                    }
                    let CallInput::Captured(application) = application else {
                        unreachable!("typed machine application");
                    };
                    let symbol =
                        SharedPureApplication::intern(application.name().to_owned(), vec![]);
                    let arguments = application.arguments();
                    let arity = arguments.len();
                    let head = self.intern_node(match identity {
                        CallHead::PointerIdentity => Node::PointerFunctionValue(symbol, arity),
                        CallHead::Pointer => Node::PointerFunction(symbol, arity),
                        CallHead::Bool => Node::BoolFunction(symbol, arity),
                        CallHead::Machine(_) => unreachable!("captured machine call"),
                    });
                    pending.push(Work::Call(head, arity));
                    pending.extend(arguments.iter().rev().map(Work::Argument));
                    continue;
                }
                Work::OpaqueCount(term) => {
                    values
                        .push(self.opaque_argument(&A::Value(ProgramValue::UInt64(term.clone()))));
                    continue;
                }
                Work::RememberInteger(term) => {
                    // Register literal identities as equalities, retaining the
                    // original operation node and its source spelling.
                    use crate::kernel::IntegerTerm as I;
                    let value = *values.last().expect("Integer value");
                    let zero = |t: &crate::kernel::SharedIntegerTerm| matches!(t.as_ref(), I::Constant(n) if n == &0.into());
                    let one = |t: &crate::kernel::SharedIntegerTerm| matches!(t.as_ref(), I::Constant(n) if n == &1.into());
                    let equivalent = match term.as_ref() {
                        I::Add(a, b) if zero(b) => Some(a),
                        I::Add(a, b) if zero(a) => Some(b),
                        I::Subtract(a, b) if zero(b) => Some(a),
                        I::Multiply(a, b) if zero(a) || one(b) => Some(a),
                        I::Multiply(a, b) if zero(b) || one(a) => Some(b),
                        _ => None,
                    };
                    if let Some(other) = equivalent.and_then(|child| integer_values.get(child)) {
                        self.close(vec![(value, *other)]);
                    }
                    // The same identities for an operand whose class holds the
                    // literal now or learns it later.
                    let operation = match term.as_ref() {
                        I::Add(a, b) => Some((IntegerOperation::Add, a, b)),
                        I::Subtract(a, b) => Some((IntegerOperation::Subtract, a, b)),
                        I::Multiply(a, b) => Some((IntegerOperation::Multiply, a, b)),
                        _ => None,
                    };
                    if let Some((operation, a, b)) = operation
                        && let (Some(a), Some(b)) = (
                            integer_values.get(a).copied(),
                            integer_values.get(b).copied(),
                        )
                        && let Some(union) = self.register_integer_identity(value, operation, a, b)
                    {
                        self.close(vec![union]);
                    }
                    // Surface writes a negative literal as one constant, while
                    // theorem substitution retains Negate(Constant). Connect
                    // these spellings without rewriting either stored term or
                    // evaluating symbolic arithmetic beneath a negation.
                    if let I::Negate(child) = term.as_ref()
                        && let I::Constant(number) = child.as_ref()
                    {
                        crate::instrumentation::record_deterministic_work(
                            number.bits() as usize + 1,
                        );
                        let literal =
                            self.intern_node(Node::IntegerAtom(I::Constant(-number).into()));
                        self.close(vec![(value, literal)]);
                    }
                    integer_values.insert(term, value);
                    continue;
                }
                Work::Integer(term) => {
                    use crate::kernel::IntegerTerm as I;
                    let shared = crate::kernel::SharedIntegerTerm::intern(term.clone());
                    if let Some(value) = integer_values.get(&shared) {
                        values.push(*value);
                        continue;
                    }
                    pending.push(Work::RememberInteger(shared.clone()));
                    let binary = match term {
                        I::Add(a, b) => Some((IntegerOperation::Add, a, b)),
                        I::Subtract(a, b) => Some((IntegerOperation::Subtract, a, b)),
                        I::Multiply(a, b) => Some((IntegerOperation::Multiply, a, b)),
                        I::TruncatingQuotient(a, b) => Some((IntegerOperation::Quotient, a, b)),
                        I::TruncatingRemainder(a, b) => Some((IntegerOperation::Remainder, a, b)),
                        _ => None,
                    };
                    if let Some((op, a, b)) = binary {
                        let head = self.intern_node(Node::IntegerOperation(op));
                        pending.push(Work::Call(head, 2));
                        pending.push(Work::Integer(b));
                        pending.push(Work::Integer(a));
                        continue;
                    }
                    match term {
                        I::Constant(value) => {
                            use crate::kernel::{MachineIntegerConstant, MachineIntegerType as M};
                            let literal = self.intern_node(Node::IntegerAtom(shared));
                            if value == &0.into() {
                                self.record_integer_unit_literal(literal, IntegerUnit::Zero);
                            } else if value == &1.into() {
                                self.record_integer_unit_literal(literal, IntegerUnit::One);
                            }
                            // Literal observations are folded by Integer constructors.
                            // Install their bounded typed spellings so a late machine
                            // equality reaches that same canonical Integer literal.
                            for ty in [
                                M::Int8,
                                M::UInt8,
                                M::Int16,
                                M::UInt16,
                                M::Int32,
                                M::UInt32,
                                M::Int64,
                                M::UInt64,
                                M::Int128,
                                M::UInt128,
                            ] {
                                let Some(bits) =
                                    MachineIntegerConstant::from_integer(ty.format(), value)
                                        .and_then(|constant| ty.constant_term(constant))
                                else {
                                    continue;
                                };
                                let operand =
                                    self.intern_typed_machine(&bits, W::of_machine_type(ty));
                                let head = self.intern_node(Node::IntegerOperation(
                                    IntegerOperation::Observe(ty),
                                ));
                                let observed = self.intern_node(Node::Apply(head, operand));
                                self.close(vec![(literal, observed)]);
                            }
                            values.push(literal);
                            continue;
                        }
                        I::Machine(value) => {
                            let head = self.intern_node(Node::IntegerOperation(
                                IntegerOperation::Observe(value.ty()),
                            ));
                            let width = W::of_machine_type(value.ty());
                            if let Some(term) = value.shared_operand() {
                                let operand = self.intern_shared_machine(term, width);
                                values.push(self.intern_node(Node::Apply(head, operand)));
                            } else {
                                pending.push(Work::Call(head, 1));
                                pending.push(Work::Machine(value.value(), width));
                            }
                            continue;
                        }
                        I::Negate(value) => {
                            let head =
                                self.intern_node(Node::IntegerOperation(IntegerOperation::Negate));
                            pending.push(Work::Call(head, 1));
                            pending.push(Work::Integer(value));
                            continue;
                        }
                        I::PureFunctionApplication(application) => {
                            let symbol = SharedPureApplication::intern(
                                application.name().to_owned(),
                                vec![],
                            );
                            let head = self.intern_node(Node::IntegerFunction(
                                symbol,
                                application.arguments().len(),
                            ));
                            pending.push(Work::Call(head, application.arguments().len()));
                            pending
                                .extend(application.arguments().iter().rev().map(Work::Argument));
                            continue;
                        }
                        I::RangeFold {
                            index,
                            initial,
                            accumulator,
                            item,
                            body,
                        } => {
                            // Keep the bound body opaque and exact. Endpoints
                            // and initial value are outside its binding scope,
                            // so ordinary congruence applies to those children.
                            let head = self.intern_node(Node::IntegerFold(
                                index.machine_item_type(),
                                *accumulator,
                                *item,
                                body.clone(),
                            ));
                            pending.push(Work::Call(head, 3));
                            pending.push(Work::Integer(initial));
                            match index {
                                crate::kernel::IntegerRangeFoldIndex::Int32 { start, end } => {
                                    pending.push(Work::RetainedMachine(
                                        end.machine_operand(),
                                        W::Bits32,
                                    ));
                                    pending.push(Work::RetainedMachine(
                                        start.machine_operand(),
                                        W::Bits32,
                                    ));
                                }
                                crate::kernel::IntegerRangeFoldIndex::UInt64 { start, end } => {
                                    pending.push(Work::RetainedMachine(
                                        end.machine_operand(),
                                        W::Bits64,
                                    ));
                                    pending.push(Work::RetainedMachine(
                                        start.machine_operand(),
                                        W::Bits64,
                                    ));
                                }
                                crate::kernel::IntegerRangeFoldIndex::Integer { start, end } => {
                                    pending.push(Work::Integer(end));
                                    pending.push(Work::Integer(start));
                                }
                            }
                            continue;
                        }
                        // Other binder-bearing terms retain their complete,
                        // shallow interned identity.
                        _ => Node::IntegerAtom(shared),
                    }
                }
                Work::Algebraic(term) => {
                    use crate::kernel::AlgebraicTermNode as N;
                    let ty = self.algebraic_type_token(&term.algebraic_type);
                    match &term.node {
                        N::Variable(variable) => Node::AlgebraicVariable(ty, *variable),
                        N::Constructor { variant, fields } => {
                            let head = self.intern_node(Node::AlgebraicConstructor(
                                ty,
                                variant.clone(),
                                fields.len(),
                            ));
                            pending.push(Work::Call(head, fields.len()));
                            pending.extend(fields.iter().rev().map(Work::Field));
                            continue;
                        }
                        N::PureFunctionApplication { name, arguments } => {
                            let head = self.intern_node(Node::AlgebraicFunction(
                                ty,
                                name.clone(),
                                arguments.len(),
                            ));
                            pending.push(Work::Call(head, arguments.len()));
                            pending.extend(arguments.iter().rev().map(Work::Argument));
                            continue;
                        }
                        N::MemoryLoad {
                            point: memory,
                            pointer,
                        } => {
                            let head = self.intern_node(Node::AlgebraicMemoryRead(
                                ty.clone(),
                                memory.congruence_read_key(),
                            ));
                            let address = self.numeric_address(pointer);
                            Node::Apply(head, address)
                        }
                        // Match binds payload variables. Do not equate bodies
                        // by a signature that would forget their binding scope.
                        // A conditional is an atom by its whole identity, as a
                        // scalar conditional is.
                        N::Match { .. } | N::If { .. } => {
                            values.push(self.opaque_argument(&A::algebraic(term.clone())));
                            continue;
                        }
                    }
                }
                Work::Field(field) => {
                    use crate::kernel::AlgebraicValue as V;
                    match field {
                        // A value of an abstract type is its algebraic term,
                        // so a field holding one is congruent with a field
                        // holding an equal one.
                        V::Program(ProgramValue::Parameter(term)) => {
                            pending.push(Work::Algebraic(term))
                        }
                        V::Program(value) => pending.push(Work::Value(value)),
                        V::Algebraic(term) => pending.push(Work::Algebraic(term)),
                        V::Integer(term) => {
                            pending.push(Work::Wrap(ArgumentTag::Integer));
                            pending.push(Work::Integer(term));
                        }
                    }
                    continue;
                }
                Work::RetainedMachine(term, width) => {
                    if let Some(root) = term.shared_operand() {
                        values.push(self.intern_shared_machine(root, width));
                    } else {
                        pending.push(Work::Machine(term.value(), width));
                    }
                    continue;
                }
                Work::Machine(term, width) => {
                    let wide = width == W::Bits64;
                    // Structural arithmetic stays intact in logical terms.
                    // Register its total word identities only for comparison.
                    if wide
                        && let T::RetainedBinary {
                            format,
                            op,
                            left,
                            right,
                        } = term
                        && matches!(
                            format,
                            MachineIntegerType::Int64 | MachineIntegerType::UInt64
                        )
                    {
                        let zero = |t: &T| {
                            matches!(
                                t.written_literal_bits(),
                                Some((crate::kernel::MachineIntegerType::Int64, 0))
                                    | Some((crate::kernel::MachineIntegerType::UInt64, 0))
                            )
                        };
                        let one = |t: &T| {
                            matches!(
                                t.written_literal_bits(),
                                Some((crate::kernel::MachineIntegerType::Int64, 1))
                                    | Some((crate::kernel::MachineIntegerType::UInt64, 1))
                            )
                        };
                        let identity = match op {
                            MachineBinaryOp::Add if zero(left) => Some(right.as_ref()),
                            MachineBinaryOp::Add | MachineBinaryOp::Subtract if zero(right) => {
                                Some(left.as_ref())
                            }
                            MachineBinaryOp::Multiply if zero(left) || one(right) => {
                                Some(left.as_ref())
                            }
                            MachineBinaryOp::Multiply if zero(right) || one(left) => {
                                Some(right.as_ref())
                            }
                            _ => None,
                        };
                        if let Some(base) = identity {
                            pending.push(Work::Machine(base, width));
                            continue;
                        }
                        if *op == MachineBinaryOp::Subtract && left == right {
                            let zero = if *format == MachineIntegerType::Int64 {
                                T::int64_constant(0)
                            } else {
                                T::uint64_constant(0)
                            };
                            values.push(self.intern_typed_machine(&zero, width));
                            continue;
                        }
                    }
                    if let Some(base) = add_sub_cancel_operand(term) {
                        pending.push(Work::Machine(base, width));
                        continue;
                    }

                    let binary = if wide {
                        uint64_binary(term).map(|(op, a, b)| (Binary::UInt64(op), a, b))
                    } else if width == W::Bits32 {
                        // The e-graph reads a 32-bit sign-free operator as
                        // the word operator it computes, at either format:
                        // its operands are of that format, and σ, a node of
                        // its own, relates the two (R0, R-dist).
                        match term {
                            binary_term!(Bits32, Add, a, b) => {
                                Some((Binary::Int32Add, a.as_ref(), b.as_ref()))
                            }
                            binary_term!(UInt32, Divide, a, b) => Some((
                                Binary::Int32(Int32Binary::UnsignedDivide),
                                a.as_ref(),
                                b.as_ref(),
                            )),
                            binary_term!(UInt32, Remainder, a, b) => Some((
                                Binary::Int32(Int32Binary::UnsignedRemainder),
                                a.as_ref(),
                                b.as_ref(),
                            )),
                            binary_term!(Bits32, BitwiseXor, a, b) => Some((
                                Binary::Int32(Int32Binary::BitwiseXor),
                                a.as_ref(),
                                b.as_ref(),
                            )),
                            _ => term
                                .as_binary()
                                .filter(|(op, _, _)| op.is_bitvector32())
                                .map(|(op, a, b)| {
                                    (Binary::Int32(Int32Binary::Other(word_operator(op))), a, b)
                                }),
                        }
                    } else {
                        None
                    };
                    // A conversion into a narrow format: its node, of its
                    // own width, whose 32-bit widening has its operand's
                    // masked word (rule K7').
                    if let T::Cast {
                        spelling: MachineCastSpelling::Generic,
                        value,
                        from: source,
                        to: destination,
                    } = term
                        && width == W::of_machine_type(*destination)
                        && representation::narrow_carrier_mask(*destination).is_some()
                        && source.format().bits() <= 64
                    {
                        pending.push(Work::NarrowCast {
                            source: *source,
                            destination: *destination,
                            inverse: constants::signed_byte_load_operand(term).is_some(),
                        });
                        pending.push(Work::Machine(value, W::of_machine_type(*source)));
                        continue;
                    }
                    if width == W::Bits32 {
                        // A complement reads a word; a conversion reads its
                        // operand at the source's width.
                        let unary = if let crate::kernel::OldMachineTerm::RetainedUnary(unary) =
                            term
                            && unary.parts().0.format().bits() == 32
                        {
                            let value = unary.written_child();
                            Some((Int32Unary::Not, value, false, W::Bits32))
                        } else {
                            constants::word_cast_operand(term).map(
                                |(value, source, destination)| {
                                    (
                                        Int32Unary::Cast(source, destination),
                                        value,
                                        constants::signed_byte_load_operand(term).is_some(),
                                        W::of_machine_type(source),
                                    )
                                },
                            )
                        };
                        if let Some((op, value, inverse, operand_width)) = unary {
                            pending.push(Work::Unary(op, inverse));
                            pending.push(Work::Machine(value, operand_width));
                            continue;
                        }
                    }
                    if let Some((op, a, b)) = binary {
                        if !wide {
                            crate::instrumentation::record_deterministic_work(1);
                        }
                        pending.push(Work::Binary(op));
                        pending.push(Work::Machine(b, width));
                        pending.push(Work::Machine(a, width));
                        continue;
                    }
                    if let Some((op, a, b)) = term.as_binary()
                        && !op.is_float()
                        && width
                            == match op {
                                // A native narrow operator is a head of its
                                // own width.
                                crate::kernel::BitvectorBinaryOp::Machine(format, _)
                                    if format.format().bits() < 32 =>
                                {
                                    W::native(format)
                                }
                                op if op.is_bitvector32() => W::Bits32,
                                _ => W::Bits64,
                            }
                    {
                        let head = self.intern_node(Node::MachineBinary(op, width));
                        pending.push(Work::Call(head, 2));
                        // Wide shifts admit independently promoted counts. Without
                        // a source width, retain the complete count identity rather
                        // than guessing its carrier from the shifted value.
                        if matches!(
                            op,
                            crate::kernel::BitvectorBinaryOp::Machine(
                                MachineIntegerType::Int64
                                    | MachineIntegerType::UInt64
                                    | MachineIntegerType::Int8
                                    | MachineIntegerType::UInt8
                                    | MachineIntegerType::Int16
                                    | MachineIntegerType::UInt16,
                                MachineBinaryOp::ShiftRight
                            ) | crate::kernel::BitvectorBinaryOp::Machine(
                                MachineIntegerType::Int64 | MachineIntegerType::UInt64,
                                MachineBinaryOp::ShiftLeft
                            )
                        ) {
                            pending.push(Work::OpaqueCount(b));
                        } else if matches!(
                            op,
                            crate::kernel::BitvectorBinaryOp::Machine(
                                MachineIntegerType::Int8
                                    | MachineIntegerType::UInt8
                                    | MachineIntegerType::Int16
                                    | MachineIntegerType::UInt16,
                                MachineBinaryOp::ShiftLeft
                            )
                        ) {
                            // A native narrow shift's count is a 32-bit word,
                            // as a 32-bit shift's is (rule N).
                            pending.push(Work::Machine(b, W::Bits32));
                        } else {
                            pending.push(Work::Machine(b, width));
                        }
                        pending.push(Work::Machine(a, width));
                        continue;
                    }
                    if let Some((op, value)) = term.as_unary()
                        && !matches!(op, U::Float32Negate | U::Float64Negate)
                        && width
                            == match op {
                                U::Machine(
                                    crate::kernel::MachineIntegerType::Int32,
                                    crate::kernel::MachineUnaryOp::BitwiseNot,
                                )
                                | cast_op!(UInt32From64) => W::Bits32,
                                U::Cast {
                                    spelling: MachineCastSpelling::Generic,
                                    to: destination,
                                    ..
                                } => W::of_machine_type(destination),
                                U::Machine(format, _) if format.format().bits() < 32 => {
                                    W::native(format)
                                }
                                _ => W::Bits64,
                            }
                    {
                        let source = match op {
                            cast_op!(Int64From32)
                            | cast_op!(UInt64From32)
                            | cast_op!(Int64FromUInt32)
                            | cast_op!(UInt64FromInt32)
                            | U::Machine(
                                crate::kernel::MachineIntegerType::Int32,
                                crate::kernel::MachineUnaryOp::BitwiseNot,
                            ) => W::Bits32,
                            cast_op!(UInt32From64) | cast_op!(UInt64FromInt64) => W::Bits64,
                            U::Machine(format, _) => W::native(format),
                            U::Cast {
                                spelling: MachineCastSpelling::Generic,
                                from: source,
                                ..
                            } => W::of_machine_type(source),
                            U::Float32Negate | U::Float64Negate => unreachable!(),
                        };
                        let head = self.intern_node(Node::MachineUnary(op, width));
                        pending.push(Work::Call(head, 1));
                        pending.push(Work::Machine(value, source));
                        continue;
                    }
                    if let T::IntegerToMachine { value, destination } = term
                        && width == W::of_machine_type(*destination)
                    {
                        if let crate::kernel::IntegerTerm::Machine(source) = value.as_ref()
                            && source.ty() == *destination
                        {
                            // The observation is in this exact type's range by
                            // construction. Other widths or signednesses need
                            // their ordinary range evidence; do not erase them.
                            pending.push(Work::ObservationRoundTrip(*destination));
                            if let Some(root) = source.shared_operand() {
                                values.push(self.intern_shared_machine(root, width));
                            } else {
                                pending.push(Work::Machine(source.value(), width));
                            }
                            continue;
                        }
                        let head = self.intern_node(Node::IntegerToMachine(*destination));
                        pending.push(Work::Call(head, 1));
                        pending.push(Work::Integer(value));
                        continue;
                    }
                    // Rule C1: the cast `b as F`, a head applied to `b`'s
                    // class, linked with it and with the constants 0 and 1.
                    if let T::BoolCast { to, value } = term
                        && let Some(cast) = self.intern_bool_cast(*to, value, width)
                    {
                        values.push(cast);
                        continue;
                    }
                    // A slice application's count is a projection of the
                    // application's identity, so the counts of applications
                    // to equal arguments are equal.
                    if wide && let T::PureApplicationCount(application) = term {
                        values.push(self.pure_application_count(application));
                        continue;
                    }
                    if let T::ClickFunctionApplication { name, arguments } = term {
                        let symbol = SharedPureApplication::intern(format!("click:{name}"), vec![]);
                        let head = self.intern_node(Node::Function(symbol, width, arguments.len()));
                        pending.push(Work::Call(head, arguments.len()));
                        pending.extend(arguments.iter().rev().map(Work::Argument));
                        continue;
                    }
                    // Legacy applications carry no argument sorts. Keep
                    // them opaque instead of guessing a machine width.
                    if width == W::Bits128 {
                        Node::Machine128(MachineAtom::new(
                            crate::kernel::MachineIntegerType::UInt128,
                            term.clone(),
                        ))
                    } else if matches!(width, W::Bits8 | W::Bits16) {
                        // A native narrow value, by its bits: both
                        // signednesses of one width share its classes, as
                        // the 32-bit words do, and a constant is keyed by
                        // its bits at the unsigned format.
                        let canonical = if width == W::Bits8 {
                            crate::kernel::MachineIntegerType::UInt8
                        } else {
                            crate::kernel::MachineIntegerType::UInt16
                        };
                        let atom = match term {
                            literal_word
                                if let Some((
                                    crate::kernel::MachineIntegerType::Int8
                                    | crate::kernel::MachineIntegerType::UInt8
                                    | crate::kernel::MachineIntegerType::Int16
                                    | crate::kernel::MachineIntegerType::UInt16
                                    | crate::kernel::MachineIntegerType::Int128
                                    | crate::kernel::MachineIntegerType::UInt128,
                                    bits,
                                )) = &literal_word.written_literal_bits() =>
                            {
                                T::narrow_constant(canonical, *bits)
                            }
                            _ => term.clone(),
                        };
                        Node::MachineNarrow(MachineAtom::new(canonical, atom))
                    } else if wide {
                        if let Some((point, pointer)) = uint64_read(term) {
                            let address =
                                self.address(pointer.base.clone(), pointer.offset.clone()).0;
                            let numeric = self.read_address(address);
                            let key = point.congruence_read_key();
                            uint64_read_cell = Some((point, pointer));
                            // Values enter through explicit equations, never cell-cache lookups.
                            Node::UInt64Read(key, numeric)
                        } else if let Some(pointer) = term.address_pointer() {
                            values.push(self.numeric_address(pointer));
                            continue;
                        } else {
                            Node::UInt64(MachineAtom::uint64(term.clone()))
                        }
                    } else {
                        let value = term.clone();
                        Node::Int32(MachineAtom::int32(value))
                    }
                }
                Work::Argument(argument) => {
                    match argument {
                        A::Value(value) => pending.push(Work::Value(value)),
                        A::SharedMachine(value) => {
                            let width = match value.ty().format().bits() {
                                8 => W::Bits8,
                                16 => W::Bits16,
                                32 => W::Bits32,
                                64 => W::Bits64,
                                128 => W::Bits128,
                                _ => unreachable!("machine argument width"),
                            };
                            pending.push(Work::Wrap(ArgumentTag::Value(value.ty().program_type())));
                            pending.push(Work::RetainedMachine(value, width));
                        }
                        A::Algebraic(term) => {
                            pending.push(Work::Wrap(ArgumentTag::Algebraic));
                            pending.push(Work::Algebraic(term));
                        }
                        A::Integer(term) => {
                            pending.push(Work::Wrap(ArgumentTag::Integer));
                            pending.push(Work::Integer(term));
                        }
                        A::ArrayRef {
                            point,
                            pointer,
                            element_type,
                        } => {
                            pending.push(Work::Wrap(ArgumentTag::Array(
                                point.as_ref().map(ProgramPoint::congruence_read_key),
                                *element_type,
                            )));
                            pending.push(Work::Value(pointer));
                        }
                    }
                    continue;
                }
                Work::Value(value) => {
                    let value = value.numeric_value();
                    let scalar = match value {
                        // A `Bool` travels as its 8-bit carrier (rule C1),
                        // and an 8- or 16-bit value is a value of its width.
                        ProgramValue::Bool(t) => Some((ProgramType::Bool, t, W::Bits8)),
                        ProgramValue::Int8(t) => Some((ProgramType::Int8, t, W::Bits8)),
                        ProgramValue::UInt8(t) => Some((ProgramType::UInt8, t, W::Bits8)),
                        ProgramValue::Int16(t) => Some((ProgramType::Int16, t, W::Bits16)),
                        ProgramValue::UInt16(t) => Some((ProgramType::UInt16, t, W::Bits16)),
                        ProgramValue::Int32(t) => Some((ProgramType::Int32, t, W::Bits32)),
                        ProgramValue::UInt32(t) => Some((ProgramType::UInt32, t, W::Bits32)),
                        ProgramValue::Int64(t) => Some((ProgramType::Int64, t, W::Bits64)),
                        ProgramValue::UInt64(t) => Some((ProgramType::UInt64, t, W::Bits64)),
                        ProgramValue::Int128(t) => Some((ProgramType::Int128, t, W::Bits128)),
                        ProgramValue::UInt128(t) => Some((ProgramType::UInt128, t, W::Bits128)),
                        _ => None,
                    };
                    if let Some((ty, term, width)) = scalar {
                        pending.push(Work::Wrap(ArgumentTag::Value(ty)));
                        pending.push(Work::Machine(term, width));
                        continue;
                    }
                    if let ProgramValue::Pointer(pointer) = value {
                        let address = self.numeric_address(pointer.address());
                        // Address, allocation origin and selected bounds are
                        // distinct congruence operands. Only a complete value
                        // equality merges the latter two domains.
                        let root = self.provenance_node(pointer.provenance());
                        let bounds = self.bounds_node(pointer);
                        // A wide pointer's element count is one more
                        // operand, so equal counts are congruent; the head
                        // holds the thin remainder.
                        let count =
                            pointer
                                .shared()
                                .element_count_operand()
                                .map(|view| match view {
                                    crate::kernel::MachineOperandView::Shared(root) => self
                                        .intern_shared_machine(
                                            root,
                                            crate::kernel::CarrierWidth::Bits64,
                                        ),
                                    crate::kernel::MachineOperandView::Old(count) => {
                                        self.intern_uint64(count)
                                    }
                                });
                        let metadata = pointer
                            .as_ptr()
                            .with_address(crate::kernel::Address::null())
                            .with_provenance(crate::kernel::Address::null())
                            .with_root_bounds();
                        let head = self.opaque_argument(&A::Value(ProgramValue::Pointer(metadata)));
                        let node = self.intern_node(Node::Apply(head, root));
                        let node = self.intern_node(Node::Apply(node, bounds));
                        let mut node = self.intern_node(Node::Apply(node, address));
                        if let Some(count) = count {
                            node = self.intern_node(Node::Apply(node, count));
                        }
                        self.retain_pointer_value(node, pointer.clone());
                        values.push(node);
                        continue;
                    } else {
                        values.push(self.opaque_argument(&A::Value(value.clone())));
                        continue;
                    }
                }
                Work::Wrap(tag) => {
                    let value = values.pop().expect("argument value");
                    let tag = self.intern_node(Node::ArgumentTag(tag));
                    Node::Apply(tag, value)
                }
                Work::ObservationRoundTrip(format) => {
                    let operand = values.pop().expect("observed machine operand");
                    values.push(self.intern_observation_round_trip(format, operand));
                    continue;
                }
                Work::Call(mut head, count) => {
                    let constructor = self.constructor_heads.contains_key(&head);
                    for argument in values.split_off(values.len() - count) {
                        head = self.intern_node(Node::Apply(head, argument));
                    }
                    if constructor {
                        self.retain_constructor_application(head);
                    }
                    values.push(head);
                    continue;
                }
                Work::Unary(op, inverse) => {
                    let value = values.pop().expect("unary operand");
                    let node = self.intern_node(Node::Int32Unary(op, value));
                    if inverse {
                        self.register_byte_inverse(node, value);
                    }
                    values.push(node);
                    continue;
                }
                Work::NarrowCast {
                    source,
                    destination,
                    inverse,
                } => {
                    let value = values.pop().expect("cast operand");
                    let node = self.narrow_cast_node(source, destination, value, inverse);
                    values.push(node);
                    continue;
                }
                Work::Binary(op) => {
                    let b = values.pop().expect("right operand");
                    let a = values.pop().expect("left operand");
                    match op {
                        Binary::Int32Add => Node::Int32Add(a, b),
                        Binary::Int32(op) => Node::Int32Binary(op, a, b),
                        Binary::UInt64(op) => Node::UInt64Binary(op, a, b),
                    }
                }
            };
            let id = self.intern_node(node);
            if let Some(term) = scalar_source {
                self.register_scalar_witness(term, id);
            }
            if let Some((point, pointer)) = uint64_read_cell {
                self.enqueue_call_kept_uint64_read(id, point, pointer);
            }
            values.push(id);
        }
        values.pop().expect("machine term")
    }

    /// The class of `Cast(source -> destination, v)` into an 8- or 16-bit
    /// format, given the class `value` of its operand `v`: the cast node,
    /// as every other conversion is interned (`Int32Unary::Cast` over a
    /// source of at most 32 bits, the applied `MachineUnary` over a 64-bit
    /// one), joined with the class of its word under rule K7
    /// (`representation::narrow_cast_word`): `w & m`, or `((w & m) ^ s) - s`
    /// for a signed destination, with `w` the operand's word or low word.
    ///
    /// The word is built from the operand's class, not from its term, so
    /// this adds at most five nodes and one merge whatever the operand's
    /// size, and a nested narrow cast is interned once. Its nodes are the
    /// ones the constructors' spelling of the word interns
    /// (`OldMachineTerm::bitwise_and`, `bitwise_xor`, `subtract`), so the
    /// written `x & 255u32` meets the cast's class.
    pub(super) fn narrow_cast_node(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        inverse: bool,
    ) -> u64 {
        let (node, unions) = self.narrow_cast_with_word(source, destination, value, inverse);
        self.close(unions.to_vec());
        node
    }

    /// [`Self::narrow_cast_node`] with its rule-K7 union queued on `pending`
    /// instead of closed, for a caller that is closing already.
    pub(super) fn narrow_cast_parts(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        pending: &mut PendingUnions,
    ) -> u64 {
        let (node, unions) = self.narrow_cast_with_word(source, destination, value, false);
        for union in unions {
            pending.push(union);
        }
        node
    }

    fn narrow_cast_constant(&mut self, bits: u32) -> u64 {
        if let Some(&id) = self.narrow_cast_constants.get(&bits) {
            return id;
        }
        let literal = crate::kernel::KernelTerm::int32_literal(bits);
        let id = self.intern_shared_machine(&literal, W::Bits32);
        self.narrow_cast_constants.insert(bits, id);
        id
    }

    /// The narrow cast node, and the union of its 32-bit widening at its
    /// word's format with its rule-K7' word, not yet joined. The cast is a
    /// value of its own width, so the word joins its widening, never the
    /// node itself.
    fn narrow_cast_with_word(
        &mut self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        value: u64,
        inverse: bool,
    ) -> (u64, [(u64, u64); 1]) {
        use crate::kernel::BitvectorBinaryOp as B;
        crate::instrumentation::record_deterministic_work(1);
        let (mask, sign) = representation::narrow_carrier_mask(destination)
            .expect("a narrow destination has a carrier mask");
        let (node, word, word_format) = if source.format().bits() <= 32 {
            let node = self.intern_node(Node::Int32Unary(
                Int32Unary::Cast(source, destination),
                value,
            ));
            if inverse {
                self.register_byte_inverse(node, value);
            }
            // A narrow operand's word is its 32-bit widening: its `uint32`
            // widening where the graph has that one and not the `int32`
            // one, so a chain of `uint32` widenings adds no second widening
            // for the sibling relation to join through σ; its `int32`
            // widening otherwise.
            let (word, word_format) = if source.format().bits() < 32 {
                let widening = |to| Node::Int32Unary(Int32Unary::Cast(source, to), value);
                match (
                    self.nodes.get(&widening(MachineIntegerType::Int32)),
                    self.nodes
                        .get(&widening(MachineIntegerType::UInt32))
                        .copied(),
                ) {
                    (None, Some(unsigned)) => (unsigned, MachineIntegerType::UInt32),
                    _ => (
                        self.intern_node(widening(MachineIntegerType::Int32)),
                        MachineIntegerType::Int32,
                    ),
                }
            } else {
                (value, source)
            };
            (node, word, word_format)
        } else {
            let head = self.intern_node(Node::MachineUnary(
                U::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                },
                W::Bits32,
            ));
            let node = self.intern_node(Node::Apply(head, value));
            let low = self.intern_node(Node::MachineUnary(
                U::legacy_cast(MachineCastSpelling::UInt32From64),
                W::Bits32,
            ));
            (
                node,
                self.intern_node(Node::Apply(low, value)),
                MachineIntegerType::UInt32,
            )
        };
        let mask = self.narrow_cast_constant(mask);
        let mut carrier = self.intern_node(Node::Int32Binary(
            Int32Binary::Other(B::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::BitwiseAnd,
            )),
            word,
            mask,
        ));
        if let Some(sign) = sign {
            // `bitwise_xor` orders a constant before the masked word.
            let sign = self.narrow_cast_constant(sign);
            let flipped =
                self.intern_node(Node::Int32Binary(Int32Binary::BitwiseXor, sign, carrier));
            carrier = self.intern_node(Node::Int32Binary(
                Int32Binary::Other(B::Machine(
                    crate::kernel::MachineIntegerType::Int32,
                    crate::kernel::MachineBinaryOp::Subtract,
                )),
                flipped,
                sign,
            ));
        }
        // The word is a value of `word_format`: the operand's own 32-bit
        // format, a narrow operand's widening's, or `uint32` for a 64-bit
        // operand's low word. The cast's widening at that format is the
        // masked word. The other widening is interned only where a term
        // names it; it is then σ of this one (the sibling relation,
        // `machine_relations`), so its word is σ of the masked word.
        let widening = self.intern_node(Node::Int32Unary(
            Int32Unary::Cast(destination, word_format),
            node,
        ));
        (node, [(widening, carrier)])
    }

    fn algebraic_type_token(&mut self, ty: &crate::kernel::AlgebraicType) -> SharedPureApplication {
        use crate::kernel::AlgebraicValueType as V;
        enum Work<'a> {
            Type(&'a V),
            Call(u64, usize),
        }
        let head = self.intern_node(Node::TypeName(
            ty.rigid,
            ty.name.clone(),
            ty.arguments.len(),
        ));
        let mut pending = vec![Work::Call(head, ty.arguments.len())];
        pending.extend(ty.arguments.iter().rev().map(Work::Type));
        let mut values = Vec::new();
        while let Some(work) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let node = match work {
                Work::Type(V::Program(ty)) => Node::TypeC(*ty),
                Work::Type(V::ObjectPointer(ty, class)) => {
                    Node::TypeObjectPointer(*ty, class.clone())
                }
                Work::Type(V::Integer) => Node::TypeInteger,
                Work::Type(V::Parameter(name)) => Node::TypeName(true, name.clone(), 0),
                Work::Type(V::Algebraic { name, arguments }) => {
                    let head =
                        self.intern_node(Node::TypeName(false, name.clone(), arguments.len()));
                    pending.push(Work::Call(head, arguments.len()));
                    pending.extend(arguments.iter().rev().map(Work::Type));
                    continue;
                }
                Work::Call(mut head, count) => {
                    for argument in values.split_off(values.len() - count) {
                        head = self.intern_node(Node::Apply(head, argument));
                    }
                    values.push(head);
                    continue;
                }
            };
            values.push(self.intern_node(node));
        }
        let nominal = values.pop().expect("nominal type");
        let key = (ty.variants.as_ptr() as usize, nominal);
        if let Some((_, token)) = self.algebraic_types.get(&key) {
            return token.clone();
        }
        // Intern the full resolved root schema once per schema allocation and
        // nominal instantiation. Independently resolved equal types share a
        // token; identically named but different schemas do not.
        let token = SharedPureApplication::intern(
            "equality:algebraic-type".into(),
            vec![A::algebraic(crate::kernel::AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: crate::kernel::AlgebraicTermNode::Variable(Variable(0)),
            })],
        );
        self.algebraic_types
            .insert(key, (ty.variants.clone(), token.clone()));
        token
    }

    pub(super) fn algebraic_nodes(
        &mut self,
        a: &crate::kernel::AlgebraicTerm,
        b: &crate::kernel::AlgebraicTerm,
    ) -> Option<(u64, u64)> {
        if self.algebraic_type_token(&a.algebraic_type)
            != self.algebraic_type_token(&b.algebraic_type)
        {
            return None;
        }
        let a = self.intern_algebraic(a);
        let b = self.intern_algebraic(b);
        self.register_pending_loads();
        Some((a, b))
    }

    pub(in crate::kernel::equality_graph) fn are_algebraic_equal(
        &mut self,
        a: &crate::kernel::AlgebraicTerm,
        b: &crate::kernel::AlgebraicTerm,
    ) -> bool {
        self.algebraic_nodes(a, b)
            .is_some_and(|(a, b)| self.root(a) == self.root(b))
    }

    pub(in crate::kernel::equality_graph) fn add_algebraic_equality(
        &mut self,
        a: &crate::kernel::AlgebraicTerm,
        b: &crate::kernel::AlgebraicTerm,
    ) -> bool {
        let Some((left, right)) = self.algebraic_nodes(a, b) else {
            return false;
        };
        let changed = self.close(vec![(left, right)]);
        for (node, term) in [(left, a), (right, b)] {
            if matches!(
                term.node,
                crate::kernel::AlgebraicTermNode::Constructor { .. }
            ) {
                let root = self.root(node);
                if !self.algebraic_constructors.contains_key(&root) {
                    self.algebraic_constructors
                        .insert(root, Arc::new(term.clone()));
                }
            }
        }
        changed
    }

    pub(in crate::kernel::equality_graph) fn known_algebraic_constructor(
        &mut self,
        model: &crate::kernel::AlgebraicTerm,
    ) -> Option<crate::kernel::AlgebraicTerm> {
        let node = self.intern_algebraic(model);
        self.register_pending_loads();
        self.algebraic_constructors
            .get(&self.root(node))
            .map(|constructor| constructor.as_ref().clone())
    }

    pub(in crate::kernel::equality_graph) fn add_pointer_equality(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
    ) -> bool {
        let roots = (
            self.provenance_node(a.provenance()),
            self.provenance_node(b.provenance()),
        );
        let bounds = (self.bounds_node(a), self.bounds_node(b));
        let counts = self.count_nodes(a, b);
        let a = self.intern_expression(
            None,
            None,
            None,
            Some(&ProgramValue::Pointer(a.clone())),
            None,
        );
        let b = self.intern_expression(
            None,
            None,
            None,
            Some(&ProgramValue::Pointer(b.clone())),
            None,
        );
        self.register_pending_loads();
        let mut pending = vec![roots, bounds];
        pending.extend(counts);
        pending.push((a, b));
        self.close(pending)
    }

    /// The element-count pair of two equal wide pointers. A thin pair has
    /// none; a thin and a wide pointer are never equal values.
    fn count_nodes(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
    ) -> Option<(u64, u64)> {
        let counts = [
            a.shared().element_count_operand()?,
            b.shared().element_count_operand()?,
        ];
        let [left, right] = self.machine_classes(W::Bits64, counts);
        Some((left, right))
    }

    pub(in crate::kernel::equality_graph) fn merge_pointer_read_domains(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        if self.read_domains.equal(a, b) {
            return false;
        }
        let left = self.read_domains.representative(a);
        let right = self.read_domains.representative(b);
        self.read_domains.insert(a, b, |a, _| a.clone());
        let joined = self.read_domains.representative(a);
        // A source registration need not manufacture congruence applications.
        // Merge just the domain nodes that selected consumers already named;
        // later consumers select the retained domain representative directly.
        let mut pending = Vec::new();
        for nodes in [
            &mut self.read_provenance_nodes,
            &mut self.bounds_origin_nodes,
        ] {
            let a = nodes.get(&left).copied();
            let b = nodes.get(&right).copied();
            nodes.remove(&left);
            nodes.remove(&right);
            if let Some(node) = a.or(b) {
                nodes.insert(joined.clone(), node);
            }
            if let (Some(a), Some(b)) = (a, b) {
                pending.push((a, b));
            }
        }
        self.close(pending);
        true
    }

    pub(in crate::kernel::equality_graph) fn merge_provenance(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        let a = self.provenance_node(a);
        let b = self.provenance_node(b);
        self.close(vec![(a, b)])
    }

    pub(in crate::kernel::equality_graph) fn provenance_equal(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        let a = self.provenance_node(a);
        let b = self.provenance_node(b);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    pub(in crate::kernel::equality_graph) fn pointer_values_equal(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
    ) -> bool {
        let a = self.intern_expression(
            None,
            None,
            None,
            Some(&ProgramValue::Pointer(a.clone())),
            None,
        );
        let b = self.intern_expression(
            None,
            None,
            None,
            Some(&ProgramValue::Pointer(b.clone())),
            None,
        );
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    /// Join the components of two complete pointer values already known
    /// equal: their provenance and bounds here, and their addresses in the
    /// block layer, as `EqualityGraph::add_pointer_equality` does for a
    /// stated equality.
    pub(super) fn join_pointer_components(
        &mut self,
        a: &crate::kernel::Pointer,
        b: &crate::kernel::Pointer,
        pending: &mut PendingUnions,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        let roots = (
            self.provenance_node(a.provenance()),
            self.provenance_node(b.provenance()),
        );
        let bounds = (self.bounds_node(a), self.bounds_node(b));
        pending.push(roots);
        pending.push(bounds);
        if let Some(counts) = self.count_nodes(a, b) {
            pending.push(counts);
        }
        self.pointer_address_merges
            .push_back((a.address().clone(), b.address().clone()));
    }

    pub(super) fn retain_pointer_value(&mut self, node: u64, value: crate::kernel::Pointer) {
        let root = self.root(node);
        let value = self
            .pointer_values
            .get(&root)
            .map_or(value.clone(), |previous| {
                crate::kernel::pointer_provenance::prefer_pointer(previous, &value)
            });
        self.pointer_values.insert(root, value);
    }

    pub(in crate::kernel::equality_graph) fn pointer_value_representative(
        &mut self,
        value: &crate::kernel::Pointer,
    ) -> crate::kernel::Pointer {
        let node = self.intern_expression(
            None,
            None,
            None,
            Some(&ProgramValue::Pointer(value.clone())),
            None,
        );
        self.register_pending_loads();
        // Return an actual retained value from the class. Bounds learned
        // through a separate bounds class are checker knowledge, exposed by
        // opaque_pointer_domain, never metadata synthesized onto this value.
        self.pointer_values
            .get(&self.root(node))
            .unwrap_or(value)
            .clone()
    }

    fn bounds_node(&mut self, value: &crate::kernel::Pointer) -> u64 {
        let node = if let Some(bounds) = value.bounds() {
            let head = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerSubobjectBounds));
            let width = self.intern_int32(bounds.width());
            let head = self.intern_node(Node::Apply(head, width));
            let start = self
                .address(bounds.start().base.clone(), bounds.start().offset.clone())
                .0;
            self.intern_node(Node::Apply(head, start))
        } else if value.bounds_are_known() {
            self.intern_node(Node::ArgumentTag(ArgumentTag::PointerRootBounds))
        } else {
            self.bounds_owner_node(value.bounds_owner().unwrap_or(value.provenance()))
        };
        let root = self.root(node);
        let witness = self
            .bounds_values
            .get(&root)
            .map_or(value.clone(), |previous| {
                crate::kernel::pointer_provenance::prefer_pointer(previous, value)
            });
        self.bounds_values.insert(root, witness);
        node
    }

    fn bounds_owner_node(&mut self, origin: &crate::kernel::Address) -> u64 {
        let node = self.bounds_owner_node_without_calls(origin);
        self.retain_pointer_call_component(origin, node, ArgumentTag::PointerCallBounds);
        node
    }

    fn bounds_owner_node_without_calls(&mut self, origin: &crate::kernel::Address) -> u64 {
        let origin = self.read_domains.representative(origin);
        if let Some(node) = self.bounds_origin_nodes.get(&origin) {
            return *node;
        }
        if let Some(read) = origin.as_loaded_value() {
            let key = pointer_domain_read_key(&read);
            let cell = self
                .address(
                    read.defining_address.base.clone(),
                    read.defining_address.offset.clone(),
                )
                .0;
            let head = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerBoundsRead(key)));
            let node = self.intern_node(Node::Apply(head, cell));
            self.bounds_origin_nodes.insert(origin, node);
            return node;
        }
        let node = self.intern_node(Node::OpaqueArgument(SharedPureApplication::intern(
            "<pointer-bounds-origin>".into(),
            vec![A::Value(ProgramValue::Pointer(
                crate::kernel::Pointer::new(origin.clone(), ProgramType::VoidPointer),
            ))],
        )));
        self.bounds_origin_nodes.insert(origin, node);
        node
    }

    /// Read an admitted domain witness. All node creation, read registration
    /// and witness maintenance belongs to producers, never this query.
    pub(in crate::kernel::equality_graph) fn opaque_pointer_domain(
        &self,
        origin: &crate::kernel::Address,
    ) -> crate::kernel::assumptions::PointerDomain {
        use crate::kernel::assumptions::PointerDomain;
        crate::instrumentation::record_deterministic_work(1);
        let origin = self.read_domains.representative(origin);
        let Some(node) = self.bounds_origin_nodes.get(&origin) else {
            return PointerDomain::Unknown;
        };
        let Some(witness) = self.bounds_values.get(&self.root(*node)) else {
            return PointerDomain::Unknown;
        };
        PointerDomain::intrinsic(witness)
    }

    /// Only a complete pointer-value equality can connect an opaque bounds
    /// to the root-bounds tag. Numeric address equality cannot do so.
    #[cfg(test)]
    pub(in crate::kernel::equality_graph) fn bounds_owner_is_root(
        &mut self,
        origin: &crate::kernel::Address,
    ) -> bool {
        let bounds = self.bounds_owner_node(origin);
        let root = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerRootBounds));
        self.register_pending_loads();
        self.root(bounds) == self.root(root)
    }

    pub(in crate::kernel::equality_graph) fn bounds_owners_equal(
        &mut self,
        a: &crate::kernel::Address,
        b: &crate::kernel::Address,
    ) -> bool {
        let a = self.bounds_owner_node(a);
        let b = self.bounds_owner_node(b);
        self.register_pending_loads();
        self.root(a) == self.root(b)
    }

    fn provenance_node(&mut self, origin: &crate::kernel::Address) -> u64 {
        let node = self.provenance_node_without_calls(origin);
        self.retain_pointer_call_component(origin, node, ArgumentTag::PointerCallProvenance);
        node
    }

    /// Complete result domains depend on complete arguments. Their parallel
    /// function head never joins raw output-address equations. Queue the one
    /// selected identity definition so nested calls stay iterative.
    fn retain_pointer_call_component(
        &mut self,
        origin: &crate::kernel::Address,
        component: u64,
        tag: ArgumentTag,
    ) {
        let AddressBase::PureFunctionApplication(application) = &origin.base else {
            return;
        };
        // This internal constructor names numeric coordinates only. Equal
        // words cannot identify the provenance or bounds of their casts.
        if application.integer_address_bits().is_some() {
            return;
        }
        if !matches!(origin.offset.view(), OffsetView::Constant(0)) {
            return;
        }
        let identity = self.pointer_call_identity(application);
        let head = self.intern_node(Node::ArgumentTag(tag));
        let projected = self.intern_node(Node::Apply(head, identity));
        self.close_with_affine_definition(vec![(component, projected)], true);
    }

    /// The identity node of a pointer- or slice-valued application, keyed by
    /// the application. Its first interning queues its definition from the
    /// argument classes, so applications to equal arguments share it.
    fn pointer_call_identity(&mut self, application: &SharedPureApplication) -> u64 {
        let key = Node::PointerFunctionIdentity(application.clone());
        let new = !self.nodes.contains_key(&key);
        let identity = self.intern_node(key);
        if new {
            self.pending_pointer_identities
                .push((identity, application.clone()));
        }
        identity
    }

    /// The class of `f(x).len()`, the element count of the slice a
    /// slice-valued pure application returns (`design/rust-slice-values.md`,
    /// step 2b-iii-b-ii): a projection of the application's identity beside
    /// its provenance and bounds. One key lookup; the identity's definition
    /// from the argument classes is queued once.
    pub(super) fn pure_application_count(&mut self, application: &SharedPureApplication) -> u64 {
        let identity = self.pointer_call_identity(application);
        let head = self.intern_node(Node::ArgumentTag(ArgumentTag::PointerCallCount));
        self.intern_node(Node::Apply(head, identity))
    }

    fn provenance_node_without_calls(&mut self, origin: &crate::kernel::Address) -> u64 {
        // Congruence here uses the cell a complete pointer was read from.
        // Equality of the loaded pointer's numeric address never merges this
        // node with a different value origin.
        let origin = self.read_domains.representative(origin);
        if let Some(node) = self.read_provenance_nodes.get(&origin) {
            return *node;
        }
        if let Some(read) = origin.as_loaded_value() {
            let key = pointer_domain_read_key(&read);
            let cell = self
                .address(
                    read.defining_address.base.clone(),
                    read.defining_address.offset.clone(),
                )
                .0;
            let head = self.intern_node(Node::ArgumentTag(ArgumentTag::ProvenanceRead(key)));
            let node = self.intern_node(Node::Apply(head, cell));
            self.read_provenance_nodes.insert(origin, node);
            return node;
        }
        self.opaque_argument(&A::Value(ProgramValue::Pointer(
            crate::kernel::Pointer::new(origin.clone(), ProgramType::VoidPointer),
        )))
    }

    fn opaque_argument(&mut self, argument: &A) -> u64 {
        if let A::Value(ProgramValue::UInt64(term)) = argument {
            return self.intern_node(Node::OpaqueMachineCount(MachineAtom::uint64(term.clone())));
        }
        // Map comparisons use stable IDs, not full algebraic values/states.
        self.intern_node(Node::OpaqueArgument(SharedPureApplication::intern(
            String::new(),
            vec![argument.clone()],
        )))
    }

    fn machine_comparison_kind(
        format: MachineIntegerType,
        relation: CompareRelation,
    ) -> Option<ConditionKind> {
        use CompareRelation::*;
        use ConditionKind::*;
        use MachineIntegerType::*;
        Some(match (format, relation) {
            (Int8 | UInt8 | Int16 | UInt16 | Int32 | UInt32, Equal) => Int32Eq,
            (Int32, LessThan) => Int32Lt,
            (Int32, LessEqual) => Int32Le,
            (Int32, GreaterThan) => Int32Gt,
            (Int32, GreaterEqual) => Int32Ge,
            (UInt32, LessThan) => UInt32Lt,
            (UInt32, LessEqual) => UInt32Le,
            (UInt32, GreaterThan) => UInt32Gt,
            (UInt32, GreaterEqual) => UInt32Ge,
            (Int64, Equal) => UInt64Eq,
            (Int64, LessThan) => Int64Lt,
            (Int64, LessEqual) => Int64Le,
            (Int64, GreaterThan) => Int64Gt,
            (Int64, GreaterEqual) => Int64Ge,
            (UInt64, LessThan) => UInt64Lt,
            (UInt64, LessEqual) => UInt64Le,
            (UInt64, GreaterThan) => UInt64Gt,
            (UInt64, GreaterEqual) => UInt64Ge,
            _ => return None,
        })
    }

    fn machine_comparison_width(
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> W {
        if relation == CompareRelation::Equal && format.format().bits() == 32 {
            match left.root_width().or_else(|| right.root_width()) {
                Some(width @ (W::Bits8 | W::Bits16)) => width,
                _ => W::Bits32,
            }
        } else {
            W::of_machine_type(format)
        }
    }

    pub(in crate::kernel::equality_graph) fn machine_comparison_node(
        &mut self,
        format: MachineIntegerType,
        relation: CompareRelation,
        [left, right]: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> Option<u64> {
        let kind = Self::machine_comparison_kind(format, relation)?;
        // Equality of a native narrow value uses its own carrier even when
        // written with the 32-bit equality constructor.
        let width = Self::machine_comparison_width(format, relation, [left, right]);
        let mut operand = |view| match view {
            crate::kernel::MachineOperandView::Shared(term) => {
                self.intern_shared_machine(term, width)
            }
            crate::kernel::MachineOperandView::Old(term) => self.intern_typed_machine(term, width),
        };
        let (left, right) = (operand(left), operand(right));
        Some(self.intern_node(Node::Condition(kind, left, right)))
    }

    fn integer_comparison_kind(operator: IntegerComparisonOperator) -> ConditionKind {
        use IntegerComparisonOperator as Op;
        match operator {
            Op::Equal => ConditionKind::IntegerEq,
            Op::NotEqual => ConditionKind::IntegerNe,
            Op::LessThan => ConditionKind::IntegerLt,
            Op::LessEqual => ConditionKind::IntegerLe,
            Op::GreaterThan => ConditionKind::IntegerGt,
            Op::GreaterEqual => ConditionKind::IntegerGe,
        }
    }

    fn integer_comparison_node(
        &mut self,
        operator: IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
    ) -> u64 {
        let [left, right] = operands.map(|term| self.intern_integer(term));
        self.intern_node(Node::Condition(
            Self::integer_comparison_kind(operator),
            left,
            right,
        ))
    }

    pub(in crate::kernel::equality_graph) fn admit_integer_comparison(
        &mut self,
        op: IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
        value: bool,
    ) {
        let node = self.integer_comparison_node(op, operands);
        self.admit_bool_node(node, Some(Self::integer_comparison_kind(op)), value);
    }

    pub(in crate::kernel::equality_graph) fn may_know_integer_comparison(
        &self,
        op: IntegerComparisonOperator,
        value: bool,
    ) -> bool {
        self.may_know_kind(Self::integer_comparison_kind(op), value)
    }

    pub(in crate::kernel::equality_graph) fn knows_integer_comparison(
        &mut self,
        op: IntegerComparisonOperator,
        operands: [&SharedIntegerTerm; 2],
        value: bool,
    ) -> bool {
        let node = self.integer_comparison_node(op, operands);
        self.knows_condition_node(node, value, None)
    }

    pub(in crate::kernel::equality_graph) fn written_equality_node(
        &mut self,
        condition: &C,
    ) -> Option<u64> {
        if let Some(node) =
            condition.with_written_pointer_equality(|pair| self.pointer_equation_node(pair))
        {
            return Some(node);
        }
        self.algebraic_condition_node(condition.operand_view().written_algebraic_equality()?)
    }

    fn algebraic_condition_node(
        &mut self,
        [a, b]: [&crate::kernel::AlgebraicTerm; 2],
    ) -> Option<u64> {
        let (left, right) = self.algebraic_nodes(a, b)?;
        Some(self.intern_node(Node::Condition(ConditionKind::AlgebraicEq, left, right)))
    }

    pub(in crate::kernel::equality_graph) fn may_know_algebraic_disequality(&self) -> bool {
        self.may_know_kind(ConditionKind::AlgebraicEq, false)
    }

    pub(in crate::kernel::equality_graph) fn knows_algebraic_disequality(
        &mut self,
        operands: [&crate::kernel::AlgebraicTerm; 2],
    ) -> bool {
        self.algebraic_condition_node(operands)
            .is_some_and(|node| self.knows_condition_node(node, false, None))
    }

    pub(in crate::kernel::equality_graph) fn admit_algebraic_disequality(
        &mut self,
        operands: [&crate::kernel::AlgebraicTerm; 2],
    ) -> bool {
        let Some(node) = self.algebraic_condition_node(operands) else {
            return false;
        };
        self.condition_kinds = self
            .condition_kinds
            .with_value((ConditionKind::AlgebraicEq, false));
        self.register_pending_loads();
        self.retain_condition_truth(node, 2);
        true
    }

    fn machine_predicate_node(
        &mut self,
        operator: crate::kernel::BitvectorComparisonOp,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> Option<u64> {
        use crate::kernel::BitvectorComparisonOp;
        match operator {
            BitvectorComparisonOp::Compare(format, relation) => {
                self.machine_comparison_node(format, relation, operands)
            }
            BitvectorComparisonOp::Overflows(MachineIntegerType::Int32, OverflowOperation::Add) => {
                Some(self.int32_add_overflow_node(operands))
            }
            _ => None,
        }
    }
    fn pointer_equation_node(&mut self, pair: WrittenPointerEquality<'_>) -> u64 {
        use ConditionKind::*;
        let (kind, left, right) = match pair {
            WrittenPointerEquality::Pointer([a, b]) => (
                PointerEq,
                self.intern_expression(
                    None,
                    None,
                    None,
                    Some(&ProgramValue::Pointer(a.clone())),
                    None,
                ),
                self.intern_expression(
                    None,
                    None,
                    None,
                    Some(&ProgramValue::Pointer(b.clone())),
                    None,
                ),
            ),
            WrittenPointerEquality::Address([a, b]) => (
                AddressEq,
                self.address(a.base.clone(), a.offset.clone()).0,
                self.address(b.base.clone(), b.offset.clone()).0,
            ),
            WrittenPointerEquality::Offset([a, b]) => (OffsetEq, self.intern(a), self.intern(b)),
        };
        let node = self.intern_node(Node::Condition(kind, left, right));
        if let WrittenPointerEquality::Address([a, b]) = pair
            && a.base == b.base
        {
            // These are two views of the same predicate, not a new premise.
            // Retaining both avoids reconstructing a cancelled base from an
            // arbitrary representative after later pointer aliases merge.
            let a = self.intern(&a.offset);
            let b = self.intern(&b.offset);
            let offsets = self.intern_node(Node::Condition(OffsetEq, a, b));
            self.close(vec![(node, offsets)]);
        }
        node
    }

    fn written_equality_kind(condition: &C) -> Option<ConditionKind> {
        Some(match condition.pointer_equality()? {
            crate::kernel::PointerEquality::Address(_) => ConditionKind::AddressEq,
            crate::kernel::PointerEquality::Pointer(_) => ConditionKind::PointerEq,
            crate::kernel::PointerEquality::Offset(_) => ConditionKind::OffsetEq,
        })
    }

    pub(super) fn intern_bool_cast(
        &mut self,
        destination: MachineIntegerType,
        guard: &C,
        width: W,
    ) -> Option<u64> {
        if width != W::of_machine_type(destination) {
            return None;
        }
        let condition = self.stored_bool_node(guard)?;
        let head = self.intern_node(Node::BoolCast(destination));
        let cast = self.intern_node(Node::Apply(head, condition));
        if width != W::Bits128 {
            let mut constant = |value: u32| {
                let word = match width {
                    W::Bits64 if destination.format().is_signed() => {
                        T::int64_constant(i64::from(value))
                    }
                    W::Bits64 => T::uint64_constant(u64::from(value)),
                    W::Bits8 | W::Bits16 => T::narrow_constant(destination, u128::from(value)),
                    _ => T::constant(value),
                };
                self.intern_typed_machine(&word, width)
            };
            let zero = constant(0);
            let one = constant(1);
            self.link_bool_cast(cast, condition, zero, one);
        }
        Some(cast)
    }

    fn stored_bool_node(&mut self, value: &C) -> Option<u64> {
        if let Some(application) = value
            .root()
            .and_then(|root| root.boolean_call_application())
        {
            return Some(self.intern_bool_call(&application));
        }
        self.bool_operand_node(value.producer_view())
    }

    fn bool_operand_node(&mut self, operand: crate::kernel::BooleanOperandView<'_>) -> Option<u64> {
        use crate::kernel::BooleanOperandView;
        if let BooleanOperandView::Shared(root) = operand
            && (operand.conditional().is_some() || operand.equality().is_some())
        {
            let graph = std::cell::RefCell::new(self);
            return root
                .map_boolean_with_connectives_cached(
                    |term| {
                        graph
                            .borrow()
                            .shared_boolean_classes
                            .get(&term.id())
                            .map(|(_, node)| *node)
                    },
                    |leaf| {
                        graph
                            .borrow_mut()
                            .bool_atom_node(BooleanOperandView::Shared(leaf))
                            .ok_or(())
                    },
                    |term, children| {
                        let mut graph = graph.borrow_mut();
                        let node = match children {
                            [guard, yes, no] => {
                                let mut node = graph.intern_node(Node::BoolIf);
                                for &child in [guard, yes, no] {
                                    node = graph.intern_node(Node::Apply(node, child));
                                }
                                node
                            }
                            &[left, right] => graph.intern_node(Node::Condition(
                                ConditionKind::BoolEq,
                                left,
                                right,
                            )),
                            _ => unreachable!("Boolean connective arity"),
                        };
                        graph
                            .shared_boolean_classes
                            .insert(term.id(), (term.clone(), node));
                        Ok(node)
                    },
                )
                .ok();
        }
        self.bool_atom_node(operand)
    }

    fn bool_atom_node(&mut self, operand: crate::kernel::BooleanOperandView<'_>) -> Option<u64> {
        if let Some(value) = operand.constant() {
            let node = self.intern_node(Node::BoolConstant(value));
            self.retain_condition_truth(node, if value { 1 } else { 2 });
            return Some(node);
        }
        if let Some(variable) = operand.variable() {
            let fresh = !self.nodes.contains_key(&Node::BoolVariable(*variable));
            let node = self.intern_node(Node::BoolVariable(*variable));
            if fresh && let Some(truth) = self.bool_binder_truth.get(variable).copied() {
                self.retain_condition_truth(node, truth);
            }
            return Some(node);
        }
        if let Some(call) = operand.written_call() {
            return Some(self.intern_bool_call(&call));
        }
        if let crate::kernel::BooleanOperandView::Shared(root) = operand
            && let Some((op, operands)) = integer_comparison_field(root)
        {
            return Some(self.integer_comparison_node(op, operands.each_ref()));
        }
        if let Some((operator, operands)) = operand.machine_predicate() {
            return super::super::with_graph_machine_operands(operands, |operands| {
                self.machine_predicate_node(operator, operands)
            });
        }
        if let Some(operands) = operand.written_algebraic_equality() {
            return self.algebraic_condition_node(operands);
        }
        if operand.float_predicate().is_some() {
            return None;
        }
        Some(
            operand
                .pointer_equality()?
                .with_written(|pair| self.pointer_equation_node(pair)),
        )
    }

    /// Admit a fact about a `Bool` value: its class's truth, and for a true
    /// equality the merge of its operands' classes (rule L-Eq). A binder's
    /// fact is admitted only once some `Bool` value has interned the binder,
    /// so a fact no `Bool` value names adds nothing. One node per subterm,
    /// one merge.
    pub(in crate::kernel::equality_graph) fn admit_bool_binder(
        &mut self,
        variable: crate::kernel::Variable,
        value: bool,
    ) {
        let truth = if value { 1 } else { 2 };
        let known = self.bool_binder_truth.get(&variable).copied().unwrap_or(0);
        if known | truth != known {
            self.bool_binder_truth.insert(variable, known | truth);
        }
        if let Some(node) = self.nodes.get(&Node::BoolVariable(variable)).copied() {
            self.admit_bool_node(node, None, value);
        }
    }

    pub(in crate::kernel::equality_graph) fn admit_bool_connective(
        &mut self,
        condition: crate::kernel::BooleanOperandView<'_>,
        value: bool,
    ) {
        let kind = if condition.equality().is_some() {
            ConditionKind::BoolEq
        } else {
            ConditionKind::BoolValue
        };
        if let Some(node) = self.bool_operand_node(condition) {
            self.admit_bool_node(node, Some(kind), value);
        }
    }

    pub(in crate::kernel::equality_graph) fn admit_bool_call(
        &mut self,
        application: &SharedPureApplication,
        value: bool,
    ) {
        let node = self.intern_bool_call(application);
        self.admit_bool_node(node, Some(ConditionKind::BoolValue), value);
    }

    fn admit_bool_node(&mut self, node: u64, kind: Option<ConditionKind>, value: bool) {
        if let Some(kind) = kind {
            self.condition_kinds = self.condition_kinds.with_value((kind, value));
        }
        self.register_pending_loads();
        if value
            && kind == Some(ConditionKind::BoolEq)
            && let Some(Application::Condition(_, left, right)) =
                self.applications.get(&node).copied()
        {
            self.close(vec![(left, right)]);
        }
        self.retain_condition_truth(node, if value { 1 } else { 2 });
    }

    /// Whether a `Bool` binder's class has the truth `value`, which an L-Eq
    /// merge can give it. A binder no `Bool` value has interned is not
    /// looked at further: its own facts are the fact context's.
    pub(in crate::kernel::equality_graph) fn knows_bool_binder(
        &self,
        variable: crate::kernel::Variable,
        value: bool,
    ) -> bool {
        let Some(node) = self.nodes.get(&Node::BoolVariable(variable)).copied() else {
            return false;
        };
        let truth = if value { 1 } else { 2 };
        self.condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
    }

    /// Whether the graph holds `ConditionIs(condition, value)` for a `Bool`
    /// value: its class's truth, or for a true equality its operands' meeting.
    pub(in crate::kernel::equality_graph) fn knows_bool_condition(
        &mut self,
        condition: crate::kernel::BooleanOperandView<'_>,
        value: bool,
    ) -> bool {
        let Some(node) = self.bool_operand_node(condition) else {
            return false;
        };
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        if self
            .condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
        {
            return true;
        }
        if value
            && condition.equality().is_some()
            && let Some(Application::Condition(_, left, right)) =
                self.applications.get(&node).copied()
        {
            return self.root(left) == self.root(right);
        }
        false
    }

    fn may_know_kind(&self, kind: ConditionKind, value: bool) -> bool {
        self.condition_kinds.contains(&(kind, value))
            || (kind == ConditionKind::OffsetEq
                && self
                    .condition_kinds
                    .contains(&(ConditionKind::AddressEq, value)))
            || (kind == ConditionKind::AddressEq
                && self
                    .condition_kinds
                    .contains(&(ConditionKind::OffsetEq, value)))
    }

    pub(in crate::kernel::equality_graph) fn may_know_machine_order(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        value: bool,
    ) -> bool {
        debug_assert_ne!(relation, CompareRelation::Equal);
        Self::machine_comparison_kind(format, relation)
            .is_some_and(|kind| self.may_know_kind(kind, value))
    }

    fn pointer_equation_kind(pair: WrittenPointerEquality<'_>) -> ConditionKind {
        match pair {
            WrittenPointerEquality::Address(_) => ConditionKind::AddressEq,
            WrittenPointerEquality::Pointer(_) => ConditionKind::PointerEq,
            WrittenPointerEquality::Offset(_) => ConditionKind::OffsetEq,
        }
    }

    pub(in crate::kernel::equality_graph) fn admit_pointer_disequality(
        &mut self,
        pair: WrittenPointerEquality<'_>,
    ) {
        let node = self.pointer_equation_node(pair);
        self.admit_bool_node(node, Some(Self::pointer_equation_kind(pair)), false);
    }

    pub(in crate::kernel::equality_graph) fn may_know_pointer_equation(
        &self,
        pair: WrittenPointerEquality<'_>,
        value: bool,
    ) -> bool {
        self.may_know_kind(Self::pointer_equation_kind(pair), value)
    }

    pub(in crate::kernel::equality_graph) fn may_know_written_equality(
        &self,
        condition: &C,
        value: bool,
    ) -> bool {
        Self::written_equality_kind(condition).is_some_and(|kind| self.may_know_kind(kind, value))
    }

    pub(in crate::kernel::equality_graph) fn may_know_machine_comparison(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        Self::machine_comparison_kind(format, relation).is_some_and(|kind| {
            self.may_know_kind(kind, value)
                // Separate narrow constant classes can refute an equation
                // without a disequality at this comparison's format.
                || (!value
                    && kind == ConditionKind::Int32Eq
                    && !self.narrow_constants.is_empty()
                    && matches!(
                        Self::machine_comparison_width(format, relation, operands),
                        W::Bits8 | W::Bits16
                    ))
        })
    }

    pub(in crate::kernel::equality_graph) fn admit_machine_comparison(
        &mut self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let Some(node) = self.machine_comparison_node(format, relation, operands) else {
            return false;
        };
        self.condition_kinds = self.condition_kinds.with_value((
            Self::machine_comparison_kind(format, relation).expect("supported comparison"),
            value,
        ));
        self.register_pending_loads();
        if format == MachineIntegerType::Int32 {
            use CompareRelation::*;
            let [a, b] = operands;
            let order = match (relation, value) {
                (LessThan, true) | (GreaterEqual, false) => Some((a, b, true)),
                (LessEqual, true) | (GreaterThan, false) => Some((a, b, false)),
                (GreaterThan, true) | (LessEqual, false) => Some((b, a, true)),
                (GreaterEqual, true) | (LessThan, false) => Some((b, a, false)),
                (Equal, _) => None,
            };
            if let Some((a, b, strict)) = order {
                if let Some(bound) = b.word32_constant() {
                    self.retain_signed_int32_interval(
                        a,
                        i64::from(i32::MIN),
                        i64::from(bound as i32) - i64::from(strict),
                    );
                }
                if let Some(bound) = a.word32_constant() {
                    self.retain_signed_int32_interval(
                        b,
                        i64::from(bound as i32) + i64::from(strict),
                        i64::from(i32::MAX),
                    );
                }
            }
        }
        self.retain_condition_truth(node, if value { 1 } else { 2 });
        if value
            && relation == CompareRelation::Equal
            && matches!(
                Self::machine_comparison_width(format, relation, operands),
                W::Bits8 | W::Bits16
            )
            && let Some(Application::Condition(ConditionKind::Int32Eq, left, right)) =
                self.applications.get(&node).copied()
        {
            self.close(vec![(left, right)]);
        }
        true
    }

    pub(in crate::kernel::equality_graph) fn admit_written_equality(
        &mut self,
        condition: &C,
        value: bool,
    ) -> bool {
        let Some(node) = self.written_equality_node(condition) else {
            return false;
        };
        self.condition_kinds = self.condition_kinds.with_value((
            Self::written_equality_kind(condition).expect("supported condition"),
            value,
        ));
        self.register_pending_loads();
        self.retain_condition_truth(node, if value { 1 } else { 2 });
        true
    }

    pub(in crate::kernel::equality_graph) fn may_know_observation_comparison(
        &self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
        value: bool,
    ) -> bool {
        use crate::kernel::machine_integer::Relation;
        let format = if view.format == MachineIntegerType::UInt64
            && matches!(view.relation, Relation::Equal | Relation::NotEqual)
        {
            MachineIntegerType::Int64
        } else {
            view.format
        };
        if matches!(
            (view.relation, value),
            (Relation::Equal, true) | (Relation::NotEqual, false)
        ) {
            return true;
        }
        let relations: &[CompareRelation] =
            if matches!(view.relation, Relation::Equal | Relation::NotEqual) {
                &[CompareRelation::Equal]
            } else {
                &[
                    CompareRelation::LessThan,
                    CompareRelation::LessEqual,
                    CompareRelation::GreaterThan,
                    CompareRelation::GreaterEqual,
                ]
            };
        relations.iter().any(|relation| {
            Self::machine_comparison_kind(format, *relation).is_some_and(|kind| {
                self.condition_kinds.contains(&(kind, true))
                    || self.condition_kinds.contains(&(kind, false))
            })
        })
    }

    pub(in crate::kernel::equality_graph) fn knows_observation_comparison(
        &mut self,
        view: &crate::kernel::machine_integer::comparison::NativeComparisonView<'_>,
        value: bool,
    ) -> bool {
        use crate::kernel::machine_integer::Relation;
        let (relation, truth) = match view.relation {
            Relation::Equal => (CompareRelation::Equal, value),
            Relation::NotEqual => (CompareRelation::Equal, !value),
            Relation::Less => (CompareRelation::LessThan, value),
            Relation::LessEqual => (CompareRelation::LessEqual, value),
        };
        let format =
            if relation == CompareRelation::Equal && view.format == MachineIntegerType::UInt64 {
                MachineIntegerType::Int64
            } else {
                view.format
            };
        let operands = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        if relation == CompareRelation::Equal && truth {
            let width = Self::machine_comparison_width(format, relation, operands);
            let [left, right] = operands.map(|operand| match operand {
                crate::kernel::MachineOperandView::Shared(term) => {
                    self.intern_shared_machine(term, width)
                }
                crate::kernel::MachineOperandView::Old(term) => {
                    self.intern_typed_machine(term, width)
                }
            });
            self.register_pending_loads();
            return self.root(left) == self.root(right);
        }
        use CompareRelation::*;
        let alternatives: &[(CompareRelation, bool, bool)] = match relation {
            LessThan => &[
                (LessThan, false, truth),
                (GreaterThan, true, truth),
                (GreaterEqual, false, !truth),
                (LessEqual, true, !truth),
            ],
            LessEqual => &[
                (LessEqual, false, truth),
                (GreaterEqual, true, truth),
                (GreaterThan, false, !truth),
                (LessThan, true, !truth),
            ],
            Equal => &[(Equal, false, truth)],
            _ => unreachable!("normalized comparison view"),
        };
        alternatives
            .iter()
            .copied()
            .any(|(relation, reverse, truth)| {
                let Some(kind) = Self::machine_comparison_kind(format, relation) else {
                    return false;
                };
                if !self.condition_kinds.contains(&(kind, truth)) {
                    return false;
                }
                let operands = if reverse {
                    [operands[1], operands[0]]
                } else {
                    operands
                };
                self.knows_machine_comparison(format, relation, operands, truth)
            })
    }

    pub(in crate::kernel::equality_graph) fn existing_nested_int32_order(
        &self,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> Option<bool> {
        if relation == CompareRelation::Equal {
            return None;
        }
        let kind = Self::machine_comparison_kind(MachineIntegerType::Int32, relation)?;
        self.existing_nested_int32_predicate(kind, operands, value)
    }

    pub(in crate::kernel::equality_graph) fn existing_nested_int32_overflow(
        &self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> Option<bool> {
        self.existing_nested_int32_predicate(ConditionKind::Int32AddOverflow, operands, value)
    }

    /// Use graph-local evidence for already interned opaque numeric atoms.
    /// Unknown operand shapes keep the ordinary registration path.
    fn existing_nested_int32_predicate(
        &self,
        kind: ConditionKind,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> Option<bool> {
        use crate::kernel::{MachineOperandView as V, SharedMachineIntegerTerm as M};

        if !self.condition_kinds.contains(&(kind, value)) {
            return Some(false);
        }
        let calls = operands.map(|operand| match operand {
            V::Shared(root) => M::existing_int32_nested_word_call(root),
            V::Old(_) => None,
        });
        if calls.iter().all(Option::is_none) {
            return None;
        }

        let existing_atom = |atom| self.nodes.get(&Node::Int32(MachineAtom(atom))).copied();
        let existing_class = |call: Option<Option<M>>, operand| -> Option<Option<u64>> {
            if let Some(call) = call {
                return Some(call.and_then(existing_atom));
            }
            let root = match operand {
                V::Shared(root) => root,
                V::Old(T::RetainedLiteral(literal)) => literal.root(),
                _ => return None,
            };
            Some(M::existing_int32_literal(root)?.and_then(existing_atom))
        };
        let [left, right] = operands;
        let [left_call, right_call] = calls;
        let left = existing_class(left_call, left)?;
        let right = existing_class(right_call, right)?;
        let (Some(left), Some(right)) = (left, right) else {
            return Some(false);
        };
        let signature = Application::Condition(kind, left, right).signature(self);
        let truth = if value { 1 } else { 2 };
        Some(
            self.signatures
                .get(&signature)
                .and_then(|&node| self.condition_truth.get(&self.root(node)))
                .is_some_and(|known| known & truth != 0),
        )
    }

    pub(in crate::kernel::equality_graph) fn knows_machine_comparison(
        &mut self,
        format: MachineIntegerType,
        relation: CompareRelation,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let Some(node) = self.machine_comparison_node(format, relation, operands) else {
            return false;
        };
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        if self
            .condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
        {
            return true;
        }
        if relation == CompareRelation::Equal
            && matches!(
                Self::machine_comparison_width(format, relation, operands),
                W::Bits8 | W::Bits16
            )
            && let Some(Application::Condition(ConditionKind::Int32Eq, left, right)) =
                self.applications.get(&node).copied()
        {
            let (left, right) = (self.root(left), self.root(right));
            return if value {
                left == right
            } else {
                matches!((self.narrow_constants.get(&left), self.narrow_constants.get(&right)), (Some(a), Some(b)) if a != b)
            };
        }
        false
    }

    pub(in crate::kernel::equality_graph) fn may_know_int32_add_overflow(
        &self,
        value: bool,
    ) -> bool {
        self.condition_kinds
            .contains(&(ConditionKind::Int32AddOverflow, value))
    }

    fn int32_add_overflow_node(
        &mut self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> u64 {
        let [left, right] = operands.map(|operand| match operand {
            crate::kernel::MachineOperandView::Shared(term) => {
                self.intern_shared_machine(term, W::Bits32)
            }
            crate::kernel::MachineOperandView::Old(term) => self.intern_int32(term),
        });
        self.intern_node(Node::Condition(
            ConditionKind::Int32AddOverflow,
            left,
            right,
        ))
    }

    pub(in crate::kernel::equality_graph) fn admit_int32_add_overflow(
        &mut self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) {
        let node = self.int32_add_overflow_node(operands);
        self.admit_bool_node(node, Some(ConditionKind::Int32AddOverflow), value);
    }

    pub(in crate::kernel::equality_graph) fn knows_int32_add_overflow_views(
        &mut self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
        value: bool,
    ) -> bool {
        let node = self.int32_add_overflow_node(operands);
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        self.condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
    }

    pub(in crate::kernel::equality_graph) fn knows_written_equality(
        &mut self,
        condition: &C,
        value: bool,
    ) -> bool {
        let Some(node) = self.written_equality_node(condition) else {
            return false;
        };
        let offsets = condition.operand_view().written_offset_operands();
        self.knows_condition_node(node, value, offsets)
    }
    pub(in crate::kernel::equality_graph) fn knows_pointer_equation(
        &mut self,
        pair: WrittenPointerEquality<'_>,
        value: bool,
    ) -> bool {
        let node = self.pointer_equation_node(pair);
        let offsets = match pair {
            WrittenPointerEquality::Offset(pair) => Some(pair),
            _ => None,
        };
        self.knows_condition_node(node, value, offsets)
    }
    fn knows_condition_node(
        &mut self,
        node: u64,
        value: bool,
        offsets: Option<[&AddressOffset; 2]>,
    ) -> bool {
        self.register_pending_loads();
        let truth = if value { 1 } else { 2 };
        if self
            .condition_truth
            .get(&self.root(node))
            .is_some_and(|known| known & truth != 0)
        {
            return true;
        }
        let Some([a, b]) = offsets else {
            return false;
        };
        let left = self.intern(a);
        let right = self.intern(b);
        let (Some(left), Some(right)) = (
            self.addresses_by_offset.get(&self.root(left)).cloned(),
            self.addresses_by_offset.get(&self.root(right)).cloned(),
        ) else {
            return false;
        };
        // A common block makes this the same address predicate. Nominate only
        // addresses registered at these offsets, never scan ambient pointer facts
        // or infer offset disequality merely from distinct allocation identities.
        let (small, large) = if left.len() <= right.len() {
            (left, right)
        } else {
            (right, left)
        };
        for (block, a) in small.iter() {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(b) = large.get(block) {
                for (a, b) in [(*a, *b), (*b, *a)] {
                    let address_condition =
                        self.intern_node(Node::Condition(ConditionKind::AddressEq, a, b));
                    if self
                        .condition_truth
                        .get(&self.root(address_condition))
                        .is_some_and(|known| known & truth != 0)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }
}
