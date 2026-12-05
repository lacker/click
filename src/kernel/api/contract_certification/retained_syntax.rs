//! Allocation-independent written syntax at the certification boundary.
//! No arithmetic observation, fact lookup, or read resolution. Selected native
//! adapters preserve the existing certification admission policy.
use super::*;
use crate::kernel::{KernelTermNode as N, PureFunctionArgument as A, WrittenWordSlot};
use std::collections::HashSet;
mod pointers;

#[derive(Clone, Copy)]
enum CallArgument<'a> {
    Native(&'a A),
    Shared(&'a KernelTerm),
    Scalar(ProgramType, Operand<'a>),
}

enum CallArguments<'a> {
    Native(&'a [A]),
    Shared(&'a [KernelTerm]),
    Captured(&'a crate::kernel::SharedPureApplication),
}

impl<'a> CallArguments<'a> {
    fn len(&self) -> usize {
        match self {
            Self::Native(arguments) => arguments.len(),
            Self::Shared(arguments) => arguments.len(),
            Self::Captured(application) => application.arity(),
        }
    }

    fn argument(&self, index: usize) -> CallArgument<'a> {
        match self {
            Self::Native(arguments) => CallArgument::Native(&arguments[index]),
            Self::Shared(arguments) => CallArgument::Shared(&arguments[index]),
            Self::Captured(application) => {
                if let Some(source) = application.written_machine_argument(index)
                    && let Some(argument) = CallArgument::retained_uint64(source)
                {
                    return argument;
                }
                application.retained_match_argument(index).map_or_else(
                    || CallArgument::Native(application.argument(index)),
                    CallArgument::Shared,
                )
            }
        }
    }

    fn uses_retained_width_rules(&self) -> bool {
        matches!(self, Self::Shared(_))
    }
}

impl<'a> CallArgument<'a> {
    fn retained_uint64(source: &'a crate::kernel::RetainedProgramValue) -> Option<Self> {
        if source.program_type() != ProgramType::UInt64 || source.is_pointer_integer() {
            return None;
        }
        Some(Self::Scalar(
            ProgramType::UInt64,
            Operand::Shared(source.written_operand_root()?),
        ))
    }

    fn selected_uint64(self) -> Option<Self> {
        let Self::Shared(root) = self else {
            return None;
        };
        if root.ty() != &KernelType::Program(ProgramType::UInt64) {
            return None;
        }
        if let Some(source) = root.written_scalar_slot() {
            return Self::retained_uint64(source);
        }
        if let N::ImportedScalar(input) = root.node()
            && input.exact_machine_read().is_some()
        {
            return Some(Self::Scalar(ProgramType::UInt64, Operand::Shared(root)));
        }
        None
    }

    fn is_boxed_word(self) -> bool {
        matches!(
            self,
            Self::Native(A::Value(_)) | Self::Scalar(_, Operand::Shared(_))
        )
    }

    fn retained(self) -> Self {
        if let Some(argument) = self.selected_uint64() {
            return argument;
        }
        let Self::Shared(root) = self else {
            return self;
        };
        match root.node() {
            N::ObservedPointer(value) => Self::Shared(value.source()).retained(),
            N::ImportedScalar(input) => Self::Scalar(input.carrier(), Operand::Old(input.value())),
            _ => root.written_argument().map_or(self, Self::Native),
        }
    }

    fn is_mathematical_integer(self) -> bool {
        match self.retained() {
            Self::Native(A::Integer(_)) => true,
            Self::Shared(root) => root.ty() == &KernelType::Integer,
            _ => false,
        }
    }

    fn floating_read(
        self,
    ) -> Option<(
        ProgramType,
        &'a ProgramPoint,
        &'a crate::kernel::SharedAddress,
        crate::kernel::LoadKind,
    )> {
        let (ty, operand) = self.retained().scalar_operand()?;
        let format = crate::kernel::KernelFloatType::from_program_type(ty)?;
        if let Operand::Shared(root) = operand
            && let N::FloatRead(read) = root.node()
        {
            let (point, cell) = read.parts();
            return Some((ty, point, cell, format.load_kind()));
        }
        let (point, cell, kind) = operand.written_read_parts()?;
        Some((ty, point, cell.shared(), kind))
    }

    fn floating_literal(
        self,
    ) -> Option<(crate::kernel::KernelFloatType, (MachineIntegerType, u128))> {
        use crate::kernel::FloatOperandView;

        let (ty, operand) = self.retained().scalar_operand()?;
        let format = crate::kernel::KernelFloatType::from_program_type(ty)?;
        let literal = match operand {
            Operand::Old(word) => FloatOperandView::Native(format, word).literal(),
            Operand::Shared(root) => FloatOperandView::from_shared(root)?.literal(),
        }?;
        Some((format, literal))
    }

    fn scalar_operand(self) -> Option<(ProgramType, Operand<'a>)> {
        match self {
            Self::Scalar(ty, word) => Some((ty, word)),
            Self::Native(A::Value(value)) => Some((value.program_type(), scalar(value)?)),
            Self::Native(A::SharedMachine(value)) => {
                Some((value.ty().program_type(), value.operand_view()))
            }
            Self::Shared(root) => match root.ty() {
                KernelType::Program(ty)
                    if MachineIntegerType::from_program_type(*ty).is_some()
                        || crate::kernel::KernelFloatType::from_program_type(*ty).is_some() =>
                {
                    Some((*ty, Operand::Shared(root)))
                }
                _ => None,
            },
            _ => None,
        }
    }
}

fn scalar(value: &ProgramValue) -> Option<Operand<'_>> {
    match value {
        ProgramValue::Bool(term) | ProgramValue::Float32(term) | ProgramValue::Float64(term) => {
            Some(Operand::Old(term))
        }
        _ => value.written_integer_operand().map(|(_, word)| word),
    }
}

#[derive(Default)]
struct Comparison {
    seen: HashSet<(u64, u64)>,
    widths_seen: HashSet<(u64, u64)>,
}

pub(super) fn conditions_equal(left: &StoredConditionTerm, right: &StoredConditionTerm) -> bool {
    Comparison::default().condition(left, right)
}

pub(super) fn algebraic_equal(left: &AlgebraicTerm, right: &AlgebraicTerm) -> bool {
    Comparison::default().algebraic(left, right)
}

pub(super) fn stored_algebraic_equal(
    left: &StoredAlgebraicTerm,
    right: &StoredAlgebraicTerm,
) -> bool {
    let mut comparison = Comparison::default();
    match (left.root(), right.root()) {
        (Some(left), Some(right)) => comparison.common_algebraic(left, right),
        (Some(left), None) => comparison.mixed_algebraic(left, right.old_form()),
        (None, Some(right)) => comparison.mixed_algebraic(right, left.old_form()),
        (None, None) => algebraic_equal(left.old_form(), right.old_form()),
    }
}

impl Comparison {
    fn algebraic(&mut self, left: &AlgebraicTerm, right: &AlgebraicTerm) -> bool {
        use crate::kernel::AlgebraicTermNode as T;
        crate::instrumentation::record_deterministic_work(1);
        if left.algebraic_type != right.algebraic_type {
            return false;
        }
        match (&left.node, &right.node) {
            (T::Variable(a), T::Variable(b)) => a == b,
            (
                T::PureFunctionApplication {
                    name: an,
                    arguments: aa,
                },
                T::PureFunctionApplication {
                    name: bn,
                    arguments: ba,
                },
            ) => {
                an == bn
                    && aa.len() == ba.len()
                    && aa.iter().zip(ba).all(|(a, b)| self.argument(a, b))
            }
            (
                T::MemoryLoad {
                    point: am,
                    pointer: ap,
                },
                T::MemoryLoad {
                    point: bm,
                    pointer: bp,
                },
            ) => am.read_key() == bm.read_key() && self.pointer(ap, bp),
            // Match/conditional/constructor payloads keep their existing
            // certification route. This boundary admits only call syntax.
            _ => false,
        }
    }
    fn condition(&mut self, left: &StoredConditionTerm, right: &StoredConditionTerm) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        let (Some((a, ar, lhs)), Some((b, br, rhs))) = (
            left.producer_view().comparison(),
            right.producer_view().comparison(),
        ) else {
            return false;
        };
        a == b
            && ar == br
            && lhs.into_iter().zip(rhs).all(|(left, right)| {
                // A comparison admits the same written operands as a bounds width.
                // In particular, sharing a compound root cannot admit a refused operation.
                self.machine_operands(left, right, true)
            })
    }

    fn machine(&mut self, left: Operand<'_>, right: Operand<'_>) -> bool {
        self.machine_operands(left, right, false)
    }

    /// A bounds width has written syntax even when a rewrite supplies only a
    /// kernel operand. Identical roots do not admit an unsupported width.
    fn machine_operands(&mut self, left: Operand<'_>, right: Operand<'_>, width: bool) -> bool {
        self.machine_operands_at_boundary(left, right, width, [false; 2])
    }

    fn machine_operands_at_boundary(
        &mut self,
        left: Operand<'_>,
        right: Operand<'_>,
        width: bool,
        boxed: [bool; 2],
    ) -> bool {
        let mut boundary = Some(boxed);
        let mut pending = vec![(left, right)];
        while let Some((left, right)) = pending.pop() {
            let [left_boxed, right_boxed] = boundary.take().unwrap_or_default();
            crate::instrumentation::record_deterministic_work(1);
            // A boxed program value was subject to the written grammar even
            // when both boxes held the same word. Preserve that admission.
            if !left_boxed
                && !right_boxed
                && let (Operand::Shared(a), Operand::Shared(b)) = (left, right)
            {
                if width {
                    if !self.widths_seen.insert((a.id(), b.id())) {
                        continue;
                    }
                } else {
                    if a.ty() != b.ty() {
                        return false;
                    }
                    if a == b || !self.seen.insert((a.id(), b.id())) {
                        continue;
                    }
                }
            }
            let registered_read = |operand: Operand<'_>| {
                matches!(operand, Operand::Shared(root)
                    if matches!(root.node().written_word_slot(), Some(WrittenWordSlot::Read(..))))
            };
            if registered_read(left) || registered_read(right) {
                let (Some(a), Some(b)) = (left.written_read_point(), right.written_read_point())
                else {
                    return false;
                };
                if !self.same_read(a, b) {
                    return false;
                }
                continue;
            }
            let retained_leaf = |operand: Operand<'_>| {
                matches!(operand, Operand::Shared(root)
                    if matches!(root.node().written_word_slot(), Some(WrittenWordSlot::Leaf(..))))
            };
            if retained_leaf(left) || retained_leaf(right) {
                use crate::kernel::WrittenMachineLeaf as Leaf;
                match (left.written_leaf(), right.written_leaf()) {
                    (Some(Leaf::Literal(a, bits_a)), Some(Leaf::Literal(b, bits_b)))
                        if (a, bits_a) == (b, bits_b) => {}
                    (Some(Leaf::Variable(a)), Some(Leaf::Variable(b))) if a == b => {}
                    _ => return false,
                }
                continue;
            }
            // An opaque observation has the same argument admission as the
            // native mixed call it represents. Pair it before generic shape
            // probes request the complete written word.
            let observed_call = |operand| {
                matches!(operand, Operand::Shared(root)
                    if matches!(root.node(), N::MachineObservationInput { observation, .. }
                        if observation.captured_machine_application().is_some()))
            };
            if (observed_call(left) || observed_call(right))
                && let (Some(a), Some(b)) = (numeric_call(left), numeric_call(right))
            {
                if !self.numeric_calls_equal(a, b, width) {
                    return false;
                }
                continue;
            }
            if !width
                && let (Some((a, left_arms)), Some((b, right_arms))) =
                    (left.conditional_view(), right.conditional_view())
            {
                // A typed choice requires the same retained guard. Written
                // choices admit only the guards the native certificate checks.
                let typed = |view| matches!(view, Operand::Shared(root) if matches!(root.node(), N::MachineIf { .. }));
                let equal = match (typed(left), typed(right)) {
                    (true, true) => matches!((a, b),
                        (crate::kernel::BooleanOperandView::Shared(a), crate::kernel::BooleanOperandView::Shared(b)) if a == b),
                    (false, false) => match (a.variable(), b.variable()) {
                        (Some(a), Some(b)) => a == b,
                        (None, None) if a.constant().is_some() => a.constant() == b.constant(),
                        (None, None) => self.condition(&a.stored_field(), &b.stored_field()),
                        _ => false,
                    },
                    _ => false,
                };
                if !equal {
                    return false;
                }
                pending.extend(left_arms.into_iter().zip(right_arms));
                continue;
            }
            // A machine export reads the explicitly stored input at these
            // wrappers. In particular it does not turn a raw variable into a read.
            let written = |operand| match operand {
                Operand::Shared(root) if width => match root.node() {
                    N::WrittenMachine(_) | N::MachineObservationInput { .. } => Operand::Old(
                        root.retained_machine_input()
                            .expect("written machine input"),
                    ),
                    N::ImportedScalar(_) | N::ObservedArgument(_) | N::CallArgument(_) => {
                        Operand::Old(root.written_machine_input().expect("machine width input"))
                    }
                    _ => operand,
                },
                _ => operand,
            };
            let (left, right) = (written(left), written(right));
            if width && let (Operand::Old(a), Operand::Old(b)) = (left, right) {
                if !self.machine(Operand::Old(a), Operand::Old(b)) {
                    return false;
                }
                continue;
            }
            if width && let Some((guard, arms)) = left.conditional_view() {
                let Some((other, others)) = right.conditional_view() else {
                    return false;
                };
                if !self.width_guards(guard, other) {
                    return false;
                }
                pending.extend(arms.into_iter().zip(others));
                continue;
            }
            if matches!(left, Operand::Shared(root) if matches!(root.node(), N::FloatConvert { .. }))
                || matches!(right, Operand::Shared(root) if matches!(root.node(), N::FloatConvert { .. }))
            {
                let (Some((a, av)), Some((b, bv))) =
                    (numeric_conversion(left), numeric_conversion(right))
                else {
                    return false;
                };
                if a != b {
                    return false;
                }
                pending.push((av, bv));
                continue;
            }
            if let (Some((an, aa)), Some((bn, ba))) = (left.word_call(), right.word_call()) {
                if an != bn || aa.len() != ba.len() {
                    return false;
                }
                pending.extend(aa.iter().zip(ba.iter()));
                continue;
            }
            // Common machine calls use the same argument reader as retained
            // float calls. Do not build a native call merely to compare it.
            let retained_call = |view| {
                matches!(view, Operand::Shared(root)
                if matches!(root.node(), N::FloatCall(_))
                    || matches!(root.node(), N::Call { .. })
                        && matches!(root.ty(), KernelType::Program(ty)
                            if MachineIntegerType::from_program_type(*ty).is_some()))
            };
            if retained_call(left) || retained_call(right) {
                let (Some(a), Some(b)) = (numeric_call(left), numeric_call(right)) else {
                    return false;
                };
                if !self.numeric_calls_equal(a, b, width) {
                    return false;
                }
                continue;
            }
            // Native Integer-to-machine syntax is not admitted by this
            // comparison route. Keep that refusal without exporting its Integer
            // operand; the shared/shared identity shortcut above is unchanged.
            if [left, right].into_iter().any(|view| {
                matches!(view, Operand::Shared(root) if matches!(root.node(), N::IntegerToMachine { .. }))
            }) {
                return false;
            }
            // The selected float atoms have direct readers below. Other float inputs
            // retain the same admission as their written syntax.
            let atom = |view| match view {
                Operand::Shared(root)
                    if matches!(
                        root.node(),
                        N::FloatRead(_) | N::FloatLiteral { .. } | N::Variable(_)
                    ) =>
                {
                    Some(view)
                }
                Operand::Shared(root)
                    if let Some(float) = crate::kernel::FloatOperandView::from_shared(root) =>
                {
                    float.written_input().map(Operand::Old)
                }
                view => Some(view),
            };
            let (Some(left), Some(right)) = (atom(left), atom(right)) else {
                return false;
            };
            if let (Some((af, ao, [al, ar])), Some((bf, bo, [bl, br]))) =
                (left.binary(), right.binary())
            {
                if af != bf || ao != bo {
                    return false;
                }
                if !width
                    && (left_boxed || matches!(left, Operand::Old(_)))
                    && (right_boxed || matches!(right, Operand::Old(_)))
                {
                    // Written binary children retain typed handles. Admission
                    // still checks the written width grammar at both children.
                    if !self.machine_operands(al, bl, true) || !self.machine_operands(ar, br, true)
                    {
                        return false;
                    }
                    continue;
                }
                pending.extend([(al, bl), (ar, br)]);
                continue;
            }
            if let (Some((ae, af, at, a)), Some((be, bf, bt, b))) = (left.cast(), right.cast()) {
                if (ae, af, at) != (be, bf, bt) {
                    return false;
                }
                pending.push((a, b));
                continue;
            }
            if let (Some((af, ao, a)), Some((bf, bo, b))) = (left.unary(), right.unary()) {
                if (af, ao) != (bf, bo) {
                    return false;
                }
                pending.push((a, b));
                continue;
            }
            let literal = |value: Operand<'_>| match value {
                Operand::Shared(root) if let N::FloatLiteral { carrier, bits } = root.node() => {
                    Some((*carrier, *bits))
                }
                _ => value.written_literal_bits(),
            };
            if let (Some(a), Some(b)) = (literal(left), literal(right)) {
                if a != b {
                    return false;
                }
                continue;
            }
            if let (Some(a), Some(b)) = (left.variable(), right.variable()) {
                if a != b {
                    return false;
                }
                continue;
            }
            if left.fold().is_some()
                || right.fold().is_some()
                || left.is_match()
                || right.is_match()
            {
                if !crate::kernel::machine_operand_syntax_cmp(left, right).is_eq() {
                    return false;
                }
                continue;
            }
            // Only a written input or the selected read can reach these last
            // two syntax cases. Reading the descriptor keeps its cache empty.
            let selected = |view| match view {
                Operand::Shared(root) => {
                    root.retained_machine_input().map(Operand::Old).or_else(|| {
                        matches!(root.node(), N::MemoryLoad { .. } | N::FloatRead(_))
                            .then_some(view)
                    })
                }
                Operand::Old(_) => Some(view),
            };
            let (Some(a), Some(b)) = (selected(left), selected(right)) else {
                return false;
            };
            if let (
                Operand::Old(OldMachineTerm::ClickFunctionApplication {
                    name: an,
                    arguments: aa,
                }),
                Operand::Old(OldMachineTerm::ClickFunctionApplication {
                    name: bn,
                    arguments: ba,
                }),
            ) = (a, b)
            {
                if an != bn
                    || aa.len() != ba.len()
                    || !aa.iter().zip(ba).all(|(a, b)| self.argument(a, b))
                {
                    return false;
                }
                continue;
            }
            let descriptor = |view| {
                if let Operand::Shared(root) = view
                    && let N::FloatRead(read) = root.node()
                {
                    let (point, address) = read.parts();
                    let format = crate::kernel::FloatOperandView::from_shared(root)?.format();
                    return Some((point, address.export().ok()?, format.load_kind()));
                }
                view.written_read_point()
            };
            let (Some(a), Some(b)) = (descriptor(a), descriptor(b)) else {
                return false;
            };
            if !self.same_read(a, b) {
                return false;
            }
        }
        true
    }

    fn numeric_calls_equal(
        &mut self,
        (left, a): (&str, CallArguments<'_>),
        (right, b): (&str, CallArguments<'_>),
        width: bool,
    ) -> bool {
        let retained_width =
            width && (a.uses_retained_width_rules() || b.uses_retained_width_rules());
        left == right
            && a.len() == b.len()
            && (0..a.len()).all(|index| {
                let (a, b) = (a.argument(index), b.argument(index));
                if retained_width {
                    self.width_call_argument(a, b)
                } else {
                    self.call_argument(a, b)
                }
            })
    }

    fn same_read(
        &mut self,
        (am, ap, ak): (&ProgramPoint, Address, crate::kernel::LoadKind),
        (bm, bp, bk): (&ProgramPoint, Address, crate::kernel::LoadKind),
    ) -> bool {
        ak == bk && Self::same_read_version(am, bm) && self.pointer(&ap, &bp)
    }

    fn same_read_version(left: &ProgramPoint, right: &ProgramPoint) -> bool {
        left.read_version_id() == right.read_version_id()
            && left.seen_memory().arena_id() == right.seen_memory().arena_id()
    }

    /// Call slots that would export as a program word compare under the same
    /// width policy as their parent. Explicit mixed-sort slots keep the native
    /// argument admission rules, including the SharedMachine distinction.
    fn width_call_argument(&mut self, left: CallArgument<'_>, right: CallArgument<'_>) -> bool {
        let (left, right) = (
            left.selected_uint64().unwrap_or(left),
            right.selected_uint64().unwrap_or(right),
        );
        fn program_word(arg: CallArgument<'_>) -> Option<(ProgramType, Operand<'_>)> {
            match arg {
                CallArgument::Scalar(ProgramType::UInt64, word) => {
                    Some((ProgramType::UInt64, word))
                }
                CallArgument::Native(A::Value(value)) => {
                    let (format, word) = value.written_integer_operand()?;
                    Some((format.program_type(), word))
                }
                CallArgument::Shared(root) => {
                    let KernelType::Program(ty) = root.ty() else {
                        return None;
                    };
                    MachineIntegerType::from_program_type(*ty)?;
                    if let Some(input) = root.written_argument() {
                        return program_word(CallArgument::Native(input));
                    }
                    Some((*ty, Operand::Shared(root)))
                }
                _ => None,
            }
        }
        if let (Some((at, a)), Some((bt, b))) = (program_word(left), program_word(right)) {
            let boxed = [left, right].map(CallArgument::is_boxed_word);
            return at == bt && self.machine_operands_at_boundary(a, b, boxed != [true; 2], boxed);
        }
        // The written comparison has no Integer argument rule. Refuse before
        // requesting the other slot's value, even when it is a complete call.
        if left.is_mathematical_integer()
            || right.is_mathematical_integer()
            || matches!(left, CallArgument::Scalar(..))
            || matches!(right, CallArgument::Scalar(..))
        {
            return false;
        }
        if let (Some(left), Some(right)) = (left.floating_literal(), right.floating_literal()) {
            return left == right;
        }
        if let (Some((at, ap, ac, ak)), Some((bt, bp, bc, bk))) =
            (left.floating_read(), right.floating_read())
        {
            return at == bt
                && ak == bk
                && Self::same_read_version(ap, bp)
                && self.shared_addresses(ac, bc);
        }
        fn exact(arg: CallArgument<'_>) -> std::borrow::Cow<'_, A> {
            match arg {
                CallArgument::Native(arg) => std::borrow::Cow::Borrowed(arg),
                CallArgument::Shared(root) => match root.written_argument() {
                    Some(arg) => std::borrow::Cow::Borrowed(arg),
                    None => std::borrow::Cow::Owned(
                        crate::kernel::KernelTermExport::default()
                            .argument(root)
                            .expect("machine width call argument"),
                    ),
                },
                CallArgument::Scalar(..) => {
                    unreachable!("scalar is unpacked only during admission")
                }
            }
        }
        self.argument(&exact(left), &exact(right))
    }

    fn width_guards(
        &mut self,
        left: crate::kernel::BooleanOperandView<'_>,
        right: crate::kernel::BooleanOperandView<'_>,
    ) -> bool {
        if let Some(variable) = left.variable() {
            return right.variable() == Some(variable);
        }
        if let Some(constant) = left.constant() {
            return right.constant() == Some(constant);
        }
        let (Some((af, ar, a)), Some((bf, br, b))) = (left.comparison(), right.comparison()) else {
            return false;
        };
        af == bf
            && ar == br
            && a.into_iter()
                .zip(b)
                .all(|(a, b)| self.machine_operands(a, b, true))
    }

    fn call_argument(&mut self, left: CallArgument<'_>, right: CallArgument<'_>) -> bool {
        use CallArgument::{Native, Scalar, Shared};
        let (left, right) = (left.retained(), right.retained());
        // Only literals and raw C Boolean variables have an admitted word
        // reading here. Other logical roots become native BoolCast syntax,
        // which this route refuses; do not export their condition to refuse it.
        if let Shared(root) = left
            && matches!(
                root.ty(),
                KernelType::Bool | KernelType::Program(ProgramType::Bool)
            )
        {
            let Some(word) = boolean_argument_word(root) else {
                return false;
            };
            return self.call_argument(Scalar(ProgramType::Bool, Operand::Old(&word)), right);
        }
        if let Shared(root) = right
            && matches!(
                root.ty(),
                KernelType::Bool | KernelType::Program(ProgramType::Bool)
            )
        {
            let Some(word) = boolean_argument_word(root) else {
                return false;
            };
            return self.call_argument(left, Scalar(ProgramType::Bool, Operand::Old(&word)));
        }
        if let Some(equal) = self.pointer_arguments(left, right) {
            return equal;
        }
        match (left, right) {
            (Scalar(..), _) | (_, Scalar(..)) => {
                let (Some((a_type, a)), Some((b_type, b))) =
                    (left.scalar_operand(), right.scalar_operand())
                else {
                    return false;
                };
                a_type == b_type
                    && self.machine_operands_at_boundary(
                        a,
                        b,
                        false,
                        [left, right].map(CallArgument::is_boxed_word),
                    )
            }
            (Native(a), Native(b)) => self.argument(a, b),
            (Shared(a), Shared(b)) if matches!(a.ty(), KernelType::Algebraic(_)) => {
                self.common_algebraic(a, b)
            }
            (Shared(a), Native(A::Algebraic(b))) | (Native(A::Algebraic(b)), Shared(a)) => {
                self.mixed_algebraic(a, b)
            }
            (Shared(a), Shared(b))
                if a.ty() == b.ty()
                    && matches!(a.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some() || crate::kernel::KernelFloatType::from_program_type(*ty).is_some()) =>
            {
                self.machine(Operand::Shared(a), Operand::Shared(b))
            }
            (Shared(a), Native(A::SharedMachine(b))) | (Native(A::SharedMachine(b)), Shared(a)) => {
                a.ty() == &KernelType::Program(b.ty().program_type())
                    && self.machine(Operand::Shared(a), b.operand_view())
            }
            (Shared(a), Native(A::Value(b))) | (Native(A::Value(b)), Shared(a))
                if a.ty() == &KernelType::Program(b.program_type()) =>
            {
                match b {
                    ProgramValue::Float32(bits) | ProgramValue::Float64(bits) => {
                        self.machine(Operand::Shared(a), Operand::Old(bits))
                    }
                    value => value.written_integer_operand().is_some_and(|(_, word)| {
                        self.machine_operands_at_boundary(
                            Operand::Shared(a),
                            word,
                            false,
                            [false, true],
                        )
                    }),
                }
            }
            _ => false,
        }
    }

    fn mixed_algebraic(&mut self, shared: &KernelTerm, native: &AlgebraicTerm) -> bool {
        use crate::kernel::AlgebraicTermNode as T;
        crate::instrumentation::record_deterministic_work(1);
        if shared.ty() != &KernelType::Algebraic(native.algebraic_type.clone()) {
            return false;
        }
        match (shared.node(), &native.node) {
            (N::Variable(a), T::Variable(b)) => a == b,
            (N::AlgebraicCall(_), T::PureFunctionApplication { .. })
            | (N::AlgebraicRead(_), T::MemoryLoad { .. }) => {
                // Mixed call admission already compares imported arguments as
                // common roots, including their exact shared identities. Keep
                // that policy at this selected adapter, not native Eq/Ord.
                self.common_algebraic(
                    shared,
                    &crate::kernel::KernelTermImport::default().algebraic(native),
                )
            }
            // Constructors, matches and conditionals are not admitted here.
            // Refusal must not import all their fields, arms or branches.
            _ => false,
        }
    }

    fn common_algebraic(&mut self, a: &KernelTerm, b: &KernelTerm) -> bool {
        if a.ty() != b.ty() {
            return false;
        }
        if matches!(
            (a.node(), b.node()),
            (N::AlgebraicCall(_), N::AlgebraicCall(_))
        ) && !self.seen.insert((a.id(), b.id()))
        {
            return true;
        }
        match (a.node(), b.node()) {
            (N::Variable(a), N::Variable(b)) => a == b,
            (N::AlgebraicCall(a), N::AlgebraicCall(b)) => {
                a.name == b.name
                    && a.arguments.len() == b.arguments.len()
                    && a.arguments.iter().zip(&b.arguments).all(|(a, b)| {
                        self.call_argument(CallArgument::Shared(a), CallArgument::Shared(b))
                    })
            }
            (N::AlgebraicRead(a), N::AlgebraicRead(b)) => {
                let (am, ap) = a.parts();
                let (bm, bp) = b.parts();
                am.read_key() == bm.read_key() && self.shared_addresses(ap, bp)
            }
            _ => false,
        }
    }

    fn argument(&mut self, left: &A, right: &A) -> bool {
        match (left, right) {
            (A::SharedMachine(a), A::SharedMachine(b)) => {
                a.ty() == b.ty() && self.machine(a.operand_view(), b.operand_view())
            }
            (A::SharedMachine(a), A::Value(b)) | (A::Value(b), A::SharedMachine(a)) => {
                a.ty().program_type() == b.program_type()
                    && scalar(b).is_some_and(|b| {
                        self.machine_operands_at_boundary(a.operand_view(), b, false, [false, true])
                    })
            }
            (A::Value(a), A::Value(b)) => {
                if a.program_type() != b.program_type() {
                    return false;
                }
                match (scalar(a), scalar(b)) {
                    (Some(a), Some(b)) => self.machine_operands_at_boundary(a, b, false, [true; 2]),
                    _ => match (a, b) {
                        (ProgramValue::Void, ProgramValue::Void) => true,
                        (ProgramValue::Pointer(a), ProgramValue::Pointer(b)) => {
                            self.pointer_value(a, b)
                        }
                        _ => false,
                    },
                }
            }
            (
                A::ArrayRef {
                    point: am,
                    pointer: ap,
                    element_type: at,
                },
                A::ArrayRef {
                    point: bm,
                    pointer: bp,
                    element_type: bt,
                },
            ) => {
                at == bt
                    && am.as_ref().map(ProgramPoint::read_key)
                        == bm.as_ref().map(ProgramPoint::read_key)
                    && self.argument(&A::Value(ap.clone()), &A::Value(bp.clone()))
            }
            (A::Algebraic(a), A::Algebraic(b)) => self.algebraic(a, b),
            // Unsupported Integer payloads retain the existing alpha route;
            // written syntax is never collapsed to numeric observation keys.
            _ => false,
        }
    }
}

fn boolean_argument_word(root: &KernelTerm) -> Option<OldMachineTerm> {
    if let Some(value) = crate::kernel::BooleanOperandView::Shared(root).constant() {
        return Some(OldMachineTerm::bool_literal_word(
            MachineIntegerType::UInt8,
            value,
        ));
    }
    if root.ty() == &KernelType::Program(ProgramType::Bool)
        && let N::Variable(variable) = root.node()
    {
        return Some(OldMachineTerm::var(*variable));
    }
    None
}

fn numeric_call(view: Operand<'_>) -> Option<(&str, CallArguments<'_>)> {
    match view {
        Operand::Shared(root) => match root.node() {
            N::FloatCall(call) => Some((&call.name, CallArguments::Shared(&call.arguments))),
            N::Call { name, arguments }
                if matches!(root.ty(), KernelType::Program(ty)
                    if MachineIntegerType::from_program_type(*ty).is_some()) =>
            {
                Some((name, CallArguments::Shared(arguments)))
            }
            N::MachineObservationInput { observation, .. } => {
                let application = observation.captured_machine_application()?;
                Some((application.name(), CallArguments::Captured(application)))
            }
            _ => None,
        },
        Operand::Old(OldMachineTerm::ClickFunctionApplication { name, arguments }) => {
            Some((name, CallArguments::Native(arguments)))
        }
        _ => None,
    }
}

fn numeric_conversion(view: Operand<'_>) -> Option<((ProgramType, ProgramType), Operand<'_>)> {
    match view {
        Operand::Shared(root) => match root.node() {
            N::FloatConvert {
                source,
                destination,
                operand,
            } => Some(((*source, *destination), Operand::Shared(operand))),
            _ => None,
        },
        Operand::Old(OldMachineTerm::PureFunctionApplication { name, arguments }) => {
            let [operand] = arguments.as_slice() else {
                return None;
            };
            Some((
                crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)?,
                Operand::Old(operand),
            ))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::MachineCastSpelling;
    use crate::kernel::{KernelTermExport, VerificationSession};

    #[test]
    fn captured_uint64_certification_does_not_assemble_the_boxed_read() {
        use crate::kernel::{
            Address, ExecutionState, LoadKind, RetainedUInt64, WrittenMachineRead,
        };

        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_041_071));
        let at = point.clone().for_indexed_cell_read();
        let selected = WrittenMachineRead::named(at, Box::new(cell.clone()), LoadKind::Bits64);
        let exact =
            WrittenMachineRead::named(point.for_exact_read(), Box::new(cell), LoadKind::Bits64);
        let boxed = |read| {
            A::Value(ProgramValue::UInt64(
                RetainedUInt64::from_read(read).unwrap(),
            ))
        };
        let application = crate::kernel::SharedPureApplication::intern(
            "certificate_boxed_word".into(),
            vec![boxed(selected)],
        );
        let slot = CallArguments::Captured(&application).argument(0);
        let native = boxed(exact);
        assert!(!application.has_written_scalar_argument_output(0));
        let exports = KernelTermExport::machine_export_count();
        assert!(Comparison::default().call_argument(slot, CallArgument::Native(&native)));
        assert!(Comparison::default().width_call_argument(CallArgument::Native(&native), slot));
        let nonword = A::Value(ProgramValue::Void);
        assert!(!Comparison::default().width_call_argument(slot, CallArgument::Native(&nonword)));
        assert!(!application.has_written_scalar_argument_output(0));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn boxed_registered_uint64_certification_keeps_the_written_comparison_policy() {
        use crate::kernel::{
            Address, ExecutionState, LoadKind, RetainedUInt64, WrittenMachineRead,
        };
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_041_041));
        let selected = point.clone().for_indexed_cell_read();
        let read =
            |point, address| WrittenMachineRead::named(point, Box::new(address), LoadKind::Bits64);
        let a = read(selected, cell.clone());
        let b = read(point.clone().for_exact_read(), cell);
        let other = read(
            point.for_exact_read(),
            Address::symbolic(Variable(1_041_042)),
        );
        let left = RetainedUInt64::from_read(a.clone()).unwrap();
        let left_word = a.into_word();
        let exports = KernelTermExport::machine_export_count();
        for (read, expected) in [(b, true), (other, false)] {
            let right = RetainedUInt64::from_read(read.clone()).unwrap();
            let right_word = read.into_word();
            let left_view = Operand::Shared(left.operand_root());
            let right_view = Operand::Shared(right.operand_root());
            assert_eq!(
                Comparison::default().machine(Operand::Old(&left_word), Operand::Old(&right_word)),
                expected
            );
            for width in [false, true] {
                assert_eq!(
                    Comparison::default()
                        .machine_operands_at_boundary(left_view, right_view, width, [true; 2]),
                    expected
                );
                assert_eq!(
                    Comparison::default().machine_operands_at_boundary(
                        Operand::Old(&right_word),
                        left_view,
                        width,
                        [true; 2]
                    ),
                    expected
                );
            }
            assert!(
                matches!(right.operand_root().node().written_word_slot(), Some(WrittenWordSlot::Read(_, output)) if output.get().is_none())
            );
        }
        assert!(
            matches!(left.operand_root().node().written_word_slot(), Some(WrittenWordSlot::Read(_, output)) if output.get().is_none())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn imported_scalar_call_arguments_compare_through_borrowed_carriers() {
        let _session = VerificationSession::enter();
        let word = |bits| {
            A::Value(ProgramValue::Bool(OldMachineTerm::literal_word(
                MachineIntegerType::UInt8,
                bits,
            )))
        };
        let native = word(2);
        let imported = crate::kernel::KernelTermImport::default().argument(&native);
        let same = crate::kernel::KernelTermImport::default().argument(&native);
        let different = word(3);
        let retained = CallArgument::Shared(&imported);
        let compare = |a, b| Comparison::default().call_argument(a, b);
        assert!(compare(retained, CallArgument::Shared(&same)));
        assert!(compare(CallArgument::Native(&native), retained));
        assert!(!compare(retained, CallArgument::Native(&different)));
        assert!(!imported.has_cached_native_argument());
        assert!(!same.has_cached_native_argument());
    }

    #[test]
    fn shared_pointer_certification_preserves_complete_metadata_and_bounds_admission() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::{Address, IntegerTerm, ObjectTypeEvidence, Pointer, SubobjectBounds};
        let _session = VerificationSession::enter();
        let base = Pointer::new(
            Address::symbolic(Variable(999980)),
            ProgramType::Int32Pointer,
        );
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let bounds = SubobjectBounds::new(base.address().clone(), OldMachineTerm::constant(4));
        let values = vec![
            base.clone(),
            base.clone().with_type(ProgramType::VoidPointer),
            base.clone()
                .with_provenance(Address::symbolic(Variable(999979))),
            base.clone()
                .with_bounds_owner(Some(Address::symbolic(Variable(999978)))),
            base.clone().with_bounds(Some(bounds)),
            base.clone().with_bounds(Some(SubobjectBounds::new(
                base.address().clone(),
                OldMachineTerm::IntegerToMachine {
                    destination: MachineIntegerType::Int32,
                    value: IntegerTerm::Variable(Variable(999977)).into(),
                },
            ))),
            base.clone()
                .with_object_type_evidence(Some(ObjectTypeEvidence::parameter(
                    class.clone(),
                    3,
                    1,
                    false,
                ))),
            base.clone()
                .with_object_type_evidence(Some(ObjectTypeEvidence::parameter(class, 3, 2, false))),
            base.clone()
                .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Short))),
            base,
        ];
        let exports = KernelTermExport::machine_export_count();
        for a in &values {
            for b in &values {
                let expected = Comparison::default().pointer_value(a, b);
                let (ar, br) = (
                    KernelTerm::shared_pointer_value(a.shared().clone()),
                    KernelTerm::shared_pointer_value(b.shared().clone()),
                );
                let (an, bn) = (
                    A::Value(ProgramValue::Pointer(a.clone())),
                    A::Value(ProgramValue::Pointer(b.clone())),
                );
                for (a, b) in [
                    (CallArgument::Shared(&ar), CallArgument::Shared(&br)),
                    (CallArgument::Shared(&ar), CallArgument::Native(&bn)),
                    (CallArgument::Native(&an), CallArgument::Shared(&br)),
                ] {
                    assert_eq!(Comparison::default().call_argument(a, b), expected);
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // Shared bounds must not acquire the numeric identity shortcut.
        assert!(!Comparison::default().pointer_value(&values[5], &values[5]));
    }

    #[test]
    fn rewritten_widths_follow_the_written_certificate_admission() {
        use crate::kernel::MachineBinaryOp;
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let ty = KernelType::Program(ProgramType::Int32);
        let var = KernelTerm::variable(ty.clone(), Variable(999974));
        let one = KernelTerm::int32_literal(1);
        let guard = KernelTerm::boolean_comparison_raw(
            format,
            CompareRelation::LessEqual,
            [var.clone(), one.clone()],
        );
        let yes = KernelTerm::machine_if_shared(format, [guard, var.clone(), one.clone()]);
        let no = KernelTerm::integer_to_machine(
            format,
            KernelTerm::variable(KernelType::Integer, Variable(999973)),
        )
        .unwrap();
        let wrap = |value| KernelTerm::checked_call(ty.clone(), "width".into(), vec![value]);
        let trees = [
            var.clone(),
            one.clone(),
            yes.clone(),
            no.clone(),
            wrap(yes),
            wrap(no.clone()),
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [var, no]),
        ];
        let native: Vec<_> = trees
            .iter()
            .map(|root| KernelTermExport::machine(root).unwrap())
            .collect();
        // The oracle is the old width boundary, evaluated before measuring
        // the retained comparisons. Include both mixed orientations.
        let expected: Vec<Vec<_>> = native
            .iter()
            .map(|a| {
                native
                    .iter()
                    .map(|b| Comparison::default().machine(Operand::Old(a), Operand::Old(b)))
                    .collect()
            })
            .collect();
        assert!(expected[2][2]);
        assert!(!expected[3][3]);
        assert!(!expected[5][5]);
        assert!(!expected[6][6]);
        let exports = KernelTermExport::machine_export_count();
        for (i, a) in trees.iter().enumerate() {
            for (j, b) in trees.iter().enumerate() {
                for (a, b) in [
                    (Operand::Shared(a), Operand::Shared(b)),
                    (Operand::Old(&native[i]), Operand::Shared(b)),
                    (Operand::Shared(a), Operand::Old(&native[j])),
                ] {
                    assert_eq!(
                        Comparison::default().machine_operands(a, b, true),
                        expected[i][j],
                        "width pair {i}, {j}"
                    );
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_captured_pointer_certification_preserves_memory_state() {
        use crate::kernel::{Address, Pointer, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let changed = memory.clone().store(
            Address::null(),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        );
        let pointer = Pointer::new(
            Address::symbolic(Variable(999976)),
            ProgramType::Int32Pointer,
        );
        let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let shared = |memory: &SymbolicMemory| {
            KernelTerm::shared_array_reference(
                Some(crate::kernel::ProgramPoint::at(
                    &crate::kernel::intern_memory_ref(memory),
                )),
                root.clone(),
                ProgramType::Int32,
            )
        };
        let a = shared(&memory);
        for (memory, expected) in [(&memory, true), (&changed, false)] {
            let b = shared(memory);
            let native = A::ArrayRef {
                point: Some(crate::kernel::ProgramPoint::of_memory(memory)),
                pointer: ProgramValue::Pointer(pointer.clone()),
                element_type: ProgramType::Int32,
            };
            assert_eq!(
                Comparison::default()
                    .call_argument(CallArgument::Shared(&a), CallArgument::Shared(&b)),
                expected
            );
            assert_eq!(
                Comparison::default()
                    .call_argument(CallArgument::Shared(&a), CallArgument::Native(&native)),
                expected
            );
        }
    }

    #[test]
    fn certificate_reads_compare_the_selected_descriptor_without_caching_a_native_leaf() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory);
        let address = Address::symbolic(Variable(999971));
        let root = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            &address,
            LoadKind::Int32,
        )
        .unwrap();
        let changed = memory.clone().store(
            address.clone(),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        );
        for (point, cell, kind, expected) in [
            (point.clone(), address.clone(), LoadKind::Int32, true),
            (
                ProgramPoint::starting_at(&changed),
                address.clone(),
                LoadKind::Int32,
                false,
            ),
            (
                point.clone(),
                Address::symbolic(Variable(999970)),
                LoadKind::Int32,
                false,
            ),
            (point.clone(), address.clone(), LoadKind::UInt32, false),
        ] {
            let native = OldMachineTerm::read_named(point, cell, kind);
            for width in [false, true] {
                assert_eq!(
                    Comparison::default().machine_operands(
                        Operand::Shared(&root),
                        Operand::Old(&native),
                        width
                    ),
                    expected
                );
            }
        }
        assert!(!root.has_cached_machine_leaf());
    }

    #[test]
    fn float_literal_certification_keeps_its_written_carrier_and_cold_cache() {
        use crate::kernel::{KernelFloatType, KernelTermImport};
        let _session = VerificationSession::enter();
        let bits = 0x8000_0000;
        let signed = OldMachineTerm::constant(bits);
        let unsigned = OldMachineTerm::uint32_constant(bits);
        let root = KernelTermImport::default().float(KernelFloatType::Float32, &signed);
        let compare =
            |old| Comparison::default().machine(Operand::Shared(&root), Operand::Old(old));
        assert!(compare(&signed));
        assert!(!compare(&unsigned));
        assert!(!compare(&OldMachineTerm::constant(0)));
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn condition_certification_reads_the_selected_operands_without_exporting_the_guard() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let cell = Address::symbolic(Variable(999_762));
        let other_cell = Address::symbolic(Variable(999_763));
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let other_point = ProgramPoint::starting_at(&memory).for_exact_read();
        assert_ne!(point.read_version_id(), other_point.read_version_id());
        let format = MachineIntegerType::Int32;
        let guard = |word| {
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [word, KernelTerm::int32_literal(3)],
            ))
            .unwrap()
        };
        let selected = KernelTerm::shared_scalar_read_descriptor(
            format,
            &point,
            cell.shared(),
            LoadKind::Int32,
        );
        let expected = guard(selected.clone());
        let written = |point: &ProgramPoint, addr: &Address, kind| {
            OldMachineTerm::read_named(point.clone(), addr.clone(), kind)
        };
        let reference = written(&point, &cell, LoadKind::Int32);
        for (p, addr, kind, same) in [
            (&point, &cell, LoadKind::Int32, true),
            (&other_point, &cell, LoadKind::Int32, false),
            (&point, &other_cell, LoadKind::Int32, false),
            (&point, &cell, LoadKind::UInt32, false),
        ] {
            let input = written(p, addr, kind);
            assert_eq!(
                Comparison::default().machine(Operand::Old(&reference), Operand::Old(&input)),
                same
            );
            let candidate = guard(KernelTerm::owned_written_machine_operand(format, input));
            assert_eq!(conditions_equal(&expected, &candidate), same);
            assert!(!expected.root().unwrap().has_cached_machine_leaf());
            assert!(!candidate.root().unwrap().has_cached_machine_leaf());
            assert!(!selected.has_cached_machine_leaf());
        }
    }

    #[test]
    fn compound_width_call_checks_float_read_slots_before_export() {
        use crate::kernel::{KernelFloatType, ProgramPoint, SymbolicMemory};

        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let later = ProgramPoint::starting_at(&memory).for_exact_read();
        let cell = Address::symbolic(Variable(999_775));
        let other = Address::symbolic(Variable(999_776));
        let format = MachineIntegerType::Int32;
        let guard = |slot| {
            let word = KernelTerm::checked_call(
                KernelType::Program(ProgramType::Int32),
                "measured_width".into(),
                vec![slot],
            );
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessEqual,
                [word, KernelTerm::int32_literal(8)],
            ))
            .unwrap()
        };
        let integer = KernelTerm::variable(KernelType::Integer, Variable(999_777));
        let before = KernelTermExport::float_export_count();
        for (ty, other_ty) in [
            (KernelFloatType::Float32, KernelFloatType::Float64),
            (KernelFloatType::Float64, KernelFloatType::Float32),
        ] {
            let read = |ty, point: &ProgramPoint, cell: &Address| {
                KernelTerm::float_read(ty, point.clone(), cell.shared().clone())
            };
            let selected = read(ty, &first, &cell);
            let goal = guard(selected.clone());
            assert!(conditions_equal(&goal, &goal));
            for wrong in [
                read(ty, &later, &cell),
                read(ty, &first, &other),
                read(other_ty, &first, &cell),
                integer.clone(),
            ] {
                let wrong = guard(wrong);
                assert!(!conditions_equal(&goal, &wrong));
                assert!(!conditions_equal(&wrong, &goal));
            }
            assert!(!selected.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::float_export_count(), before);
    }

    #[test]
    fn compound_width_call_keeps_the_written_float_literal_cold() {
        use crate::kernel::{KernelFloatType, KernelTermImport};

        let _session = VerificationSession::enter();
        for (format, carrier, other_carrier, bits) in [
            (
                KernelFloatType::Float32,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                0x8000_0000,
            ),
            (
                KernelFloatType::Float64,
                MachineIntegerType::UInt64,
                MachineIntegerType::Int64,
                0x8000_0000_0000_0000,
            ),
        ] {
            let word = OldMachineTerm::literal_word(carrier, bits);
            let root = KernelTermImport::default().float(format, &word);
            let native = |word| A::Value(format.value(word));
            let written = native(word);
            let compare = |value: &A| {
                let retained = CallArgument::Shared(&root);
                let old = CallArgument::Native(value);
                let expected = Comparison::default().argument(&written, value);
                assert_eq!(
                    Comparison::default().width_call_argument(retained, old),
                    expected
                );
                assert_eq!(
                    Comparison::default().width_call_argument(old, retained),
                    expected
                );
                expected
            };
            let exports = KernelTermExport::float_export_count();
            assert!(compare(&written));
            assert!(!compare(&native(OldMachineTerm::literal_word(
                other_carrier,
                bits
            ))));
            assert!(!compare(&native(OldMachineTerm::literal_word(carrier, 0))));
            assert!(!root.has_cached_native_argument());
            assert_eq!(exports, KernelTermExport::float_export_count());
        }
    }

    #[test]
    fn compound_comparison_replay_checks_operand_order_and_refuses_unadmitted_children() {
        use crate::kernel::{Address, KernelMemoryRead, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let cell = Address::symbolic(Variable(999765));
        let memory = SymbolicMemory::new();
        let index =
            |point| KernelMemoryRead::at(point, &cell).scalar_operand(format, LoadKind::Int32);
        let read = index(ProgramPoint::starting_at(&memory).for_exact_read());
        let other = index(ProgramPoint::starting_at(&memory).for_exact_read());
        let var = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999766));
        let sum = |left, right| {
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [left, right])
        };
        let guard = |word| {
            StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessEqual,
                [word, KernelTerm::int32_literal(8)],
            ))
            .unwrap()
        };
        let original = guard(sum(read.clone(), var.clone()));
        let unsupported = KernelTerm::integer_to_machine(
            format,
            KernelTerm::variable(KernelType::Integer, Variable(999767)),
        )
        .unwrap();
        let refused = guard(sum(read.clone(), unsupported));
        let count = KernelTermExport::machine_export_count();
        assert!(conditions_equal(&original, &original));
        assert!(!conditions_equal(
            &original,
            &guard(sum(other.clone(), var.clone()))
        ));
        assert!(!conditions_equal(&original, &guard(sum(var, read.clone()))));
        assert!(!conditions_equal(&refused, &refused));
        assert_eq!(KernelTermExport::machine_export_count(), count);
        assert!(!original.root().unwrap().has_cached_machine_leaf());
        assert!(!refused.root().unwrap().has_cached_machine_leaf());
        assert!(!read.has_cached_native_argument());
        assert!(!other.has_cached_native_argument());
    }

    #[test]
    fn float_read_certification_keeps_the_selected_point_and_cold_native_cache() {
        use crate::kernel::{Address, KernelFloatType, LoadKind, ProgramPoint, SymbolicMemory};
        let _session = VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let cell = Address::symbolic(Variable(999969));
        let read = KernelTerm::float_read(
            KernelFloatType::Float32,
            point.clone(),
            cell.shared().clone(),
        );
        for (address, kind, expected) in [
            (cell.clone(), LoadKind::Float32, true),
            (cell.clone(), LoadKind::Float64, false),
            (Address::null(), LoadKind::Float32, false),
        ] {
            let old = OldMachineTerm::read_named(point.clone(), address, kind);
            assert_eq!(
                Comparison::default().machine(Operand::Shared(&read), Operand::Old(&old)),
                expected
            );
        }
        assert!(!read.has_cached_native_argument());
    }

    #[test]
    fn float_read_certification_distinguishes_selected_points_at_both_widths() {
        use crate::kernel::{
            Address, KernelFloatType, KernelTermNode, LoadKind, ProgramPoint, SymbolicMemory,
        };

        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let first = ProgramPoint::starting_at(&memory).for_exact_read();
        let second = ProgramPoint::starting_at(&memory).for_exact_read();
        assert_ne!(first.read_version_id(), second.read_version_id());
        let cell = Address::symbolic(Variable(999970));
        for (format, wrong_kind) in [
            (KernelFloatType::Float32, LoadKind::Float64),
            (KernelFloatType::Float64, LoadKind::Float32),
        ] {
            for (selected, other) in [(&first, &second), (&second, &first)] {
                let read = KernelTerm::float_read(format, selected.clone(), cell.shared().clone());
                let KernelTermNode::FloatRead(descriptor) = read.node() else {
                    panic!("a retained floating read");
                };
                assert_eq!(
                    descriptor.parts().0.read_version_id(),
                    selected.read_version_id()
                );
                let kind = format.load_kind();
                for (at, address, written_kind, expected) in [
                    (selected, cell.clone(), kind, true),
                    (other, cell.clone(), kind, false),
                    (selected, cell.clone(), wrong_kind, false),
                    (selected, Address::null(), kind, false),
                ] {
                    let old = OldMachineTerm::read_named(at.clone(), address, written_kind);
                    assert_eq!(
                        Comparison::default().machine(Operand::Shared(&read), Operand::Old(&old)),
                        expected,
                        "{format:?} at {at:?} as {written_kind:?}",
                    );
                }
                assert!(!read.has_cached_native_argument());
                assert!(!read.has_cached_machine_leaf());
            }
        }
    }

    #[test]
    fn shared_algebraic_read_certification_preserves_address_and_state_identity() {
        use crate::kernel::{Address, AlgebraicTermNode, AlgebraicType, SymbolicMemory};
        let _session = VerificationSession::enter();
        let memory = crate::kernel::intern_memory_ref(&SymbolicMemory::new());
        let changed = crate::kernel::intern_memory_ref(&memory.memory().clone().store(
            Address::null(),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        ));
        let pointer = Address::symbolic(Variable(999974));
        let other = Address::symbolic(Variable(999973));
        let ty = AlgebraicType::parameter("T".into());
        let root = KernelTerm::algebraic_read(
            ty.clone(),
            crate::kernel::ProgramPoint::at(&memory),
            pointer.shared().clone(),
        );
        for (state, address, expected) in [
            (&memory, &pointer, true),
            (&changed, &pointer, false),
            (&memory, &other, false),
        ] {
            let right = KernelTerm::algebraic_read(
                ty.clone(),
                crate::kernel::ProgramPoint::at(state),
                address.shared().clone(),
            );
            let native = AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::MemoryLoad {
                    point: crate::kernel::ProgramPoint::at(&state.clone()),
                    pointer: Box::new(address.clone()),
                },
            };
            assert_eq!(
                Comparison::default().common_algebraic(&root, &right),
                expected
            );
            assert_eq!(
                Comparison::default().mixed_algebraic(&root, &native),
                expected
            );
        }
    }

    #[test]
    fn shared_pointer_opaque_indices_keep_the_native_refusal() {
        use crate::kernel::{
            Address, IntegerTerm, KernelAddressOffset, Pointer, SharedAddress, SharedPointer,
        };
        let _session = VerificationSession::enter();
        let native = OldMachineTerm::PureFunctionApplication {
            name: "opaque_index".into(),
            arguments: vec![OldMachineTerm::IntegerToMachine {
                destination: MachineIntegerType::Int32,
                value: IntegerTerm::Variable(Variable(999975)).into(),
            }],
        };
        let index = KernelTerm::retained_native_machine_operand(MachineIntegerType::Int32, &native);
        assert!(matches!(index.node(), N::WrittenMachine(_)));
        let base = Pointer::new(Address::null(), ProgramType::Int32Pointer).into_shared();
        let mut value = base.node().clone();
        value.address = SharedAddress::new(
            value.address.block(),
            KernelAddressOffset::Int32Scaled {
                value: index,
                byte_width: 4,
            }
            .into_shared()
            .unwrap(),
        );
        value.provenance = value.address.clone();
        let root = KernelTerm::shared_pointer_value(SharedPointer::new(value));
        assert!(
            !Comparison::default()
                .call_argument(CallArgument::Shared(&root), CallArgument::Shared(&root))
        );
    }

    #[test]
    fn boolean_argument_certification_keeps_literal_raw_word_and_logical_admission() {
        let _session = VerificationSession::enter();
        let mut cases = Vec::new();
        for condition in [
            crate::kernel::StoredConditionTerm::constant(false),
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [
                    &OldMachineTerm::var(Variable(999983)),
                    &OldMachineTerm::constant(4),
                ],
            ),
        ] {
            let root = condition.kernel_operand();
            let native = A::Value(ProgramValue::Bool(OldMachineTerm::bool_cast_stored(
                MachineIntegerType::UInt8,
                condition,
            )));
            cases.push((root, native));
        }
        let binder = crate::kernel::StoredConditionTerm::variable(Variable(999983));
        cases.push((
            binder.kernel_operand(),
            A::Value(ProgramValue::of_stored_bool(binder)),
        ));
        let conditional = crate::kernel::StoredConditionTerm::boolean_if_raw(
            crate::kernel::StoredConditionTerm::variable(Variable(999983)),
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::constant(false),
        );
        cases.push((
            conditional.kernel_operand(),
            A::Value(ProgramValue::of_stored_bool(conditional)),
        ));
        cases.push((
            KernelTerm::variable(KernelType::Program(ProgramType::Bool), Variable(999983)),
            A::Value(ProgramValue::Bool(OldMachineTerm::var(Variable(999983)))),
        ));
        let raw = A::Value(ProgramValue::Bool(OldMachineTerm::literal_word(
            MachineIntegerType::UInt8,
            2,
        )));
        cases.push((
            crate::kernel::KernelTermImport::default().argument(&raw),
            raw,
        ));
        for (root, native) in cases {
            let expected = Comparison::default().argument(&native, &native);
            let exports = KernelTermExport::machine_export_count();
            for (left, right) in [
                (CallArgument::Shared(&root), CallArgument::Native(&native)),
                (CallArgument::Native(&native), CallArgument::Shared(&root)),
                (CallArgument::Shared(&root), CallArgument::Shared(&root)),
            ] {
                assert_eq!(Comparison::default().call_argument(left, right), expected);
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn mixed_algebraic_call_certification_preserves_imported_argument_identity() {
        use crate::kernel::{AlgebraicTermNode, AlgebraicType, IntegerTerm};
        let _session = VerificationSession::enter();
        let native = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("T".into()),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "identity_boundary".into(),
                arguments: vec![A::Value(ProgramValue::Int32(
                    OldMachineTerm::IntegerToMachine {
                        destination: MachineIntegerType::Int32,
                        value: IntegerTerm::Variable(Variable(999982)).into(),
                    },
                ))],
            },
        };
        let shared = crate::kernel::KernelTermImport::default().algebraic(&native);
        // The existing mixed route uses common argument identity; the native
        // syntax route still refuses this conversion. Consolidation keeps both.
        assert!(!algebraic_equal(&native, &native));
        assert!(Comparison::default().mixed_algebraic(&shared, &native));
    }

    #[test]
    fn retained_numeric_calls_keep_native_admission_without_argument_exports() {
        let _session = VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(999984));
        for argument in [
            A::Value(ProgramValue::Float32(variable.clone())),
            A::Value(ProgramValue::Float64(variable.clone())),
            A::Value(ProgramValue::Float32(
                crate::kernel::KernelFloatType::Float32.written_negate(&variable),
            )),
        ] {
            let native = OldMachineTerm::ClickFunctionApplication {
                name: "numeric_boundary".into(),
                arguments: vec![argument],
            };
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            assert!(matches!(root.node(), N::Call { .. }));
            let expected =
                Comparison::default().machine(Operand::Old(&native), Operand::Old(&native));
            let exports = KernelTermExport::float_export_count();
            for (left, right) in [
                (Operand::Shared(&root), Operand::Old(&native)),
                (Operand::Old(&native), Operand::Shared(&root)),
            ] {
                assert_eq!(Comparison::default().machine(left, right), expected);
            }
            assert_eq!(KernelTermExport::float_export_count(), exports);
        }
    }

    #[test]
    fn mixed_observation_certification_keeps_its_native_call_cold() {
        use crate::kernel::{IntegerTerm, SharedIntegerTerm, SharedMachineIntegerTerm};

        let _session = VerificationSession::enter();
        let make_call = |first, arity| OldMachineTerm::ClickFunctionApplication {
            name: "observed_certification".into(),
            arguments: std::iter::once(A::Value(ProgramValue::Int32(OldMachineTerm::constant(
                first,
            ))))
            .chain((1..arity).map(|_| A::Integer(IntegerTerm::constant_i64(7).into())))
            .collect(),
        };
        let mut costs = Vec::new();
        for arity in [2, 32, 256] {
            let source = make_call(17, arity);
            let other = make_call(19, arity);
            let observation =
                SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, source.clone());
            let application = observation.captured_machine_application().unwrap().clone();
            let integer: SharedIntegerTerm = IntegerTerm::Machine(observation).into();
            let root = &integer.root().children()[0];
            let observed = Operand::Shared(root);
            for width in [false, true] {
                for (left, right) in [
                    (observed, Operand::Old(&other)),
                    (Operand::Old(&other), observed),
                ] {
                    let (admitted, work) =
                        crate::instrumentation::measure_deterministic_work(|| {
                            Comparison::default().machine_operands(left, right, width)
                        });
                    assert!(!admitted);
                    costs.push(work);
                }
                let written = Operand::Old(&source);
                let expected = Comparison::default().machine_operands(written, written, width);
                assert_eq!(
                    Comparison::default().machine_operands(observed, written, width),
                    expected
                );
            }
            assert!(!application.has_native_call_output());
        }
        assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
    }

    #[test]
    fn mixed_observation_certification_borrows_the_selected_match() {
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, AlgebraicValue, AlgebraicValueType, BindingNames,
            IntegerTerm, KernelMatch, SharedIntegerTerm,
        };

        let _session = VerificationSession::enter();
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
                format.program_type(),
            )]);
            let call = |binding| OldMachineTerm::ClickFunctionApplication {
                name: "certify_match_slot".into(),
                arguments: vec![
                    A::Value(format.value_from_term(OldMachineTerm::AlgebraicMatch {
                        scrutinee: Box::new(scrutinee.clone()),
                        arms: vec![AlgebraicBitvectorMatchArm {
                            variant: "Arm".into(),
                            bindings: vec![AlgebraicValue::Program(
                                format.value_from_term(OldMachineTerm::var(binding)),
                            )],
                            binding_names: BindingNames::written(&["field".into()]),
                            body: OldMachineTerm::var(binding),
                        }],
                    })),
                    A::Value(ProgramValue::bool_constant(true)),
                ],
            };
            let written = call(Variable(999_985));
            let changed = call(Variable(999_986));
            let stored =
                SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, written.clone());
            let application = stored.captured_machine_application().unwrap().clone();
            assert!(application.retained_match_argument(0).is_some());
            let observation: SharedIntegerTerm = IntegerTerm::Machine(stored).into();
            let retained = Operand::Shared(&observation.root().children()[0]);
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            for width in [false, true] {
                for (call, expected) in [(&written, true), (&changed, false)] {
                    let old = Operand::Old(call);
                    assert_eq!(
                        Comparison::default().machine_operands(Operand::Old(&written), old, width),
                        expected,
                    );
                    assert_eq!(
                        Comparison::default().machine_operands(retained, old, width),
                        expected,
                    );
                    assert_eq!(
                        Comparison::default().machine_operands(old, retained, width),
                        expected,
                    );
                }
            }
            assert!(!application.has_native_call_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        }
    }

    #[test]
    fn retained_float_conversions_keep_native_certification_admission() {
        let _session = VerificationSession::enter();
        let variable = OldMachineTerm::var(Variable(999985));
        for source in [
            variable.clone(),
            OldMachineTerm::opaque_conversion("c_float64_to_float32", variable.clone()),
            crate::kernel::KernelFloatType::Float32.written_negate(&variable),
        ] {
            let native = OldMachineTerm::opaque_conversion("c_float32_to_int32", source);
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            let expected =
                Comparison::default().machine(Operand::Old(&native), Operand::Old(&native));
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                Comparison::default().machine(Operand::Shared(&root), Operand::Old(&native)),
                expected
            );
            assert_eq!(
                Comparison::default().machine(Operand::Old(&native), Operand::Shared(&root)),
                expected
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    fn retained_leaf(value: u32) -> KernelTerm {
        KernelTerm::retained_native_machine_operand(
            MachineIntegerType::UInt64,
            &OldMachineTerm::ClickFunctionApplication {
                name: "strict_leaf".into(),
                arguments: vec![A::Value(ProgramValue::Int32(OldMachineTerm::constant(
                    value,
                )))],
            },
        )
    }
    fn condition(argument: KernelTerm) -> StoredConditionTerm {
        condition_with_operator(
            argument,
            MachineIntegerType::UInt8,
            CompareRelation::LessEqual,
        )
    }

    fn condition_with_operator(
        argument: KernelTerm,
        format: MachineIntegerType,
        relation: CompareRelation,
    ) -> StoredConditionTerm {
        let left = OldMachineTerm::literal_word(MachineIntegerType::UInt8, 48);
        let right = OldMachineTerm::ClickFunctionApplication {
            name: "strict_digit".into(),
            arguments: vec![A::SharedMachine(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, argument)
                    .unwrap(),
            )],
        };
        StoredConditionTerm::from_written_machine_comparison(format, relation, [&left, &right])
    }

    fn algebraic_call(argument: AlgebraicTerm, name: &str) -> AlgebraicTerm {
        let application = crate::kernel::SharedPureApplication::intern(
            "retained_length".into(),
            vec![A::algebraic(argument.clone())],
        );
        let root = crate::kernel::KernelTermImport::default()
            .machine_call(MachineIntegerType::UInt64, &application);
        AlgebraicTerm {
            algebraic_type: argument.algebraic_type.clone(),
            node: crate::kernel::AlgebraicTermNode::PureFunctionApplication {
                name: name.into(),
                arguments: vec![
                    A::algebraic(argument),
                    A::SharedMachine(
                        SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt64, root)
                            .unwrap(),
                    ),
                ],
            },
        }
    }

    #[test]
    fn algebraic_call_certification_ignores_allocation_but_keeps_written_inputs() {
        use crate::kernel::{Address, AlgebraicTermNode, AlgebraicType, SymbolicMemory, Variable};
        let _session = VerificationSession::enter();
        let ty = AlgebraicType::parameter("T".into());
        let variable = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(995950)),
        };
        let left = algebraic_call(variable.clone(), "wrap");
        let right = algebraic_call(variable.clone(), "wrap");
        // Structural argument imports now reuse the same call root; no fresh
        // generic argument wrapper separates these identical producers.
        assert_eq!(left, right);
        let claim = |value: AlgebraicTerm| {
            Proposition::Equal(
                Term::Algebraic(value.into()),
                Term::Algebraic(variable.clone().into()),
            )
        };
        let exports = KernelTermExport::machine_export_count();
        assert!(algebraic_equal(&left, &right));
        assert!(propositions_alpha_equivalent(
            &claim(left.clone()),
            &claim(right)
        ));
        assert!(!algebraic_equal(
            &left,
            &algebraic_call(variable.clone(), "other")
        ));
        let changed = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(995951)),
        };
        assert!(!algebraic_equal(&left, &algebraic_call(changed, "wrap")));
        let memory = SymbolicMemory::new();
        let other = memory
            .clone()
            .store(Address::null(), ProgramValue::Int32(1u32.into()));
        let read = |memory: &SymbolicMemory| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::MemoryLoad {
                point: crate::kernel::ProgramPoint::at(&crate::kernel::intern_memory_ref(memory)),
                pointer: Box::new(Address::null()),
            },
        };
        assert!(!algebraic_equal(
            &algebraic_call(read(&memory), "wrap"),
            &algebraic_call(read(&other), "wrap")
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn fresh_retained_payloads_have_one_written_certification_syntax() {
        let _session = VerificationSession::enter();
        let left = condition(retained_leaf(7));
        let right = condition(retained_leaf(7));
        assert_ne!(left, right, "exercise distinct producer IDs");
        let exports = KernelTermExport::machine_export_count();
        assert!(conditions_equal(&left, &right));
        let left = Proposition::condition_is(left, true);
        let right = Proposition::condition_is(right, true);
        assert!(propositions_alpha_equivalent(&left, &right));
        let lines = crate::kernel::fact_stability::capture(|| {
            crate::kernel::fact_stability::compare(
                "retained syntax",
                &left,
                &crate::kernel::fact_stability::FactFree::Term(right),
            );
        });
        assert!(lines.is_empty(), "{lines:?}");
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    #[test]
    fn retained_syntax_rejects_changed_payload_operator_and_written_format() {
        let _session = VerificationSession::enter();
        assert!(!conditions_equal(
            &condition(retained_leaf(7)),
            &condition(retained_leaf(8))
        ));
        let binary = |operator| {
            KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                operator,
                [retained_leaf(7), retained_leaf(9)],
            )
        };
        assert!(!conditions_equal(
            &condition(binary(MachineBinaryOp::Add)),
            &condition(binary(MachineBinaryOp::Subtract))
        ));
        let left = condition(retained_leaf(7));
        for (format, relation) in [
            (MachineIntegerType::Int8, CompareRelation::LessEqual),
            (MachineIntegerType::UInt8, CompareRelation::LessThan),
        ] {
            let right = condition_with_operator(retained_leaf(7), format, relation);
            assert!(!conditions_equal(&left, &right));
        }
    }
    #[test]
    fn retained_syntax_keeps_states_and_pointer_qualifiers_exact() {
        let _session = VerificationSession::enter();
        let memory = crate::kernel::SymbolicMemory::new();
        let changed = memory.clone().store(
            crate::kernel::Address::null(),
            ProgramValue::Int32(OldMachineTerm::constant(1)),
        );
        let read = |memory: &crate::kernel::SymbolicMemory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                Box::new(crate::kernel::Address::null()),
                crate::kernel::LoadKind::Int32,
            )
        };
        assert!(
            !Comparison::default()
                .machine(Operand::Old(&read(&memory)), Operand::Old(&read(&changed)))
        );
        let pointer = crate::kernel::Pointer::new(
            crate::kernel::Address::null(),
            crate::kernel::ProgramType::Int32Pointer,
        );
        let qualified = pointer.clone().with_declared_object_class(Some(
            crate::kernel::effective_type::CAccessClass::Scalar(
                crate::kernel::effective_type::CScalarClass::Int,
            ),
        ));
        assert!(!Comparison::default().argument(
            &A::Value(ProgramValue::Pointer(pointer)),
            &A::Value(ProgramValue::Pointer(qualified))
        ));
    }
    #[test]
    fn retained_syntax_preserves_argument_order_and_cast_spelling() {
        let _session = VerificationSession::enter();
        let call = |a, b| OldMachineTerm::ClickFunctionApplication {
            name: "ordered_call".into(),
            arguments: vec![a, b],
        };
        let argument = |value| {
            A::SharedMachine(
                SharedMachineIntegerTerm::from_shared(
                    MachineIntegerType::UInt64,
                    retained_leaf(value),
                )
                .unwrap(),
            )
        };
        let left = call(argument(7), argument(9));
        let right = call(argument(9), argument(7));
        assert!(!Comparison::default().machine(Operand::Old(&left), Operand::Old(&right)));
        let cast = |encoding, source, destination| {
            KernelTerm::machine_cast_shared(
                encoding,
                source,
                destination,
                KernelTerm::retained_native_machine_operand(
                    source,
                    &OldMachineTerm::var(crate::kernel::Variable(711)),
                ),
            )
        };
        let generic = cast(
            MachineCastSpelling::Generic,
            MachineIntegerType::UInt32,
            MachineIntegerType::UInt64,
        );
        let legacy = cast(
            MachineCastSpelling::UInt64From32,
            MachineIntegerType::UInt32,
            MachineIntegerType::UInt64,
        );
        let source = cast(
            MachineCastSpelling::Generic,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt64,
        );
        let destination = cast(
            MachineCastSpelling::Generic,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        );
        for different in [&legacy, &source, &destination] {
            assert!(
                !Comparison::default()
                    .machine(Operand::Shared(&generic), Operand::Shared(different))
            );
        }
        assert!(
            Comparison::default().machine(Operand::Shared(&generic), Operand::Shared(&generic))
        );
    }

    #[test]
    fn conditional_certificate_checks_each_branch_and_guard_producer() {
        use crate::kernel::{KernelTermExport, KernelType, Variable, VerificationSession};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = |id| KernelTerm::variable(KernelType::Bool, Variable(id));
        let choice = |guard, yes, no| {
            KernelTerm::machine_if_shared(
                format,
                [
                    guard,
                    KernelTerm::int32_literal(yes),
                    KernelTerm::int32_literal(no),
                ],
            )
        };
        let first = choice(variable(998709), 7, 9);
        let exports = KernelTermExport::machine_export_count();
        for (guard, yes, no) in [(998710, 7, 9), (998709, 8, 9), (998709, 7, 8)] {
            let changed = choice(variable(guard), yes, no);
            assert!(
                !Comparison::default().machine(Operand::Shared(&first), Operand::Shared(&changed))
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_syntax_preserves_captured_and_pointer_index_states() {
        use crate::kernel::{
            Address, AddressOffset, LoadKind, Pointer, ProgramType, SymbolicMemory, Variable,
        };
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let other = memory.clone().store(
            Address::null(),
            ProgramValue::Int32(OldMachineTerm::constant(5)),
        );
        let pointer = |retained_state: &SymbolicMemory| {
            Pointer::new(
                Address::new(
                    "indexed".into(),
                    AddressOffset::int32_scaled(
                        SharedMachineIntegerTerm::index(
                            MachineIntegerType::Int32,
                            OldMachineTerm::read_named(
                                ProgramPoint::at(
                                    &(crate::kernel::intern_memory_ref(retained_state)),
                                ),
                                Box::new(Address::symbolic(Variable(712))),
                                LoadKind::Int32,
                            ),
                        ),
                        4,
                    ),
                ),
                ProgramType::Int32Pointer,
            )
        };
        let captured = |retained_state: &SymbolicMemory, address| A::ArrayRef {
            point: Some(ProgramPoint::of_memory(retained_state)),
            pointer: ProgramValue::Pointer(address),
            element_type: ProgramType::Int32,
        };
        let left = captured(&memory, pointer(&memory));
        assert!(Comparison::default().argument(&left, &captured(&memory, pointer(&memory))));
        assert!(!Comparison::default().argument(&left, &captured(&other, pointer(&memory))));
        assert!(!Comparison::default().argument(&left, &captured(&memory, pointer(&other))));
    }

    #[test]
    fn retained_syntax_preserves_unchecked_evidence_and_hidden_declaration_class() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::{Address, ObjectTypeEvidence, Pointer, ProgramType};
        let _session = VerificationSession::enter();
        let base = Pointer::new(Address::null(), ProgramType::Int32Pointer);
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let evidence = |fingerprint| ObjectTypeEvidence {
            class: class.clone(),
            checked: false,
            premise_fingerprint: fingerprint,
            premises: Default::default(),
        };
        let a = base.clone().with_object_type_evidence(Some(evidence(1)));
        let b = base.clone().with_object_type_evidence(Some(evidence(2)));
        assert_eq!(a.object_type_evidence(), b.object_type_evidence());
        assert_eq!(a.object_class(), b.object_class());
        assert!(!Comparison::default().pointer_value(&a, &b));
        let checked = ObjectTypeEvidence::from(class);
        let a = base
            .clone()
            .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Short)))
            .with_object_type_evidence(Some(checked.clone()));
        let b = base
            .with_declared_object_class(Some(CAccessClass::Scalar(CScalarClass::Long)))
            .with_object_type_evidence(Some(checked));
        assert_eq!(a.object_origin_evidence(), b.object_origin_evidence());
        assert_eq!(a.object_class(), b.object_class());
        assert!(!Comparison::default().pointer_value(&a, &b));
        assert!(Comparison::default().pointer_value(&a, &a.clone()));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../../scaling_tests/kernel/api/contract_certification/retained_syntax.rs");
    }
}

#[cfg(test)]
mod float_call_tests {
    use super::*;
    #[test]
    fn float_calls_keep_native_certification_admission_without_exports() {
        let _session = crate::kernel::VerificationSession::enter();
        for argument in [
            A::Value(ProgramValue::Bool(OldMachineTerm::var(Variable(1008213)))),
            A::Value(ProgramValue::Bool(OldMachineTerm::literal_word(
                MachineIntegerType::UInt8,
                1,
            ))),
            A::Value(ProgramValue::Bool(OldMachineTerm::uint32_constant(1))),
            A::Value(ProgramValue::Float32(OldMachineTerm::var(Variable(
                1008210,
            )))),
            A::Integer(crate::kernel::IntegerTerm::Variable(Variable(1008211)).into()),
            A::Value(ProgramValue::Float32(
                crate::kernel::KernelFloatType::Float32
                    .written_negate(&OldMachineTerm::var(Variable(1008212))),
            )),
        ] {
            let native = OldMachineTerm::opaque_conversion(
                "c_float32_to_int32",
                OldMachineTerm::ClickFunctionApplication {
                    name: "float_certification".into(),
                    arguments: vec![argument],
                },
            );
            let root = crate::kernel::KernelTermImport::default()
                .machine(MachineIntegerType::Int32, &native);
            let expected =
                Comparison::default().machine(Operand::Old(&native), Operand::Old(&native));
            let exports = crate::kernel::KernelTermExport::float_export_count();
            assert_eq!(
                Comparison::default().machine(Operand::Shared(&root), Operand::Old(&native)),
                expected
            );
            assert_eq!(
                Comparison::default().machine(Operand::Old(&native), Operand::Shared(&root)),
                expected
            );
            assert_eq!(
                crate::kernel::KernelTermExport::float_export_count(),
                exports
            );
        }
    }
}
