//! Expression results retain produced machine DAGs across deferred evaluation.
//! Native inputs and unmigrated sorts cross an explicit compatibility boundary;
//! there is no implicit dereference or cached parallel expression tree.
use super::*;

pub(in crate::kernel) use crate::kernel::execution_value::ExecutionValue as SpecValue;

impl SpecValue {
    pub(in crate::kernel) fn program_truth_claim(&self) -> ExecutionResult<Proposition> {
        if matches!(self, Self::Shared(_))
            && let Some(truth) = self.boolean()
        {
            return Ok(crate::kernel::BooleanOperandView::Shared(&truth).truth_claim(true));
        }
        let float = match self {
            Self::Native(value) => FloatOperandView::from_value(value.numeric_value()),
            Self::Shared(root) => FloatOperandView::from_shared(root),
        };
        if let Some(float) = float {
            let zero = StoredConditionTerm::from_root(float.program_zero_test())
                .expect("logical float classification");
            return Ok(Proposition::condition_is(zero, false));
        }
        if let Some((format, MachineOperandView::Shared(word))) = self.written_machine() {
            let view = MachineOperandView::Shared(word);
            let bits = format.format().bits();
            if bits != 128
                && let Some((_, truth)) = view.boolean_conversion()
            {
                return Ok(truth.producer_view().truth_claim(true));
            }
            let is_zero = if bits == 128 {
                IntegerComparisonOperator::Equal.condition(
                    self.observe().ok_or(ExecutionLimit::Paths)?,
                    IntegerTerm::constant_i64(0),
                )
            } else {
                // C word equality files both 32-bit carriers at Int32 and
                // both 64-bit carriers at Int64. Its zero keeps its spelling.
                let comparison = if bits == 32 {
                    MachineIntegerType::Int32
                } else {
                    format
                };
                let zero = KernelTerm::machine_word(comparison, 0);
                let constant = match bits {
                    32 => view.word32_constant().map(|n| n == 0),
                    64 => view
                        .uint64_constant()
                        .map(|n| n == 0)
                        .or_else(|| view.int64_constant().map(|n| n == 0)),
                    _ => None,
                };
                constant.map_or_else(
                    || {
                        StoredConditionTerm::from_root(KernelTerm::boolean_comparison(
                            comparison,
                            CompareRelation::Equal,
                            [word.clone(), zero],
                        ))
                        .expect("machine equality is Boolean")
                    },
                    StoredConditionTerm::constant,
                )
            };
            return Ok(is_zero.negated().producer_view().truth_claim(true));
        }
        if let Some((format, MachineOperandView::Old(word))) = self.written_machine()
            && self.shared().is_some()
        {
            let value = format
                .value_from_term(word.clone())
                .ok_or(ExecutionLimit::Paths)?;
            return Ok(StoredConditionTerm::nonzero_test(&value)
                .ok_or(ExecutionLimit::Paths)?
                .producer_view()
                .truth_claim(true));
        }
        Ok(
            StoredConditionTerm::nonzero_test(self.native().numeric_value())
                .ok_or(ExecutionLimit::Paths)?
                .producer_view()
                .truth_claim(true),
        )
    }

    pub(in crate::kernel) fn conditional(
        proposition: &Proposition,
        then_value: &Self,
        else_value: &Self,
        retain: bool,
    ) -> ExecutionResult<Option<Self>> {
        let preserve_equal_arms = retain
            && matches!(
                then_value.program_type(),
                ProgramType::Bool
                    | ProgramType::Int32
                    | ProgramType::UInt32
                    | ProgramType::Int64
                    | ProgramType::UInt64
            );
        if !preserve_equal_arms && then_value == else_value {
            return Ok(Some(if retain {
                then_value
                    .clone()
                    .retain_pointer_result()
                    .retain_algebraic_result()
                    .retain_float_result()
                    .retain_boolean_result()
            } else {
                then_value.clone()
            }));
        }
        let is_bool = |value: &Self| value.program_type() == ProgramType::Bool;
        if (is_bool(then_value) && else_value.machine().is_some())
            || (is_bool(else_value) && then_value.machine().is_some())
        {
            return Err(ExecutionLimit::MixedBoolArms);
        }
        // Native equality selects the complete left payload, including pointer
        // declaration metadata omitted from equality.
        let same_native_value = || {
            use crate::kernel::execution_value::storage_keys::ProgramStorageKey;
            ProgramStorageKey::for_value(then_value) == ProgramStorageKey::for_value(else_value)
        };
        if let (Some((left_format, left)), Some((right_format, right))) =
            (then_value.machine(), else_value.machine())
        {
            let Some(format) = conditional_machine_format(left_format, right_format) else {
                return Ok(None);
            };
            if !retain && left_format == right_format && same_native_value() {
                return Ok(Some(then_value.clone()));
            }
            let Some((condition, expected)) = conditional_guard(proposition) else {
                return Ok((then_value == else_value).then(|| then_value.clone()));
            };
            let left = KernelTerm::retained_machine_operand(format, left);
            let right = KernelTerm::retained_machine_operand(format, right);
            let (left, right) = if expected {
                (left, right)
            } else {
                (right, left)
            };
            let condition = condition.kernel_operand();
            let result = match condition.node() {
                KernelTermNode::BoolLiteral(true) => left,
                KernelTermNode::BoolLiteral(false) => right,
                _ if !preserve_equal_arms
                    && crate::kernel::shared_machine_syntax_equal(&left, &right) =>
                {
                    left
                }
                _ => KernelTerm::machine_if_shared(format, [condition, left, right]),
            };
            return Ok(Some(Self::Shared(result)));
        }
        if !retain {
            let left = then_value.clone().into_native();
            let right = else_value.clone().into_native();
            return Ok(if left == right {
                Some(Self::Native(left))
            } else if let (ProgramValue::Bool(yes), ProgramValue::Bool(no)) = (left, right) {
                native_boolean_conditional(proposition, yes.old_form(), no.old_form())
                    .map(Self::Native)
            } else {
                None
            });
        }
        if is_bool(then_value) && is_bool(else_value) {
            let logical_value = |value: &Self| match value {
                Self::Native(value) => matches!(value, ProgramValue::Bool(_)),
                Self::Shared(root) => root.ty() == &KernelType::Bool,
            };
            let logical_arms = logical_value(then_value) && logical_value(else_value);
            if !logical_arms && same_native_value() {
                return Ok(Some(then_value.clone()));
            }
            let Some((condition, expected)) = conditional_guard(proposition) else {
                return Ok(
                    (then_value == else_value).then(|| then_value.clone().retain_boolean_result())
                );
            };
            let truth = |value: &Self| {
                if logical_arms {
                    return value.boolean();
                }
                if matches!(value, Self::Shared(_))
                    && let Some(truth) = value.boolean()
                {
                    return Some(truth);
                }
                let native = value.native();
                let ProgramValue::Bool(word) = native.as_ref() else {
                    return None;
                };
                Some(word.truth())
            };
            let (Some(left), Some(right)) = (truth(then_value), truth(else_value)) else {
                return Ok(None);
            };
            let (yes, no) = if expected {
                (left, right)
            } else {
                (right, left)
            };
            let arms = [condition.kernel_operand(), yes, no];
            // Exact rewrites retain equal logical arms. A C word join folds
            // equal truths after reading the words at their byte carrier.
            let root = if logical_arms {
                KernelTerm::boolean_if_preserving_equal_arms(arms)
            } else {
                KernelTerm::boolean_if(arms)
            };
            return Ok(Some(root.into()));
        }
        if let (Some(left), Some(right)) = (then_value.float(), else_value.float()) {
            // Native float specification arms join only when their exact values
            // agree. Retain that root without introducing float If semantics.
            return Ok(left
                .syntax_equal(right)
                .then(|| then_value.clone().retain_float_result()));
        }
        Ok(same_native_value().then(|| {
            then_value
                .clone()
                .retain_pointer_result()
                .retain_algebraic_result()
        }))
    }

    pub(super) fn numeric(self) -> Self {
        match self {
            // This is an explicit numeric projection. The complete C-value
            // record remains in its execution carrier; it is not an integer term.
            Self::Native(ProgramValue::PointerInteger(record)) => {
                let numeric = *record.numeric;
                if let Some((MachineIntegerType::Int64 | MachineIntegerType::UInt64, operand)) =
                    numeric.written_integer_operand()
                {
                    let root = match operand {
                        MachineOperandView::Shared(root)
                            if matches!(root.node(), KernelTermNode::IntegerAddress { .. }) =>
                        {
                            Some(root.clone())
                        }
                        MachineOperandView::Old(OldMachineTerm::IntegerAddress(..)) => {
                            let root = KernelTermImport::default()
                                .argument(&PureFunctionArgument::Value(numeric.clone()));
                            matches!(root.node(), KernelTermNode::IntegerAddress { .. })
                                .then_some(root)
                        }
                        _ => None,
                    };
                    if let Some(root) = root {
                        return root.into();
                    }
                }
                // Other complete-word payloads keep their established numeric
                // admission policy; this slice activates address observations.
                Self::Native(numeric)
            }
            Self::Native(value) => Self::Native(value.numeric_value().clone()),
            shared => shared,
        }
    }

    pub(super) fn observe(&self) -> Option<IntegerTerm> {
        // Numeric observation identity is memoized separately from the exact
        // producer payload; extending a shared prefix visits only new nodes.
        // A native integer, or a pointer-integer's numeric part, borrows its
        // written operand like a shared one.
        let operand = match self {
            Self::Native(value) => value.numeric_value().machine_operand(),
            Self::Shared(_) => self.machine(),
        };
        let (format, view) = operand?;
        Some(match view.observe(format)? {
            IntegerTerm::Machine(machine) if machine.shared_operand().is_some() => {
                IntegerTerm::Machine(SharedMachineIntegerTerm::observe_shared(
                    machine.ty(),
                    machine.shared_operand().unwrap().clone(),
                )?)
            }
            observed => observed,
        })
    }
    pub(crate) fn comparison(
        &self,
        op: ComparisonOperator,
        right: &Self,
    ) -> ExecutionResult<Option<Proposition>> {
        self.comparison_in(op, right, false)
    }

    pub(super) fn ieee_float_equality(&self, right: &Self) -> Option<Proposition> {
        let (left, right) = (self.float()?, right.float()?);
        let root = KernelTerm::float_compare(
            left.format(),
            ComparisonOperator::Equal,
            [left.retained_operand(), right.retained_operand()],
        )
        .ok()?;
        Some(Proposition::condition_is(
            StoredConditionTerm::from_root(root)?,
            true,
        ))
    }

    pub(super) fn comparison_in(
        &self,
        op: ComparisonOperator,
        right: &Self,
        conditional_guard: bool,
    ) -> ExecutionResult<Option<Proposition>> {
        if matches!(op, ComparisonOperator::Equal | ComparisonOperator::NotEqual) {
            match (self.float(), right.float()) {
                (Some(left), Some(right)) => {
                    return Ok(left.exact_equality(right, op == ComparisonOperator::Equal));
                }
                (Some(_), None) | (None, Some(_)) => return Ok(None),
                (None, None) => {}
            }
        }
        let relation = match op {
            ComparisonOperator::Equal | ComparisonOperator::NotEqual => CompareRelation::Equal,
            ComparisonOperator::LessThan => CompareRelation::LessThan,
            ComparisonOperator::LessEqual => CompareRelation::LessEqual,
            ComparisonOperator::GreaterThan => CompareRelation::GreaterThan,
            ComparisonOperator::GreaterEqual => CompareRelation::GreaterEqual,
        };
        let narrow_read_bound = |read: &Self, bound: &Self| {
            let (MachineIntegerType::Int32, bound) = bound.machine()? else {
                return None;
            };
            let (MachineIntegerType::Int32, bits) = bound.written_literal_bits()? else {
                return None;
            };
            let (format, MachineOperandView::Shared(read)) = read.machine()? else {
                return None;
            };
            if !matches!(format.format().bits(), 8 | 16) {
                return None;
            }
            let bound = narrow_comparison_literal(format, bits)?;
            Some((format, read.machine_read_leaf()?.clone(), bound))
        };
        // A fitting literal uses the read's format with the same atom
        // as the native comparison. Read just that descriptor, including
        // its exact point and cell, without exporting the execution value.
        if let Some((format, left, right)) = narrow_read_bound(self, right).or_else(|| {
            narrow_read_bound(right, self).map(|(format, read, bound)| (format, bound, read))
        }) {
            return Ok(Some(Proposition::condition_is(
                StoredConditionTerm::machine_compare(format, relation, left, right),
                op != ComparisonOperator::NotEqual,
            )));
        }
        // Compare a narrower or signed integer with a retained UInt64 through
        // the same unsigned promotion as `program_value_uint64_term`. The wider
        // operand may contain a logical read that has no public UInt64 admission.
        let promoted_to_uint64 = |wide: &Self,
                                  other: Option<(MachineIntegerType, MachineOperandView<'_>)>|
         -> Option<KernelTerm> {
            let wide_root = wide.shared()?;
            if wide.program_type() != ProgramType::UInt64
                || wide.is_pointer_integer()
                || widens_a_match_operand(wide_root)
            {
                return None;
            }
            let (format, operand) = other?;
            if format == MachineIntegerType::UInt64 || format.format().bits() > 64 {
                return None;
            }
            if matches!(
                operand,
                MachineOperandView::Shared(root)
                    if matches!(root.node(), KernelTermNode::Match(_))
                        || widens_a_match_operand(root)
            ) || matches!(
                operand,
                MachineOperandView::Old(OldMachineTerm::AlgebraicMatch { .. })
            ) {
                return None;
            }
            if format == MachineIntegerType::Int32
                && let Some((MachineIntegerType::Int32, bits)) = operand.written_literal_bits()
            {
                return Some(KernelTerm::retained_machine_operand(
                    MachineIntegerType::UInt64,
                    MachineOperandView::Old(&OldMachineTerm::uint64_from_int32(
                        OldMachineTerm::constant(bits as u32),
                    )),
                ));
            }
            let term = KernelTerm::retained_machine_operand(format, operand);
            Some(match format {
                MachineIntegerType::Int64
                | MachineIntegerType::Int32
                | MachineIntegerType::UInt32 => {
                    term.checking_legacy_machine_conversion(format, MachineIntegerType::UInt64)
                }
                MachineIntegerType::Int8
                | MachineIntegerType::UInt8
                | MachineIntegerType::Int16
                | MachineIntegerType::UInt16 => {
                    term.checking_machine_cast(format, MachineIntegerType::UInt64)
                }
                _ => return None,
            })
        };
        let left_operand = self.machine();
        let right_operand = right.machine();
        // Equality reads the same 64 bits at either signedness. A match
        // already at that width need not be converted to a native word
        // (its arms can contain retained calls with no native spelling).
        if relation == CompareRelation::Equal
            && let (Some((left_format, left)), Some((right_format, right))) = (left_operand, right_operand)
            && left_format != right_format
            && left_format.format().bits() == 64
            && right_format.format().bits() == 64
            && [left, right].iter().any(|operand| matches!(operand, MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::Match(_))))
        {
            let condition = crate::kernel::machine_integer::comparison::stored_logical_comparison(
                MachineIntegerType::Int64, relation, [left, right], conditional_guard,
            );
            return Ok(Some(Proposition::condition_is(condition, op != ComparisonOperator::NotEqual)));
        }
        let promoted_left = promoted_to_uint64(right, left_operand);
        let promoted_right = promoted_to_uint64(self, right_operand);
        let left_operand = promoted_left
            .as_ref()
            .map(|root| (MachineIntegerType::UInt64, MachineOperandView::Shared(root)))
            .or(left_operand);
        let right_operand = promoted_right
            .as_ref()
            .map(|root| (MachineIntegerType::UInt64, MachineOperandView::Shared(root)))
            .or(right_operand);
        if let (Some((format, left)), Some((right_format, right))) = (left_operand, right_operand)
            && format == right_format
            && (matches!(
                format,
                MachineIntegerType::Int32
                    | MachineIntegerType::UInt32
                    | MachineIntegerType::Int64
                    | MachineIntegerType::UInt64
            ) || (matches!(
                format,
                MachineIntegerType::Int8
                    | MachineIntegerType::UInt8
                    | MachineIntegerType::Int16
                    | MachineIntegerType::UInt16
            ) && left.written_literal_bits().is_some()
                && right.written_literal_bits().is_some()))
        {
            use crate::kernel::machine_integer::comparison;
            // Execution records these bounds as word comparisons. Raising
            // their written casts must lower to the same comparisons.
            let boolean_word_bound =
                |cast: MachineOperandView<'_>, bound: MachineOperandView<'_>| {
                    matches!(bound.written_literal_bits(), Some((_, 0 | 1)))
                        && matches!(
                            cast.boolean_conversion(),
                            Some((MachineIntegerType::Int32, _))
                        )
                };
            let signed_word_bound =
                |operand: MachineOperandView<'_>, bound: MachineOperandView<'_>| {
                    use crate::kernel::WrittenMachineLeaf;
                    let is_signed_literal = |word: MachineOperandView<'_>| {
                        matches!(
                            word.written_leaf(),
                            Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, _))
                        )
                    };
                    if !is_signed_literal(bound) {
                        return false;
                    }
                    let MachineOperandView::Shared(root) = operand else {
                        return false;
                    };
                    let KernelTermNode::MachineBinary {
                        format: MachineIntegerType::Int32,
                        operator: MachineBinaryOp::Add | MachineBinaryOp::Subtract,
                        arguments,
                    } = root.node()
                    else {
                        return false;
                    };
                    let [first, second] = arguments.each_ref().map(MachineOperandView::Shared);
                    let is_written_variable = |word: MachineOperandView<'_>| {
                        matches!(word.written_leaf(), Some(WrittenMachineLeaf::Variable(_)))
                    };
                    (is_written_variable(first) && is_signed_literal(second))
                        || (is_written_variable(second) && is_signed_literal(first))
                };
            if !conditional_guard
                && (comparison::retains_int32_match(format, [left, right])
                    || (format == MachineIntegerType::Int32
                        && (boolean_word_bound(left, right)
                            || boolean_word_bound(right, left)
                            || (relation != CompareRelation::Equal
                                && (signed_word_bound(left, right)
                                    || signed_word_bound(right, left))))))
            {
                let root = KernelTerm::boolean_comparison_raw(
                    format,
                    relation,
                    [left, right]
                        .map(|operand| KernelTerm::retained_machine_operand(format, operand)),
                );
                return Ok(Some(Proposition::condition_is(
                    StoredConditionTerm::from_root(root).expect("machine comparison"),
                    op != ComparisonOperator::NotEqual,
                )));
            }
            let condition = comparison::stored_logical_comparison(
                format,
                relation,
                [left, right],
                conditional_guard,
            );
            return Ok(Some(Proposition::condition_is(
                condition,
                op != ComparisonOperator::NotEqual,
            )));
        }
        if matches!(op, ComparisonOperator::Equal | ComparisonOperator::NotEqual) {
            let literal = |value: &Self| match value {
                Self::Shared(root) if root.ty() == &KernelType::Bool => match root.node() {
                    KernelTermNode::BoolLiteral(value) => Some(*value),
                    _ => None,
                },
                Self::Native(ProgramValue::Bool(word)) => word.bool_constant_value(),
                _ => None,
            };
            let shared_truth = |value: &Self| {
                value
                    .shared()
                    .filter(|root| !matches!(root.node(), KernelTermNode::BoolLiteral(_)))?;
                value.boolean()
            };
            if let Some((literal, root)) = literal(right)
                .and_then(|literal| Some((literal, shared_truth(self)?)))
                .or_else(|| Some((literal(self)?, shared_truth(right)?)))
            {
                return Ok(Some(
                    crate::kernel::BooleanOperandView::Shared(&root)
                        .truth_claim(literal == (op == ComparisonOperator::Equal)),
                ));
            }
        }
        // When a match is compared to another nonliteral Bool, C equality
        // reads both written bytes, including a BoolCast on the other side.
        if self.program_type() == ProgramType::Bool
            && right.program_type() == ProgramType::Bool
            && [self, right].iter().any(|value| {
                value.shared().is_some_and(|root| {
                    root.ty() == &KernelType::Program(ProgramType::Bool)
                        && matches!(root.node(), KernelTermNode::Match(_))
                })
            })
        {
            let equal = match op {
                ComparisonOperator::Equal => true,
                ComparisonOperator::NotEqual => false,
                _ => return Err(ExecutionLimit::BoolOrdered),
            };
            let byte_truth = |value: &Self| -> Option<KernelTerm> {
                if let Some(truth) = value.shared().and_then(KernelTerm::boolean_match_truth) {
                    return Some(truth);
                }
                let native = value.native();
                let ProgramValue::Bool(word) = native.as_ref() else {
                    return None;
                };
                Some(StoredConditionTerm::nonzero_bool_word(word.old_form()).kernel_operand())
            };
            let truth = KernelTerm::boolean_equal([
                byte_truth(self).ok_or(ExecutionLimit::Paths)?,
                byte_truth(right).ok_or(ExecutionLimit::Paths)?,
            ]);
            return Ok(Some(Proposition::condition_is(
                StoredConditionTerm::from_root(truth).expect("Boolean equality"),
                equal,
            )));
        }
        // Logical Bool equality builds its common operands before the explicit
        // proposition output boundary. Raw C words retain their nonzero policy.
        let logical = |value: &Self| match value {
            Self::Shared(root)
                if root.ty() == &KernelType::Bool
                    && !matches!(root.node(), KernelTermNode::BoolLiteral(_)) =>
            {
                Some(root.clone())
            }
            Self::Native(ProgramValue::Bool(word)) => word
                .old_form()
                .bool_cast_operand()
                .map(StoredConditionTerm::kernel_operand),
            _ => None,
        };
        if matches!(op, ComparisonOperator::Equal | ComparisonOperator::NotEqual)
            && let (Some(left), Some(right)) = (logical(self), logical(right))
        {
            let root = KernelTerm::boolean_equal_raw([left, right]);
            return Ok(Some(Proposition::condition_is(
                StoredConditionTerm::from_root(root).expect("Boolean equality"),
                op == ComparisonOperator::Equal,
            )));
        }
        if let (Some(left), Some(right_view)) = (self.float(), right.float())
            && left.format() == right_view.format()
            && (left.literal_bits().is_some() && right_view.literal_bits().is_some()
                || self.shared().is_some() && right.shared().is_some())
        {
            // Comparisons of literal atoms retain their written operands.
            let root = if left.literal_bits().is_some() && right_view.literal_bits().is_some() {
                KernelTerm::float_compare(
                    left.format(),
                    op,
                    [self.common_operand(), right.common_operand()],
                )
                .expect("same float format")
            } else {
                left.evaluated_comparison(op, right_view)
                    .expect("same float format")
            };
            let condition = StoredConditionTerm::from_root(root).expect("logical float comparison");
            return Ok(Some(Proposition::condition_is(condition, true)));
        }
        // Two pointers compare through their written views; a retained
        // handle is borrowed in place.
        if let (Some(a), Some(b)) = (self.pointer(), right.pointer()) {
            if a == b
                && !a.is_null()
                && let Some(held) = match op {
                    ComparisonOperator::Equal => Some(true),
                    ComparisonOperator::NotEqual => Some(false),
                    _ => None,
                }
            {
                // Lowering is structural: `p == p` keeps its comparison.
                return Ok(Some(Proposition::condition_is(
                    StoredConditionTerm::logical_pointer_equal(a, b),
                    held,
                )));
            }
            return Ok(crate::kernel::spec::pointer_comparison_proposition(
                a, op, b,
            ));
        }
        let (Some(left), Some(right)) = (
            native_comparison_operand(self)?,
            native_comparison_operand(right)?,
        ) else {
            return Ok(None);
        };
        let proposition = bool_comparison_proposition(&left, op, &right)
            .transpose()?
            .or_else(|| program_value_comparison_proposition(&left, op, &right));
        // Lowering is structural: when the native constructor decides a
        // comparison of two identical or literal machine words of one
        // format, such as `address(p) + 3u64 == address(p) + 3u64`, keep
        // the comparison; checking decides it.
        if let Some(Proposition::ConditionIs(condition, _)) = &proposition
            && condition.operand_view().constant().is_some()
            && let Some(retained) = retained_word_comparison(&left, op, &right)
        {
            return Ok(Some(retained));
        }
        Ok(proposition)
    }
}

/// Borrow a machine read's written atom for the native comparison rules.
///
/// A `uint64` call whose argument is a complete pointer word, a 64-bit
/// operation over a widened `match`, and an `int64` reading of an unsigned
/// word over an unregistered memory read have no native carrier yet; each is
/// refused by name rather than exported.
fn native_comparison_operand(
    value: &SpecValue,
) -> ExecutionResult<Option<std::borrow::Cow<'_, ProgramValue>>> {
    if let Some(root) = value.shared()
        && let KernelType::Program(ty) = root.ty()
        && let Some(format) = MachineIntegerType::from_program_type(*ty)
        && let Some(read) = root.machine_read_leaf()
    {
        return Ok(
            crate::kernel::wrap_exact_machine_value(format, read.clone())
                .map(std::borrow::Cow::Owned),
        );
    }
    let SpecValue::Shared(root) = value else {
        return Ok(Some(value.native()));
    };
    match value.clone().try_into_native() {
        Ok(native) => Ok(Some(std::borrow::Cow::Owned(native))),
        Err(_) if calls_with_a_pointer_word(root) => Err(ExecutionLimit::PointerWordCallArgument),
        Err(_) if widens_a_match_operand(root) => Err(ExecutionLimit::WidenedMatchOperand),
        Err(_) if reads_memory_in_a_signed_wide_reading(root) => {
            Err(ExecutionLimit::MemoryReadInSignedWideReading)
        }
        Err(error) => panic!("machine expression result: {error:?}"),
    }
}

/// A 64-bit operation with a widened `match` among its operands, such as
/// `w & (match c { .. } as uint64)` or `((a + (match c { .. } as uint64)) & 1)`.
fn widens_a_match_operand(root: &KernelTerm) -> bool {
    let mut stack = vec![root];
    let mut visited = std::collections::HashSet::new();
    while let Some(term) = stack.pop() {
        if !visited.insert(term.id()) {
            continue;
        }
        match term.node() {
            KernelTermNode::MachineCast {
                destination,
                operand,
                ..
            } if destination.format().bits() == 64
                && matches!(operand.node(), KernelTermNode::Match(_)) =>
            {
                return true;
            }
            KernelTermNode::MachineBinary {
                format, arguments, ..
            } if format.format().bits() == 64 => {
                stack.extend(arguments.iter());
            }
            KernelTermNode::MachineUnary {
                format, operand, ..
            } if format.format().bits() == 64 => {
                stack.push(operand);
            }
            KernelTermNode::MachineCast {
                destination,
                operand,
                ..
            } if destination.format().bits() == 64 => {
                stack.push(operand);
            }
            _ => {}
        }
    }
    false
}

/// An `int64` reading of an unsigned 64-bit word, `(w + x) as int64`, whose
/// operands contain a memory read with no registered load. The same-width
/// reading retypes the word's nodes (`with_machine_observation_type`): an
/// operator keeps its `uint64` format, and a conditional's arms take the
/// reading. This walks only the refused term, after its export has failed.
fn reads_memory_in_a_signed_wide_reading(root: &KernelTerm) -> bool {
    let int64 = KernelType::Program(ProgramType::Int64);
    let unsigned_operator = |term: &KernelTerm| {
        matches!(
            term.node(),
            KernelTermNode::MachineBinary { format, .. }
            | KernelTermNode::MachineUnary { format, .. }
                if *format == MachineIntegerType::UInt64
        )
    };
    if root.ty() != &int64 {
        return false;
    }
    // The reading's own nodes: the root, and the arms of its conditionals.
    let mut readings = vec![root];
    let mut operators = Vec::new();
    while let Some(term) = readings.pop() {
        match term.node() {
            KernelTermNode::MachineIf { arguments } => {
                readings.extend(arguments[1..].iter().filter(|arm| arm.ty() == &int64));
            }
            _ if unsigned_operator(term) => operators.push(term),
            _ => {}
        }
    }
    let mut pending = operators;
    let mut seen = std::collections::HashSet::new();
    while let Some(term) = pending.pop() {
        if !seen.insert(term.id()) {
            continue;
        }
        if matches!(term.node(), KernelTermNode::MemoryLoad { .. })
            && term.node().written_word_slot().is_none()
        {
            return true;
        }
        pending.extend(term.children());
    }
    false
}

/// A `uint64` call with an argument that is a complete pointer word.
fn calls_with_a_pointer_word(root: &KernelTerm) -> bool {
    let KernelTermNode::Call { arguments, .. } = root.node() else {
        return false;
    };
    root.ty() == &KernelType::Program(ProgramType::UInt64)
        && arguments.iter().any(|argument| {
            matches!(
                argument.written_argument(),
                Some(PureFunctionArgument::Value(ProgramValue::PointerInteger(_)))
            )
        })
}

/// The undecided native comparison of two machine words of one 32- or
/// 64-bit format, as logical lowering builds it.
fn retained_word_comparison(
    left: &ProgramValue,
    op: ComparisonOperator,
    right: &ProgramValue,
) -> Option<Proposition> {
    let (left, right) = (left.numeric_value(), right.numeric_value());
    let (format, left_word) = left.written_integer_operand()?;
    let (right_format, right_word) = right.written_integer_operand()?;
    if !matches!(format.format().bits(), 32 | 64) {
        return None;
    }
    // Identical or literal words only; a comparison the type range decides
    // keeps its established decision.
    if format != right_format
        || !(left == right
            || (format.constant_from_value(left).is_some()
                && format.constant_from_value(right).is_some()))
    {
        return None;
    }
    let relation = match op {
        ComparisonOperator::Equal | ComparisonOperator::NotEqual => CompareRelation::Equal,
        ComparisonOperator::LessThan => CompareRelation::LessThan,
        ComparisonOperator::LessEqual => CompareRelation::LessEqual,
        ComparisonOperator::GreaterThan => CompareRelation::GreaterThan,
        ComparisonOperator::GreaterEqual => CompareRelation::GreaterEqual,
    };
    let condition = crate::kernel::machine_integer::comparison::stored_logical_comparison(
        format,
        relation,
        [left_word, right_word],
        false,
    );
    condition
        .operand_view()
        .constant()
        .is_none()
        .then(|| Proposition::condition_is(condition, op != ComparisonOperator::NotEqual))
}

/// Call assembly retains machine results while subsequent arguments branch.
/// Opaque argument descriptors remain native until their domain migration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SpecCallArgument {
    Native(PureFunctionArgument),
    Shared(KernelTerm),
}

impl SpecCallArgument {
    pub(super) fn from_value(value: SpecValue) -> Self {
        match value {
            SpecValue::Native(value) => Self::Native(PureFunctionArgument::Value(value)),
            SpecValue::Shared(root) if matches!(root.ty(), KernelType::Algebraic(_)) => {
                Self::Shared(KernelTerm::program_parameter(root))
            }
            SpecValue::Shared(value)
                if matches!(value.node(), KernelTermNode::IntegerAddress { .. }) =>
            {
                let KernelType::Program(ty) = value.ty() else {
                    unreachable!()
                };
                let format =
                    MachineIntegerType::from_program_type(*ty).expect("address observation type");
                if format == MachineIntegerType::UInt64 {
                    return match RetainedUInt64::from_operator_result(value) {
                        Ok(word) => {
                            Self::Native(PureFunctionArgument::Value(ProgramValue::UInt64(word)))
                        }
                        Err(root) => Self::Shared(root),
                    };
                }
                match crate::kernel::RetainedInt64::from_operator_result(value) {
                    Ok(word) => {
                        Self::Native(PureFunctionArgument::Value(ProgramValue::Int64(word)))
                    }
                    Err(root) => Self::Shared(root),
                }
            }
            SpecValue::Shared(value) => Self::Shared(value),
        }
    }

    /// Descriptor inspected for a pointer result's nullness and object class.
    pub(super) fn pointer_result_descriptor(&self) -> Option<&PureFunctionArgument> {
        match self {
            Self::Native(value) => Some(value),
            Self::Shared(value) => value.old_pointer_argument(),
        }
    }

    pub(super) fn into_typed_call_operand(self) -> (KernelTerm, Option<SharedMachineIntegerTerm>) {
        match self {
            Self::Shared(root) if matches!(root.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some()) =>
            {
                let KernelType::Program(ty) = root.ty() else {
                    unreachable!()
                };
                let format = MachineIntegerType::from_program_type(*ty).expect("numeric argument");
                let carrier = SharedMachineIntegerTerm::from_shared(format, root.clone())
                    .expect("retained argument");
                (root, Some(carrier))
            }
            Self::Shared(root) => (root, None),
            value => {
                let argument = value.into_payload();
                let shared = match &argument {
                    PureFunctionArgument::SharedMachine(value) => Some(value.clone()),
                    _ => None,
                };
                (KernelTermImport::default().argument(&argument), shared)
            }
        }
    }

    /// The evaluator owns each written argument. Building the result call can
    /// move an existing root even when a sibling needs a descriptor.
    pub(super) fn call_operands(arguments: Vec<Self>) -> Vec<KernelTerm> {
        let mut import = KernelTermImport::default();
        arguments
            .into_iter()
            .map(|argument| match argument {
                Self::Shared(root) => root,
                Self::Native(value) => import.boolean_call_operand(value),
            })
            .collect()
    }

    fn into_payload(self) -> PureFunctionArgument {
        match self {
            Self::Native(value) => value,
            Self::Shared(value) => {
                if matches!(value.node(), KernelTermNode::ProgramParameter { .. }) {
                    return KernelTermExport::default()
                        .argument(&value)
                        .expect("program parameter argument");
                }
                if FloatOperandView::from_shared(&value).is_some() {
                    return PureFunctionArgument::Value(
                        KernelTermExport::float(&value).expect("selected float argument boundary"),
                    );
                }
                if matches!(value.ty(), KernelType::Algebraic(_)) {
                    return PureFunctionArgument::algebraic(
                        KernelTermExport::default()
                            .algebraic(&value)
                            .expect("algebraic argument compatibility boundary"),
                    );
                }
                if let Some(descriptor) = value.old_pointer_argument() {
                    return descriptor.clone();
                }
                if let Some(value) = value.boolean_value() {
                    return PureFunctionArgument::Value(value);
                }
                let KernelType::Program(ty) = value.ty() else {
                    unreachable!("machine argument");
                };
                let format =
                    MachineIntegerType::from_program_type(*ty).expect("machine argument type");
                PureFunctionArgument::SharedMachine(
                    SharedMachineIntegerTerm::from_shared(format, value)
                        .expect("retained pure-call argument"),
                )
            }
        }
    }
}

impl crate::kernel::StoredProgramValue {
    /// Lower a captured program value into a mathematical function's argument
    /// with the same carrier used when that application is evaluated.
    pub(crate) fn pure_call_argument(&self) -> PureFunctionArgument {
        if let Some(root) = self.root()
            && let Some(argument) = root.written_argument()
        {
            return argument.clone();
        }
        if self.value().written_machine().is_some() {
            return SpecCallArgument::from_value(self.value().clone()).into_payload();
        }
        PureFunctionArgument::Value(self.old_form().clone())
    }
}

/// Call payloads retain word expressions and preserve opaque descriptors.
pub(super) fn call_arguments(arguments: Vec<SpecCallArgument>) -> Vec<PureFunctionArgument> {
    arguments
        .into_iter()
        .map(SpecCallArgument::into_payload)
        .collect()
}

#[cfg(test)]
mod pointer_observation_tests {
    use super::*;
    #[test]
    fn boolean_call_payload_and_recast_keep_the_producing_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(999586);
        let child = KernelTerm::variable(KernelType::Program(ProgramType::Int32), variable);
        let call = KernelTerm::fixture_call(KernelType::Bool, "cast_payload".into(), vec![child]);
        let argument = SpecCallArgument::Shared(call.clone()).into_payload();
        let PureFunctionArgument::Value(ProgramValue::Bool(word)) = &argument else {
            panic!("expected a C Boolean argument");
        };
        assert_eq!(
            word.cast_operand().map(|(_, condition)| condition),
            Some(&call)
        );
        let ProgramValue::Bool(returned) = SpecValue::Shared(call.clone()).into_native() else {
            panic!("expected a C Boolean result");
        };
        assert_eq!(
            returned.cast_operand().map(|(_, condition)| condition),
            Some(&call)
        );
        let mut import = KernelTermImport::default();
        assert_eq!(import.argument(&argument), call);
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
            let machine = KernelTerm::boolean_cast(format, call.clone());
            let recast = OldMachineTerm::bool_word_as(format, word.old_form());
            assert_eq!(recast.bool_cast_operand().unwrap().root(), Some(&call));
            assert_eq!(machine.machine_conversion_leaf(), Some(&recast));
            assert_eq!(import.machine(format, &recast), machine);
        }
        let replacement = OldMachineTerm::constant(7);
        let mapped = crate::kernel::reasoning::substitute_bitvector_variable(
            word.old_form(),
            variable,
            &replacement,
        );
        let root = mapped.bool_cast_operand().unwrap().root().unwrap();
        let expected = KernelTerm::fixture_call(
            KernelType::Bool,
            "cast_payload".into(),
            vec![import.machine(MachineIntegerType::Int32, &replacement)],
        );
        assert_eq!(root, &expected);
    }

    #[test]
    fn shared_float_atoms_keep_mixed_call_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        for value in [
            crate::kernel::float32(OldMachineTerm::uint32_constant(0x7f800123)),
            crate::kernel::float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        ] {
            let expected = PureFunctionArgument::Value(value.clone());
            let root = KernelTermImport::default().argument(&expected);
            let shared = SpecValue::Shared(root.clone());
            assert_eq!(shared.clone().into_native(), value);
            let argument = SpecCallArgument::from_value(shared);
            assert!(matches!(&argument, SpecCallArgument::Shared(selected) if selected == &root));
            assert_eq!(call_arguments(vec![argument.clone()]), vec![expected]);
            let (restored, carrier) = argument.into_typed_call_operand();
            assert_eq!(restored, root);
            assert!(carrier.is_none());
        }
    }

    #[test]
    fn numeric_pointer_projection_retains_the_address_without_changing_complete_values() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(1024900)),
            ProgramType::Int32Pointer,
        );
        let numeric = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
            OldMachineTerm::object_pointer_address(
                pointer.address().clone(),
                pointer.object_class(),
            ),
        ));
        let value = ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(numeric.clone()),
            pointer: Box::new(pointer),
            kind: PointerIntegerKind::Exact,
        });
        let complete = SpecValue::Native(value.clone());
        let projected = complete.clone().numeric();
        assert!(matches!(
            projected.shared().unwrap().node(),
            KernelTermNode::IntegerAddress { .. }
        ));
        assert_eq!(projected.clone().into_native(), numeric);
        assert_eq!(
            SpecCallArgument::from_value(projected.clone()).pointer_result_descriptor(),
            Some(&PureFunctionArgument::Value(numeric.clone())),
            "opaque call arguments keep their exact native descriptor"
        );
        let other = SpecValue::Native(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::var(Variable(1024902))),
        ));
        assert_eq!(
            projected
                .comparison(ComparisonOperator::Equal, &other)
                .unwrap(),
            SpecValue::Native(numeric.clone())
                .comparison(ComparisonOperator::Equal, &other)
                .unwrap(),
            "exact fact kind remains the native address comparison"
        );
        assert_eq!(projected.observe(), SpecValue::Native(numeric).observe());
        assert_eq!(complete.into_native(), value);
    }
}

#[cfg(test)]
mod condition_output_tests {
    use super::*;

    #[test]
    fn pointer_predicates_refuse_a_captured_machine_value_without_exporting_it() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let scope = SpecScope::new(&state, None, &NO_ALGEBRAIC_BINDINGS);
        let mut budget = ExecutionBudget::new();
        let mut evaluation = SpecEvaluation::logical(&mut budget);
        let assumptions = PureFactContext::new();
        let root = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::UInt32),
            "scalar_capture".into(),
            vec![],
        );
        let expression = SpecExpression::Value(ExecutionValue::Shared(root.clone()).into());
        let exports = KernelTermExport::machine_export_count();
        let held = lower_mutex_held_at_state_in(scope, &expression, &assumptions, &mut evaluation)
            .unwrap();
        assert!(
            matches!(held.as_slice(), [path] if path.obligations.iter().any(|o| o.invalid_mutex_held_observation))
        );
        let input = SpecPredicateArgument::Value(expression);
        let allocation = lower_spec_predicate_proposition_at_state_in(
            scope,
            SAME_ALLOCATION_PREDICATE_NAME,
            &[input.clone(), input],
            true,
            None,
            &assumptions,
            &mut evaluation,
        )
        .unwrap();
        assert!(allocation.is_empty());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }
    #[test]
    fn indexed_specification_reads_keep_the_selected_cell_or_return_its_requested_native_output() {
        use crate::kernel::{Address, AddressOffset, LoadKind, MachineOperandView};
        let _session = crate::kernel::VerificationSession::enter();
        let entry = ExecutionState::new().begin_function_entry_memory();
        let cell = Address::new(
            "local:indexed-spec-result".into(),
            AddressOffset::constant(0),
        );
        let state = entry.clone().with_memory(entry.memory().clone().store(
            cell.clone(),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::constant(7),
            )),
        ));
        let ty = ProgramType::UInt32;
        let pointer = SpecValue::Native(ProgramValue::typed_pointer(
            cell.clone(),
            ProgramType::UInt32Pointer,
        ))
        .retain_pointer_result();
        let pointer_root = pointer.shared().unwrap();
        assert!(!pointer_root.has_cached_native_argument());
        for disabled in [false, true] {
            for exact in [false, true] {
                let selected = if exact {
                    state.program_point().for_exact_read()
                } else {
                    state
                        .program_point()
                        .ordinary_typed_version(&cell, ty)
                        .unwrap()
                };
                let expression = SpecExpression::MemoryLoad {
                    point: SpecPoint::Current,
                    pointer: Box::new(SpecExpression::Value(pointer.clone().into())),
                    value_type: ty,
                    exact,
                };
                let mut budget = ExecutionBudget::new();
                let mut evaluation = SpecEvaluation::logical(&mut budget);
                evaluation.machine_result_production_disabled = disabled;
                let exports = KernelTermExport::machine_export_count();
                let paths = evaluate_spec_expression_paths_with_loop_entry_in(
                    &state,
                    &expression,
                    None,
                    &PureFactContext::new(),
                    &mut evaluation,
                )
                .unwrap();
                let [path] = paths.as_slice() else {
                    panic!("one selected read")
                };
                let (_, word) = path.value.written_machine().unwrap();
                assert!(matches!(word, MachineOperandView::Shared(_)));
                assert_eq!(path.value.shared().is_some(), !disabled);
                let (point, address, kind) = word.written_read_point().unwrap();
                assert!(point.written_read_key() == selected.written_read_key());
                assert_eq!((address, kind), (cell.clone(), LoadKind::UInt32));
                if !disabled {
                    assert!(!pointer_root.has_cached_native_argument());
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert!(!path.value.shared().unwrap().has_cached_native_argument());
                }
            }
        }
    }

    #[test]
    fn specification_capture_keeps_selected_read_and_written_variable_distinct() {
        use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory};

        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new());
        let variable = crate::kernel::eval::load_variable_for_exact_cell(
            &point,
            &Address::null(),
            LoadKind::Int32,
            4,
        );
        let format = MachineIntegerType::Int32;
        let word = OldMachineTerm::var(variable);
        let selected = KernelTermImport::default().machine(format, &word);
        let declared = KernelTerm::from_written_machine_leaf(format, &word).unwrap();
        assert_ne!(selected, declared);

        for (input, expected) in [
            (ExecutionValue::Shared(selected.clone()), selected),
            (ExecutionValue::Native(crate::kernel::int32(word)), declared),
        ] {
            let expression = SpecExpression::Value(input.clone().into());
            for disabled in [false, true] {
                let mut budget = ExecutionBudget::new();
                let mut evaluation = SpecEvaluation::logical(&mut budget);
                evaluation.machine_result_production_disabled = disabled;
                let mut paths = evaluate_spec_expression_paths_with_loop_entry_in(
                    &state,
                    &expression,
                    None,
                    &PureFactContext::new(),
                    &mut evaluation,
                )
                .unwrap();
                assert_eq!(paths.len(), 1);
                let result = paths.pop().unwrap().value;
                if disabled {
                    assert!(matches!(result, ExecutionValue::Native(_)));
                    assert_eq!(result.into_native(), input.clone().into_native());
                } else {
                    assert_eq!(result.shared(), Some(&expected));
                }
            }
        }
    }

    #[test]
    fn evaluated_written_machine_leaves_keep_bits_and_variable_in_predicate_arguments() {
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(10994037);
        let state = ExecutionState::new();
        for (carrier, written) in [(Int32, UInt32), (UInt64, Int64), (UInt128, UInt128)] {
            for (word, expected) in [
                (
                    OldMachineTerm::literal_word(written, written.format().mask()),
                    crate::kernel::WrittenMachineLeaf::Literal(written, written.format().mask()),
                ),
                (
                    OldMachineTerm::var(variable),
                    crate::kernel::WrittenMachineLeaf::Variable(variable),
                ),
            ] {
                let expression = SpecProposition::Predicate {
                    name: "written_argument".into(),
                    arguments: vec![SpecPredicateArgument::Value(SpecExpression::Value(
                        crate::kernel::wrap_exact_machine_value(carrier, word)
                            .expect("written test value")
                            .into(),
                    ))],
                    resource_state_dependent: false,
                    resource_snapshot: None,
                };
                let exports = KernelTermExport::machine_export_count();
                let paths = lower_spec_proposition_at_state_with_loop_entry(
                    &state,
                    &expression,
                    None,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                let Proposition::Predicate { arguments, .. } = &paths[0].proposition else {
                    panic!("predicate output");
                };
                let [Term::ExecutionState(_), Term::ProgramValue(argument)] = arguments.as_slice()
                else {
                    panic!("evaluated machine argument");
                };
                let root = argument.root().expect("typed predicate argument");
                assert_eq!(root.ty(), &KernelType::Program(carrier.program_type()));
                assert_eq!(
                    MachineOperandView::Shared(root).written_leaf(),
                    Some(expected)
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn machine_truth_reads_the_captured_operand_at_its_program_carrier() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let variable = Variable(1_099_385);
            for (word, root) in [
                (
                    OldMachineTerm::var(variable),
                    KernelTerm::variable(KernelType::Program(format.program_type()), variable),
                ),
                (
                    OldMachineTerm::literal_word(format, 7),
                    KernelTerm::machine_word(format, 7),
                ),
            ] {
                let expected = SpecValue::Native(
                    format
                        .value_from_term(word)
                        .expect("test value admits its written operand"),
                )
                .program_truth_claim()
                .unwrap();
                let exports = KernelTermExport::machine_export_count();
                let actual = SpecValue::Shared(root.clone())
                    .program_truth_claim()
                    .unwrap();
                assert_eq!(
                    KernelTermExport::machine_export_count(),
                    exports,
                    "{format:?}"
                );
                assert!(!root.has_cached_machine_leaf());
                assert_eq!(actual, expected, "{format:?}");
            }
        }
    }

    #[test]
    fn a_fitting_narrow_read_bound_keeps_the_written_read_point_without_export() {
        use crate::kernel::{KernelTermExport, VerificationSession};

        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt16;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(1_099_393));
        let word = OldMachineTerm::read_named(point.clone(), cell.clone(), LoadKind::UInt16);
        let root = KernelTermImport::for_exact_field_inputs().machine(format, &word);
        let read = SpecValue::Shared(root.clone());
        let native_read =
            ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(word));
        let bound = crate::kernel::int32(1000);
        let retained_bound = SpecValue::Native(bound.clone());
        let exports = KernelTermExport::machine_export_count();
        for relation in [
            ComparisonOperator::GreaterThan,
            ComparisonOperator::NotEqual,
        ] {
            assert_eq!(
                read.comparison(relation, &retained_bound).unwrap(),
                program_value_comparison_proposition(&native_read, relation, &bound),
            );
            assert_eq!(
                retained_bound.comparison(relation, &read).unwrap(),
                program_value_comparison_proposition(&bound, relation, &native_read),
            );
        }
        let (retained_point, retained_cell, kind) = MachineOperandView::Shared(&root)
            .written_read_parts()
            .expect("the exact read descriptor");
        assert!(retained_point.written_read_key() == point.written_read_key());
        assert_eq!(retained_cell, &cell);
        assert_eq!(kind, LoadKind::UInt16);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn symbolic_narrow_comparisons_use_the_selected_read_atom() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt16;
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let cell = Address::symbolic(Variable(1_099_397));
        let root = KernelTerm::scalar_read_descriptor(format, &point, &cell, LoadKind::UInt16)
            .expect("retained UInt16 read");
        let read = SpecValue::Shared(root.clone());
        let written = ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(
            OldMachineTerm::read_named(point.clone(), cell.clone(), LoadKind::UInt16),
        ));
        let peer = ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(
            OldMachineTerm::var(Variable(1_099_398)),
        ));
        let other = SpecValue::Native(peer.clone());
        let exports = KernelTermExport::machine_export_count();
        for op in [ComparisonOperator::LessEqual, ComparisonOperator::NotEqual] {
            for (left, right, written_left, written_right) in [
                (&read, &other, &written, &peer),
                (&other, &read, &peer, &written),
            ] {
                let proposition = left.comparison(op, right).unwrap();
                assert_eq!(
                    proposition,
                    program_value_comparison_proposition(written_left, op, written_right)
                );
                let Some(Proposition::ConditionIs(condition, _)) = proposition else {
                    panic!("expected the symbolic comparison");
                };
                let (carrier, _, operands) = condition.producer_view().comparison().unwrap();
                assert_eq!(carrier, format);
                let (selected, selected_cell, kind) = operands
                    .into_iter()
                    .find_map(MachineOperandView::written_read_point)
                    .expect("selected read");
                assert!(selected.written_read_key() == point.written_read_key());
                assert_eq!(selected_cell, cell);
                assert_eq!(kind, LoadKind::UInt16);
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
    }

    /// A native 8- or 16-bit specification comparison builds its condition
    /// from the operands' roots, converting nothing, and the condition is the
    /// one the written operands build.
    #[test]
    fn narrow_specification_comparisons_build_from_operand_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = OldMachineTerm::var(Variable(1_099_421));
        let y = OldMachineTerm::var(Variable(1_099_422));
        let pairs = [
            (
                MachineIntegerType::UInt8,
                ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(x.clone())),
                ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(y.clone())),
                y.clone(),
            ),
            (
                MachineIntegerType::Int16,
                ProgramValue::Int16(crate::kernel::RetainedInt16::from_written_word(x.clone())),
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                    OldMachineTerm::constant(7),
                )),
                OldMachineTerm::narrow_constant(MachineIntegerType::Int16, 7),
            ),
        ];
        let three = OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 3);
        let literals = (
            MachineIntegerType::UInt8,
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                three.clone(),
            )),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                OldMachineTerm::constant(7),
            )),
            OldMachineTerm::narrow_constant(MachineIntegerType::UInt8, 7),
        );
        for (index, (format, left, right, written_right)) in
            pairs.iter().chain([&literals]).enumerate()
        {
            let written_left = if index == 2 { three.clone() } else { x.clone() };
            for (op, relation, value) in [
                (
                    ComparisonOperator::LessThan,
                    CompareRelation::LessThan,
                    true,
                ),
                (ComparisonOperator::NotEqual, CompareRelation::Equal, false),
                (
                    ComparisonOperator::GreaterEqual,
                    CompareRelation::GreaterEqual,
                    true,
                ),
            ] {
                let before = crate::omt_census::conversion_count();
                let proposition = program_value_comparison_proposition(left, op, right);
                assert_eq!(crate::omt_census::conversion_count(), before);
                let expected = Proposition::condition_is(
                    StoredConditionTerm::machine_compare(
                        *format,
                        relation,
                        written_left.clone(),
                        written_right.clone(),
                    ),
                    value,
                );
                if index == 2 {
                    // Two literals fold to the relation's truth value.
                    assert_eq!(
                        expected,
                        Proposition::condition_is(
                            StoredConditionTerm::constant(relation.holds(3u32, 7u32)),
                            value,
                        )
                    );
                }
                assert_eq!(proposition, Some(expected), "{format:?} {op:?}");
            }
        }
    }

    #[test]
    fn wide_specification_comparisons_read_operand_roots_without_export() {
        use crate::kernel::{
            RetainedInt32, RetainedInt64, RetainedUInt8, RetainedUInt32, RetainedUInt64,
        };
        use ComparisonOperator as Op;
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id: u64| OldMachineTerm::var(Variable(1_099_500 + id));
        let int32 = |word| ProgramValue::Int32(RetainedInt32::from_written_word(word));
        let uint32 = |word| ProgramValue::UInt32(RetainedUInt32::from_written_word(word));
        let uint8 = |word| ProgramValue::UInt8(RetainedUInt8::from_written_word(word));
        let int64 = |word| ProgramValue::Int64(RetainedInt64::from_test_word(word));
        let uint64 = |word| ProgramValue::UInt64(RetainedUInt64::from_test_word(word));
        let operators = [
            Op::Equal,
            Op::NotEqual,
            Op::LessThan,
            Op::LessEqual,
            Op::GreaterThan,
            Op::GreaterEqual,
        ];
        let constant = |truth: bool, op: Op| {
            Proposition::condition_is(StoredConditionTerm::constant(truth), op != Op::NotEqual)
        };
        // Each pair compares at the format of the wider or unsigned side:
        // σ, widenings, and 64-bit conversions of the other side.
        let symbolic = [
            (int32(var(1)), uint32(var(2))),
            (uint8(var(3)), int32(var(4))),
            (uint64(var(5)), uint8(var(6))),
            (int64(var(7)), uint32(var(8))),
            (int32(var(9)), int64(var(10))),
            (uint64(var(11)), int64(var(12))),
        ];
        for (left, right) in &symbolic {
            for op in operators {
                let before = crate::omt_census::conversion_count();
                let proposition = program_value_comparison_proposition(left, op, right)
                    .expect("integer comparison");
                assert_eq!(crate::omt_census::conversion_count(), before, "{op:?}");
                assert_ne!(proposition, constant(true, op), "{op:?}");
                assert_ne!(proposition, constant(false, op), "{op:?}");
            }
        }
        // Literal and width folds read the views, as the written
        // constructors read the words.
        let folds = [
            // 3 < 7 after σ.
            (
                int32(OldMachineTerm::constant(3)),
                uint32(OldMachineTerm::uint32_constant(7)),
                Op::LessThan,
                true,
            ),
            // A narrow literal widened to `uint64`.
            (
                uint64(OldMachineTerm::uint64_constant(5)),
                uint8(OldMachineTerm::narrow_constant(
                    MachineIntegerType::UInt8,
                    5,
                )),
                Op::Equal,
                true,
            ),
            // An `int` widened to `int64` never exceeds `INT64_MAX`.
            (
                int32(var(13)),
                int64(OldMachineTerm::int64_constant(i64::MAX)),
                Op::GreaterThan,
                false,
            ),
        ];
        for (left, right, op, truth) in &folds {
            let before = crate::omt_census::conversion_count();
            let proposition = program_value_comparison_proposition(left, *op, right);
            assert_eq!(crate::omt_census::conversion_count(), before, "{op:?}");
            assert_eq!(proposition, Some(constant(*truth, *op)), "{op:?}");
        }
    }

    #[test]
    fn evaluated_machine_comparisons_retain_roots_and_exact_native_outputs() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let left = SpecValue::Shared(KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(10993720),
            ));
            let right = SpecValue::Shared(KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(10993721),
            ));
            for (operator, relation) in [
                (ComparisonOperator::Equal, CompareRelation::Equal),
                (ComparisonOperator::NotEqual, CompareRelation::Equal),
                (ComparisonOperator::LessThan, CompareRelation::LessThan),
                (ComparisonOperator::LessEqual, CompareRelation::LessEqual),
                (
                    ComparisonOperator::GreaterThan,
                    CompareRelation::GreaterThan,
                ),
                (
                    ComparisonOperator::GreaterEqual,
                    CompareRelation::GreaterEqual,
                ),
            ] {
                for guard in [false, true] {
                    use crate::kernel::machine_integer::comparison;
                    let operands = [left.machine().unwrap().1, right.machine().unwrap().1];
                    let expected = if guard {
                        comparison::logical_conditional_guard_for_operand_views(
                            format, relation, operands,
                        )
                    } else {
                        comparison::logical_condition_for_operand_views(format, relation, operands)
                    };
                    let Proposition::ConditionIs(condition, truth) = left
                        .comparison_in(operator, &right, guard)
                        .unwrap()
                        .unwrap()
                    else {
                        unreachable!()
                    };
                    assert!(condition.root().is_some());
                    assert_eq!(condition, expected);
                    assert_eq!(condition.root(), Some(&expected.kernel_operand()));
                    assert_eq!(truth, operator != ComparisonOperator::NotEqual);
                    let exports = KernelTermExport::machine_export_count();
                    for _ in 0..4 {
                        assert_eq!(condition, expected);
                    }
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }

    #[test]
    fn retained_literal_comparisons_build_exact_roots_without_caching_a_condition() {
        use crate::kernel::machine_integer::comparison::logical_condition_for_operand_views;
        for format in [MachineIntegerType::UInt32, MachineIntegerType::UInt64] {
            for guard in [false, true] {
                for (operator, relation) in [
                    (ComparisonOperator::NotEqual, CompareRelation::Equal),
                    (ComparisonOperator::LessThan, CompareRelation::LessThan),
                ] {
                    let _session = crate::kernel::VerificationSession::enter();
                    let word = |bits| match format {
                        MachineIntegerType::UInt32 => OldMachineTerm::uint32_constant(bits as u32),
                        _ => OldMachineTerm::uint64_constant(bits),
                    };
                    let left = SpecValue::Native(
                        format
                            .value_from_term(word(7))
                            .expect("test value admits its written operand"),
                    );
                    let right = SpecValue::Native(
                        format
                            .value_from_term(word(9))
                            .expect("test value admits its written operand"),
                    );
                    let expected = logical_condition_for_operand_views(
                        format,
                        relation,
                        [left.machine().unwrap().1, right.machine().unwrap().1],
                    );
                    let Proposition::ConditionIs(stored, truth) = left
                        .comparison_in(operator, &right, guard)
                        .unwrap()
                        .unwrap()
                    else {
                        panic!("expected a retained comparison")
                    };
                    assert!(!stored.root().unwrap().has_cached_native_argument());
                    assert_eq!(stored, expected);
                    assert_eq!(truth, operator != ComparisonOperator::NotEqual);
                }
            }
        }
    }

    #[test]
    fn evaluated_boolean_comparison_outputs_retain_the_produced_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let left = KernelTerm::variable(KernelType::Bool, Variable(10993721));
        let right = KernelTerm::variable(KernelType::Bool, Variable(10993722));
        for operator in [ComparisonOperator::Equal, ComparisonOperator::NotEqual] {
            let expected = KernelTerm::boolean_equal([left.clone(), right.clone()]);
            let output = SpecValue::Shared(left.clone())
                .comparison(operator, &SpecValue::Shared(right.clone()))
                .unwrap()
                .unwrap();
            let Proposition::ConditionIs(condition, truth) = output else {
                unreachable!();
            };
            assert_eq!(condition.root(), Some(&expected));
            assert_eq!(truth, operator == ComparisonOperator::Equal);
            assert!(!left.has_cached_native_argument());
            assert!(!right.has_cached_native_argument());
            assert!(!expected.has_cached_native_argument());
        }
    }
    #[test]
    fn evaluated_float_comparison_outputs_retain_shared_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let left = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(10993723),
            );
            let right = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(10993724),
            );
            for operator in [
                ComparisonOperator::Equal,
                ComparisonOperator::NotEqual,
                ComparisonOperator::LessThan,
                ComparisonOperator::LessEqual,
                ComparisonOperator::GreaterThan,
                ComparisonOperator::GreaterEqual,
            ] {
                let arguments = [left.clone(), right.clone()];
                let expected = match operator {
                    ComparisonOperator::Equal | ComparisonOperator::NotEqual => {
                        KernelTerm::float_identity(format, arguments)
                    }
                    _ => KernelTerm::float_compare(format, operator, arguments),
                }
                .unwrap();
                let exports = KernelTermExport::float_export_count();
                let output = SpecValue::Shared(left.clone())
                    .comparison(operator, &SpecValue::Shared(right.clone()))
                    .unwrap()
                    .unwrap();
                let Proposition::ConditionIs(condition, truth) = output else {
                    unreachable!();
                };
                assert_eq!(condition.root(), Some(&expected));
                assert_eq!(truth, operator != ComparisonOperator::NotEqual);
                assert_eq!(KernelTermExport::float_export_count(), exports);
                assert!(!left.has_cached_native_argument());
                assert!(!right.has_cached_native_argument());
            }
        }
    }

    #[test]
    fn integer_comparison_outputs_keep_native_observation_spelling_and_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = [
            IntegerTerm::Variable(Variable(10993725)),
            IntegerTerm::constant_i64(7),
            IntegerTerm::from_machine(
                MachineIntegerType::Int32,
                OldMachineTerm::var(Variable(10993726)),
            )
            .unwrap(),
            IntegerTerm::from_machine(
                MachineIntegerType::UInt64,
                OldMachineTerm::var(Variable(10993727)),
            )
            .unwrap(),
            IntegerTerm::from_machine(
                MachineIntegerType::UInt128,
                OldMachineTerm::var(Variable(10993729)),
            )
            .unwrap(),
            IntegerTerm::Add(
                IntegerTerm::Variable(Variable(10993728)).into(),
                IntegerTerm::constant_i64(3).into(),
            ),
        ];
        for left in &values {
            for right in &values {
                for operator in [
                    IntegerComparisonOperator::Equal,
                    IntegerComparisonOperator::NotEqual,
                    IntegerComparisonOperator::LessThan,
                    IntegerComparisonOperator::LessEqual,
                    IntegerComparisonOperator::GreaterThan,
                    IntegerComparisonOperator::GreaterEqual,
                ] {
                    let written = operator.written(left.clone().into(), right.clone().into());
                    let expected = crate::kernel::machine_integer::comparison::structural_native_comparison_of_integer_observation(written.producer_view(), true)
                        .filter(|(field, _)| field.producer_view().constant().is_none())
                        .unwrap_or((written, true));
                    let exports = KernelTermExport::integer_export_count();
                    let actual = retained_integer_comparison(
                        &left.clone().into(),
                        operator,
                        &right.clone().into(),
                    );
                    assert_eq!(KernelTermExport::integer_export_count(), exports);
                    assert!(actual.0.root().is_some());
                    assert_eq!(actual, expected);
                    assert_eq!(actual.0.root(), Some(&expected.0.kernel_operand()));
                }
            }
        }
    }

    #[test]
    fn evaluated_predicate_arguments_keep_the_original_program_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(10993746));
        let root = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [operand.clone(), operand],
        );
        let state = ExecutionState::new().with_retained_local("x", root.clone().into());
        let expression = SpecProposition::Predicate {
            name: "retained_argument".into(),
            arguments: vec![SpecPredicateArgument::Value(
                SpecExpression::ProgramExpression(ProgramExpression::Variable("x".into())),
            )],
            resource_state_dependent: false,
            resource_snapshot: None,
        };
        let exports = KernelTermExport::machine_export_count();
        let paths = lower_spec_proposition_at_state_with_loop_entry(
            &state,
            &expression,
            None,
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one predicate path")
        };
        let Proposition::Predicate { arguments, .. } = &path.proposition else {
            panic!("predicate output")
        };
        let [Term::ExecutionState(_), Term::ProgramValue(argument)] = arguments.as_slice() else {
            panic!("one evaluated program argument")
        };
        assert_eq!(argument.root(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_native_argument());
        let native = crate::kernel::int32(OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(10993746)),
            OldMachineTerm::var(Variable(10993746)),
        ));
        let mut expected = path.proposition.clone();
        let Proposition::Predicate { arguments, .. } = &mut expected else {
            unreachable!()
        };
        arguments[1] = Term::ProgramValue(native.into());
        assert_eq!(path.proposition, expected);
        assert_eq!(path.proposition.cmp(&expected), std::cmp::Ordering::Equal);
        fn hash(value: &impl std::hash::Hash) -> u64 {
            use std::hash::Hasher;
            let mut state = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut state);
            state.finish()
        }
        assert_eq!(hash(&path.proposition), hash(&expected));
    }

    #[test]
    fn lowered_float_classification_keeps_the_execution_value_root() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let root = KernelTerm::float_call(format, "classification_source".into(), vec![]);
            let state = ExecutionState::new().with_retained_local("x", root.clone().into());
            for classification in [
                FloatClassification::Finite,
                FloatClassification::Infinite,
                FloatClassification::Zero,
                FloatClassification::Subnormal,
                FloatClassification::Nan,
            ] {
                let expression = SpecProposition::FloatClassification {
                    expression: SpecExpression::ProgramExpression(ProgramExpression::Variable(
                        "x".into(),
                    )),
                    classification,
                };
                let exports = KernelTermExport::float_export_count();
                let paths = lower_spec_proposition_at_state_with_loop_entry(
                    &state,
                    &expression,
                    None,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::new(),
                )
                .unwrap();
                assert_eq!(paths.len(), 1);
                let Proposition::ConditionIs(condition, truth) = &paths[0].proposition else {
                    unreachable!();
                };
                let expected =
                    KernelTerm::float_classify(format, classification, root.clone()).unwrap();
                assert_eq!(condition.root(), Some(&expected));
                assert!(*truth);
                assert_eq!(KernelTermExport::float_export_count(), exports);
            }
        }
    }

    #[test]
    fn logical_literal_comparisons_keep_roots_polarity_and_outer_negation_rules() {
        let _session = crate::kernel::VerificationSession::enter();
        let base = KernelTerm::variable(KernelType::Bool, Variable(10993736));
        for depth in [0, 1, 2, 3] {
            let mut root = base.clone();
            for _ in 0..depth {
                root = KernelTerm::boolean_if_raw([
                    root,
                    KernelTerm::boolean_literal(false),
                    KernelTerm::boolean_literal(true),
                ]);
            }
            for literal in [false, true] {
                for shared_literal in [false, true] {
                    let value = if shared_literal {
                        SpecValue::Shared(KernelTerm::boolean_literal(literal))
                    } else {
                        SpecValue::Native(ProgramValue::bool_constant(literal))
                    };
                    for operator in [ComparisonOperator::Equal, ComparisonOperator::NotEqual] {
                        for reverse in [false, true] {
                            let exports = KernelTermExport::machine_export_count();
                            let logical = SpecValue::Shared(root.clone());
                            let output = if reverse {
                                value.comparison(operator, &logical)
                            } else {
                                logical.comparison(operator, &value)
                            }
                            .unwrap()
                            .unwrap();
                            let Proposition::ConditionIs(condition, truth) = output else {
                                unreachable!();
                            };
                            assert_eq!(condition.root(), Some(&base));
                            assert_eq!(
                                truth,
                                (literal == (operator == ComparisonOperator::Equal))
                                    ^ (depth % 2 == 1)
                            );
                            assert_eq!(KernelTermExport::machine_export_count(), exports);
                            assert!(!root.has_cached_native_argument());
                        }
                    }
                }
            }
        }
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/spec/condition_output_storage.rs");
    }
}

#[cfg(test)]
mod native_observation_tests {
    use super::*;

    /// A native narrow value is observed through its written operand, as a
    /// shared one is, and the observation is the written word's.
    #[test]
    fn native_narrow_values_observe_their_written_word() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let sources = [T::Int8, T::UInt8, T::Int16, T::UInt16, T::Int32, T::UInt32];
        for (index, source) in sources.into_iter().enumerate() {
            let value = source.symbolic_value(Variable(997_200 + index as u64));
            let written = IntegerTerm::from_machine(
                source,
                program_value_bitvector_term(&value).expect("written word"),
            );
            assert_eq!(SpecValue::Native(value).observe(), written, "{source:?}");
        }
    }
}
