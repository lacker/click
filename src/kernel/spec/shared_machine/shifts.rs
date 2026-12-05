//! Retained C and Rust shifts share count handling and preserve language-specific result rules.
use super::*;

fn convert(
    source: MachineIntegerType,
    root: KernelTerm,
    target: MachineIntegerType,
) -> Option<KernelTerm> {
    if source == target {
        Some(root)
    } else {
        cast(&root.into(), target.program_type())
    }
}

pub(super) fn apply(
    op: MachineBinaryOp,
    left: (MachineIntegerType, MachineOperandView<'_>),
    right: (MachineIntegerType, MachineOperandView<'_>),
) -> Option<PreparedExpression> {
    with_count_width(op, left, right, None)
}

pub(super) fn rust(
    op: MachineBinaryOp,
    left: &SpecValue,
    right: &SpecValue,
) -> Option<PreparedExpression> {
    rust_with_count(op, left, |operand_format, operand, bits| {
        with_count_width(
            op,
            (operand_format, MachineOperandView::Shared(&operand)),
            right.machine()?,
            Some(bits),
        )
    })
}

pub(super) fn rust_with_retained_uint64_count(
    op: MachineBinaryOp,
    left: &SpecValue,
    count: KernelTerm,
) -> Option<PreparedExpression> {
    rust_with_count(op, left, |format, operand, bits| {
        let operands = ShiftOperands::with_retained_uint64_count(
            format,
            MachineOperandView::Shared(&operand),
            count,
        );
        Some(logical_shift(op, operands, Some(bits)))
    })
}

fn rust_with_count(
    op: MachineBinaryOp,
    left: &SpecValue,
    shift: impl FnOnce(MachineIntegerType, KernelTerm, u32) -> Option<PreparedExpression>,
) -> Option<PreparedExpression> {
    let (format, view) = left.machine()?;
    let bits = format.format().bits();
    if bits > 64 {
        return None;
    }
    let operand_format = if op == MachineBinaryOp::ShiftLeft {
        if bits == 64 {
            MachineIntegerType::UInt64
        } else {
            MachineIntegerType::UInt32
        }
    } else {
        format
    };
    let operand = convert(format, retained_operand(format, view), operand_format)?;
    let mut result = shift(operand_format, operand, bits)?;
    let KernelType::Program(result_type) = result.value.ty() else {
        unreachable!()
    };
    let result_format = MachineIntegerType::from_program_type(*result_type)?;
    result.value = convert(result_format, result.value, format)?;
    Some(result)
}

fn with_count_width(
    op: MachineBinaryOp,
    (left_format, left): (MachineIntegerType, MachineOperandView<'_>),
    (right_format, right): (MachineIntegerType, MachineOperandView<'_>),
    count_width: Option<u32>,
) -> Option<PreparedExpression> {
    let operands = ShiftOperands::new(left_format, left, right_format, right)?;
    Some(logical_shift(op, operands, count_width))
}

fn logical_shift(
    op: MachineBinaryOp,
    operands: ShiftOperands,
    count_width: Option<u32>,
) -> PreparedExpression {
    let obligations = operands
        .logical_domain(op, count_width)
        .into_iter()
        .collect();
    PreparedExpression {
        value: operands.logical_result(op),
        obligations,
    }
}

/// The count is checked before narrowing to the shifted word's width.
pub(in crate::kernel) struct ShiftOperands {
    pub(in crate::kernel) format: MachineIntegerType,
    count_format: MachineIntegerType,
    left: KernelTerm,
    checked_count: KernelTerm,
    word_count: KernelTerm,
    exact_word_count_format: Option<MachineIntegerType>,
}

impl ShiftOperands {
    pub(in crate::kernel) fn new(
        left_format: MachineIntegerType,
        left: MachineOperandView<'_>,
        right_format: MachineIntegerType,
        right: MachineOperandView<'_>,
    ) -> Option<Self> {
        use crate::kernel::machine_integer::conversion::usual_arithmetic_format;
        let format = usual_arithmetic_format(left_format, left_format)?;
        let mut count_format = usual_arithmetic_format(right_format, right_format)?;
        let left = convert(left_format, retained_operand(left_format, left), format)?;
        let mut count = convert(
            right_format,
            retained_operand(right_format, right),
            count_format,
        )?;
        let wide = format.format().bits() == 64;
        if wide && count_format.format().bits() == 32 {
            let target = if count_format.format().is_signed() {
                MachineIntegerType::Int64
            } else {
                MachineIntegerType::UInt64
            };
            count = convert(count_format, count, target)?;
            count_format = target;
        }
        let word_count = if !wide && count_format.format().bits() == 64 {
            convert(count_format, count.clone(), MachineIntegerType::UInt32)?
        } else {
            count.clone()
        };
        Some(Self {
            format,
            count_format,
            left,
            checked_count: count,
            word_count,
            exact_word_count_format: None,
        })
    }

    pub(in crate::kernel) fn with_retained_uint64_count(
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        count: KernelTerm,
    ) -> Self {
        let left = retained_operand(format, left);
        let (word_count, word_format) = if format.format().bits() == 32 {
            (count.checking_low_word(), MachineIntegerType::UInt32)
        } else {
            (count.clone(), MachineIntegerType::UInt64)
        };
        Self {
            format,
            count_format: MachineIntegerType::UInt64,
            left,
            checked_count: count,
            word_count: word_count.with_machine_observation_type(word_format),
            // A 32-bit literal still uses the result operator's spelling.
            // A symbolic low-word cast has its own written format.
            exact_word_count_format: (word_format == MachineIntegerType::UInt64)
                .then_some(word_format),
        }
    }

    pub(in crate::kernel) fn logical_domain(
        &self,
        op: MachineBinaryOp,
        count_width: Option<u32>,
    ) -> Option<ProofObligation> {
        let mut domain = Vec::new();
        let mut require_false = |condition: StoredConditionTerm| {
            if PureFactContext::decide_intrinsic_operand(condition.producer_view()) != Some(false) {
                domain.push(Proposition::condition_is(condition, false));
            }
        };
        if let Some(negative) = self.negative_count() {
            require_false(negative);
        }
        require_false(self.count_too_large(count_width.unwrap_or(self.format.format().bits())));
        if op == MachineBinaryOp::ShiftLeft && self.format.format().is_signed() {
            require_false(self.negative_left());
            domain.push(Proposition::condition_is(self.signed_result_fits(), true));
        }
        Proposition::arithmetic_domain(domain).map(|domain| {
            ProofObligation::evaluation_domain(domain).with_context("shift expression is defined")
        })
    }

    fn compare(
        format: MachineIntegerType,
        root: &KernelTerm,
        relation: CompareRelation,
        bound: u32,
    ) -> StoredConditionTerm {
        let bound = KernelTerm::machine_word(format, bound.into());
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            format,
            relation,
            [
                MachineOperandView::Shared(root),
                MachineOperandView::Shared(&bound),
            ],
        )
    }

    pub(in crate::kernel) fn negative_count(&self) -> Option<StoredConditionTerm> {
        self.count_format.format().is_signed().then(|| {
            Self::compare(
                self.count_format,
                &self.checked_count,
                CompareRelation::LessThan,
                0,
            )
        })
    }

    pub(in crate::kernel) fn count_too_large(&self, width: u32) -> StoredConditionTerm {
        Self::compare(
            self.count_format,
            &self.checked_count,
            CompareRelation::GreaterEqual,
            width,
        )
    }

    pub(in crate::kernel) fn negative_left(&self) -> StoredConditionTerm {
        Self::compare(self.format, &self.left, CompareRelation::LessThan, 0)
    }

    /// Program paths record written machine comparisons in their fact index.
    /// Specification domains may compare Integer observations of the same words.
    fn program_compare(
        &self,
        format: MachineIntegerType,
        relation: CompareRelation,
        left: &KernelTerm,
        right: KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::machine_compare_views(
            format,
            relation,
            [
                MachineOperandView::Shared(left),
                MachineOperandView::Shared(&right),
            ],
        )
    }

    pub(in crate::kernel) fn program_count_bounds(
        &self,
    ) -> (Option<StoredConditionTerm>, StoredConditionTerm) {
        let check = |relation, bits| {
            self.program_compare(
                self.count_format,
                relation,
                &self.checked_count,
                KernelTerm::machine_word(self.count_format, bits),
            )
        };
        (
            self.count_format
                .format()
                .is_signed()
                .then(|| check(CompareRelation::LessThan, 0)),
            check(
                CompareRelation::GreaterEqual,
                self.format.format().bits().into(),
            ),
        )
    }

    pub(in crate::kernel) fn program_negative_left(&self) -> StoredConditionTerm {
        self.program_compare(
            self.format,
            CompareRelation::LessThan,
            &self.left,
            KernelTerm::machine_word(self.format, 0),
        )
    }

    pub(in crate::kernel) fn program_signed_result_fits(&self) -> StoredConditionTerm {
        if self.unsigned_count()
            || self
                .left
                .machine_literal()
                .is_some_and(|literal| literal.written_bits().1 == 0)
        {
            return self.signed_result_fits();
        }
        let (_, bound) = StoredConditionTerm::signed_shift_bound(
            self.format,
            MachineOperandView::Shared(&self.word_count),
            false,
        );
        self.program_compare(self.format, CompareRelation::LessEqual, &self.left, bound)
    }

    pub(in crate::kernel) fn word_operands(&self) -> [MachineOperandView<'_>; 2] {
        [
            MachineOperandView::Shared(&self.left),
            MachineOperandView::Shared(&self.word_count),
        ]
    }

    pub(in crate::kernel) fn unsigned_count(&self) -> bool {
        !self.count_format.format().is_signed()
    }

    pub(in crate::kernel) fn signed_result_fits(&self) -> StoredConditionTerm {
        let [left, count] = self.word_operands();
        StoredConditionTerm::signed_shift_result_fits_views(
            self.format,
            left,
            count,
            self.unsigned_count(),
        )
    }

    pub(in crate::kernel) fn logical_result(self, op: MachineBinaryOp) -> KernelTerm {
        if let Some(count_format) = self.exact_word_count_format {
            logical_binary_with_right_format(
                self.format,
                op,
                self.left,
                self.word_count,
                count_format,
            )
        } else {
            logical_binary(self.format, op, self.left, self.word_count)
        }
    }

    pub(in crate::kernel) fn execution_result(self, op: MachineBinaryOp) -> KernelTerm {
        let result = self.logical_result(op);
        if let KernelTermNode::MachineBinary { arguments, .. } = result.node()
            && let Some(reduced) =
                crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
                    &result, arguments,
                )
        {
            return reduced;
        }
        result
    }
}
