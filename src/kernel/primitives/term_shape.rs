//! The arithmetic shape of a [`OldMachineTerm`]: which operator a node
//! applies and to which operands. Traversals that rebuild or describe every
//! node keep their own arms for the variants they treat specially and handle
//! the uniform arithmetic variants through this split and its rebuild.

use super::*;
use crate::kernel::unary_term;
use crate::kernel::{CompareRelation, MachineBinaryOp, MachineUnaryOp, OverflowOperation};
use crate::kernel::{MachineCastSpelling, cast_op};

/// A two-operand arithmetic [`OldMachineTerm`] operator.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum BitvectorBinaryOp {
    /// A format-carrying machine operator ([`OldMachineTerm::Binary`]).
    Machine(MachineIntegerType, MachineBinaryOp),
    Float32(FloatBinaryOperator),
    Float64(FloatBinaryOperator),
}

/// A one-operand arithmetic [`OldMachineTerm`] operator or conversion.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum BitvectorUnaryOp {
    /// A format-carrying machine operator ([`OldMachineTerm::Unary`]).
    Machine(MachineIntegerType, MachineUnaryOp),
    /// A conversion ([`OldMachineTerm::Cast`]): its spelling and formats.
    Cast {
        spelling: MachineCastSpelling,
        from: MachineIntegerType,
        to: MachineIntegerType,
    },
    Float32Negate,
    Float64Negate,
}

/// The operator and format of a machine operator node, or the spelling of a
/// conversion, which its variant alone does not name
/// ([`OldMachineTerm::machine_operator`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum MachineOperator {
    Binary(MachineBinaryOp, MachineIntegerType),
    Unary(MachineUnaryOp, MachineIntegerType),
    Cast(MachineCastSpelling),
}

impl OldMachineTerm {
    /// The operator and format of a `Binary` or `Unary` node and the
    /// spelling of a `Cast`, `None` for any other. Code that compares nodes
    /// by variant (a discriminant test, a shape hash) compares this too,
    /// since one variant spells every machine operator and every
    /// conversion.
    pub(crate) fn machine_operator(&self) -> Option<MachineOperator> {
        match self {
            Self::Binary { op, format, .. } => Some(MachineOperator::Binary(*op, *format)),
            Self::Unary { op, format, .. } => Some(MachineOperator::Unary(*op, *format)),
            Self::Cast { spelling, .. } => Some(MachineOperator::Cast(*spelling)),
            _ => None,
        }
    }

    /// The operator and operands of a two-operand arithmetic node, or `None`
    /// for every other variant.
    pub(crate) fn as_binary(&self) -> Option<(BitvectorBinaryOp, &Self, &Self)> {
        match self {
            Self::ThreadHandle(_) | Self::PureApplicationCount(_) => None,
            Self::Binary {
                format,
                op,
                left,
                right,
            } => Some((BitvectorBinaryOp::Machine(*format, *op), left, right)),
            Self::Float32Binary {
                operator,
                left,
                right,
            } => Some((BitvectorBinaryOp::Float32(*operator), left, right)),
            Self::Float64Binary {
                operator,
                left,
                right,
            } => Some((BitvectorBinaryOp::Float64(*operator), left, right)),
            OldMachineTerm::Constant { .. }
            | Self::Variable(_)
            | Self::If { .. }
            | Self::RangeFold { .. }
            | Self::PureFunctionApplication { .. }
            | Self::ClickFunctionApplication { .. }
            | Self::AlgebraicMatch { .. }
            | Self::MemoryLoad(..)
            | Self::IntegerAddress(_, _)
            | Self::IntegerToMachine { .. }
            | unary_term!(Int32, BitwiseNot, _)
            | Self::Unary { .. }
            | Self::Cast { .. }
            | Self::Float32Negate(_)
            | Self::Float64Negate(_)
            | Self::BoolCast { .. } => None,
        }
    }

    /// The operator and operand of a one-operand arithmetic node or
    /// conversion, or `None` for every other variant.
    pub(crate) fn as_unary(&self) -> Option<(BitvectorUnaryOp, &Self)> {
        match self {
            Self::ThreadHandle(_) | Self::PureApplicationCount(_) => None,
            Self::Unary {
                format,
                op,
                operand,
            } => Some((BitvectorUnaryOp::Machine(*format, *op), operand)),
            Self::Cast {
                spelling,
                value,
                from,
                to,
            } => Some((
                BitvectorUnaryOp::Cast {
                    spelling: *spelling,
                    from: *from,
                    to: *to,
                },
                value,
            )),
            Self::Float32Negate(value) => Some((BitvectorUnaryOp::Float32Negate, value)),
            Self::Float64Negate(value) => Some((BitvectorUnaryOp::Float64Negate, value)),
            OldMachineTerm::Constant { .. }
            | Self::Variable(_)
            | Self::If { .. }
            | Self::RangeFold { .. }
            | Self::PureFunctionApplication { .. }
            | Self::ClickFunctionApplication { .. }
            | Self::AlgebraicMatch { .. }
            | Self::MemoryLoad(..)
            | Self::IntegerAddress(_, _)
            | Self::IntegerToMachine { .. }
            | crate::kernel::binary_machine_term!(..)
            | Self::Float32Binary { .. }
            | Self::Float64Binary { .. }
            | Self::BoolCast { .. } => None,
        }
    }
}

impl OldMachineTerm {
    /// The bare legacy-spelled conversion node of `value`, at the formats
    /// its spelling fixes ([`MachineCastSpelling::legacy_formats`]).
    pub(crate) fn legacy_cast(spelling: MachineCastSpelling, value: Box<Self>) -> Self {
        let (from, to) = spelling
            .legacy_formats()
            .expect("a legacy conversion spelling");
        Self::Cast {
            spelling,
            value,
            from,
            to,
        }
    }

    /// The bare conversion node of `value` with this spelling, without
    /// folding. A legacy spelling takes its own formats, whatever `from` and
    /// `to` say ([`MachineCastSpelling::legacy_formats`]).
    pub(crate) fn cast_node(
        spelling: MachineCastSpelling,
        from: MachineIntegerType,
        to: MachineIntegerType,
        value: Self,
    ) -> Self {
        let (from, to) = spelling.legacy_formats().unwrap_or((from, to));
        Self::Cast {
            spelling,
            value: Box::new(value),
            from,
            to,
        }
    }
}

impl BitvectorUnaryOp {
    /// The conversion operator of a legacy spelling, at the formats it fixes
    /// ([`MachineCastSpelling::legacy_formats`]).
    pub(crate) fn legacy_cast(spelling: MachineCastSpelling) -> Self {
        let (from, to) = spelling
            .legacy_formats()
            .expect("a legacy conversion spelling");
        Self::Cast { spelling, from, to }
    }
}

impl BitvectorBinaryOp {
    /// The C spelling of the operator. Signed and unsigned forms of one
    /// operation share a spelling.
    pub(crate) fn program_symbol(self) -> &'static str {
        match self {
            Self::Machine(_, op) => op.program_symbol(),
            Self::Float32(operator) | Self::Float64(operator) => match operator {
                FloatBinaryOperator::Add => "+",
                FloatBinaryOperator::Subtract => "-",
                FloatBinaryOperator::Multiply => "*",
                FloatBinaryOperator::Divide => "/",
            },
        }
    }

    /// Whether the operator is a float operation.
    pub(crate) fn is_float(self) -> bool {
        matches!(self, Self::Float32(_) | Self::Float64(_))
    }

    /// Whether the operator is a 32-bit machine operator, which reads words.
    /// Some traversals rebuild exactly these as bare nodes.
    pub(crate) fn is_bitvector32(self) -> bool {
        matches!(
            self,
            Self::Machine(MachineIntegerType::Int32 | MachineIntegerType::UInt32, _)
        )
    }

    /// Applies the operator through its smart constructor.
    pub(crate) fn build(self, left: OldMachineTerm, right: OldMachineTerm) -> OldMachineTerm {
        match self {
            Self::Machine(format, op) => OldMachineTerm::machine_binary(format, op, left, right),
            Self::Float32(operator) => OldMachineTerm::float32_binary(left, right, operator),
            Self::Float64(operator) => OldMachineTerm::float64_binary(left, right, operator),
        }
    }

    /// Applies the operator as the bare node, without folding or
    /// normalization.
    pub(crate) fn build_raw(self, left: OldMachineTerm, right: OldMachineTerm) -> OldMachineTerm {
        // A 32-bit operator's constant operands are spelled in its format.
        let (left, right) = match self {
            Self::Machine(format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32), _) => {
                (left.constant_in32(format), right.constant_in32(format))
            }
            _ => (left, right),
        };
        let (left, right) = (Box::new(left), Box::new(right));
        match self {
            Self::Machine(format, op) => OldMachineTerm::Binary {
                format,
                op,
                left,
                right,
            },
            Self::Float32(operator) => OldMachineTerm::Float32Binary {
                operator,
                left,
                right,
            },
            Self::Float64(operator) => OldMachineTerm::Float64Binary {
                operator,
                left,
                right,
            },
        }
    }
}

impl BitvectorUnaryOp {
    /// Whether the operator is a float negation.
    pub(crate) fn is_float(self) -> bool {
        matches!(self, Self::Float32Negate | Self::Float64Negate)
    }

    /// Whether the operator converts an integer between C widths.
    pub(crate) fn is_width_conversion(self) -> bool {
        matches!(self, Self::Cast { .. })
    }

    /// Whether the operator is the 32-bit word complement. Some traversals
    /// rebuild exactly the 32-bit word operators as bare nodes.
    pub(crate) fn is_bitvector32(self) -> bool {
        matches!(
            self,
            Self::Machine(MachineIntegerType::Int32 | MachineIntegerType::UInt32, _)
        )
    }

    /// Applies the operator through its smart constructor.
    pub(crate) fn build(self, value: OldMachineTerm) -> OldMachineTerm {
        match self {
            Self::Machine(format, op) => OldMachineTerm::machine_unary(format, op, value),
            Self::Cast { spelling, from, to } => match spelling {
                MachineCastSpelling::Generic => {
                    OldMachineTerm::machine_integer_cast(from, to, value)
                }
                MachineCastSpelling::Int64From32 => OldMachineTerm::int64_from_32(value),
                MachineCastSpelling::UInt64From32 => OldMachineTerm::uint64_from_32(value),
                MachineCastSpelling::UInt32From64 => OldMachineTerm::uint32_from_64(value),
                MachineCastSpelling::Int64FromUInt32 => OldMachineTerm::int64_from_uint32(value),
                MachineCastSpelling::UInt64FromInt32 => OldMachineTerm::uint64_from_int32(value),
                MachineCastSpelling::UInt64FromInt64 => OldMachineTerm::uint64_from_int64(value),
            },
            Self::Float32Negate => OldMachineTerm::float32_negate(value),
            Self::Float64Negate => OldMachineTerm::float64_negate(value),
        }
    }

    /// Applies the operator as the bare node, without folding or
    /// normalization.
    pub(crate) fn build_raw(self, value: OldMachineTerm) -> OldMachineTerm {
        let value = match self {
            Self::Machine(MachineIntegerType::Int32 | MachineIntegerType::UInt32, _)
            | cast_op!(Int64From32)
            | cast_op!(UInt64From32)
            | cast_op!(Int64FromUInt32)
            | cast_op!(UInt64FromInt32) => value.constant_word32(),
            _ => value,
        };
        let value = Box::new(value);
        match self {
            Self::Machine(format, op) => OldMachineTerm::Unary {
                format,
                op,
                operand: value,
            },
            Self::Cast { spelling, from, to } => OldMachineTerm::Cast {
                spelling,
                value,
                from,
                to,
            },
            Self::Float32Negate => OldMachineTerm::Float32Negate(value),
            Self::Float64Negate => OldMachineTerm::Float64Negate(value),
        }
    }
}

/// A comparison or overflow test of two machine-integer operands, at the
/// format that reads them. Equality, hashing and order read a 32-bit
/// equality's format as `int32` (rule K6, [`CompareRelation::fact_format`]),
/// as [`OldConditionTerm`]'s do; the format itself is kept for presentation.
#[derive(Clone, Copy, Debug)]
pub(crate) enum BitvectorComparisonOp {
    Compare(MachineIntegerType, CompareRelation),
    Overflows(MachineIntegerType, OverflowOperation),
}

#[derive(PartialEq, Eq, Hash, PartialOrd, Ord)]
enum BitvectorComparisonIdentity {
    Compare(MachineIntegerType, CompareRelation),
    Overflows(MachineIntegerType, OverflowOperation),
}

impl BitvectorComparisonOp {
    fn identity(self) -> BitvectorComparisonIdentity {
        match self {
            Self::Compare(format, relation) => {
                BitvectorComparisonIdentity::Compare(relation.fact_format(format), relation)
            }
            Self::Overflows(format, op) => BitvectorComparisonIdentity::Overflows(format, op),
        }
    }
}

impl PartialEq for BitvectorComparisonOp {
    fn eq(&self, other: &Self) -> bool {
        self.identity() == other.identity()
    }
}

impl Eq for BitvectorComparisonOp {}

impl std::hash::Hash for BitvectorComparisonOp {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.identity().hash(state)
    }
}

impl PartialOrd for BitvectorComparisonOp {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BitvectorComparisonOp {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.identity().cmp(&other.identity())
    }
}

impl OldConditionTerm {
    /// The operator and operands of a machine comparison.
    pub(crate) fn as_bitvector_comparison(
        &self,
    ) -> Option<(BitvectorComparisonOp, &OldMachineTerm, &OldMachineTerm)> {
        self.written_comparison_operands()
            .map(|(format, relation, [left, right])| {
                (
                    BitvectorComparisonOp::Compare(format, relation),
                    left,
                    right,
                )
            })
    }

    pub(crate) fn written_comparison_operands(
        &self,
    ) -> Option<(MachineIntegerType, CompareRelation, [&OldMachineTerm; 2])> {
        match self {
            Self::Compare {
                format,
                relation,
                left,
                right,
            } => Some((*format, *relation, [left, right])),
            _ => None,
        }
    }
}

impl CompareRelation {
    /// The same comparison with its operands exchanged.
    pub(in crate::kernel) fn mirrored(self) -> Self {
        match self {
            Self::Equal => Self::Equal,
            Self::LessThan => Self::GreaterThan,
            Self::LessEqual => Self::GreaterEqual,
            Self::GreaterThan => Self::LessThan,
            Self::GreaterEqual => Self::LessEqual,
        }
    }

    pub(crate) fn holds<T: Ord>(self, left: T, right: T) -> bool {
        match self {
            Self::LessThan => left < right,
            Self::LessEqual => left <= right,
            Self::GreaterThan => left > right,
            Self::GreaterEqual => left >= right,
            Self::Equal => left == right,
        }
    }

    /// Decide an unsigned order when every value up to the left bound has the same result.
    pub(in crate::kernel) fn holds_for_unsigned_upper_bound(
        self,
        upper: u32,
        right: u32,
    ) -> Option<bool> {
        match self {
            Self::LessThan if upper < right => Some(true),
            Self::LessEqual if upper <= right => Some(true),
            Self::GreaterThan if upper <= right => Some(false),
            Self::GreaterEqual if upper < right => Some(false),
            _ => None,
        }
    }

    /// A word masked by a constant is strictly below every larger bound.
    pub(in crate::kernel) fn proved_by_unsigned_word64_mask(
        self,
        left: MachineOperandView<'_>,
        right: Option<u64>,
    ) -> bool {
        self == Self::LessThan
            && right.is_some_and(|bound| {
                let Some((MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, operands)) =
                    left.binary()
                else {
                    return false;
                };
                operands[0]
                    .uint64_constant()
                    .or_else(|| operands[1].uint64_constant())
                    .is_some_and(|mask| mask < bound)
            })
    }

    pub(in crate::kernel) fn unsigned_word64_endpoint(
        self,
        left: Option<u64>,
        right: Option<u64>,
    ) -> Option<bool> {
        match self {
            Self::LessThan if right == Some(0) || left == Some(u64::MAX) => Some(false),
            Self::LessEqual if left == Some(0) || right == Some(u64::MAX) => Some(true),
            Self::GreaterThan if left == Some(0) || right == Some(u64::MAX) => Some(false),
            Self::GreaterEqual if right == Some(0) || left == Some(u64::MAX) => Some(true),
            _ => None,
        }
    }

    /// The C spelling of the relation.
    pub(crate) fn program_symbol(self) -> &'static str {
        match self {
            Self::LessThan => "<",
            Self::LessEqual => "<=",
            Self::GreaterThan => ">",
            Self::GreaterEqual => ">=",
            Self::Equal => "==",
        }
    }
}

impl OverflowOperation {
    /// The C spelling of the operation.
    pub(crate) fn program_symbol(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Subtract => "-",
            Self::Multiply => "*",
            Self::Divide => "/",
            Self::ShiftLeft => "<<",
        }
    }
}

impl MachineBinaryOp {
    /// The C spelling of the operator. Signed and unsigned forms share a
    /// spelling.
    pub(crate) fn program_symbol(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Subtract => "-",
            Self::Multiply => "*",
            Self::Divide => "/",
            Self::Remainder => "%",
            Self::ShiftLeft => "<<",
            Self::ShiftRight => ">>",
            Self::BitwiseAnd => "&",
            Self::BitwiseOr => "|",
            Self::BitwiseXor => "^",
        }
    }
}

impl BitvectorComparisonOp {
    /// The format whose values the operands are read as.
    pub(crate) fn format(self) -> MachineIntegerType {
        match self {
            Self::Compare(format, _) | Self::Overflows(format, _) => format,
        }
    }

    /// The C spelling of the comparison, or of the operation an overflow test
    /// guards. Signed and unsigned forms share a spelling.
    pub(crate) fn program_symbol(self) -> &'static str {
        match self {
            Self::Compare(_, relation) => relation.program_symbol(),
            Self::Overflows(_, op) => op.program_symbol(),
        }
    }

    /// Whether the condition is an overflow test of the operation
    /// [`Self::program_symbol`] spells, rather than a comparison.
    pub(crate) fn is_overflow(self) -> bool {
        matches!(self, Self::Overflows(..))
    }

    /// The machine type the operands are read as. 64-bit equality ignores
    /// signedness, so it reads its operands as bare 64-bit words.
    pub(crate) fn operand_type(self) -> &'static str {
        match self {
            Self::Compare(MachineIntegerType::Int64, CompareRelation::Equal) => "bits64",
            other => other.format().name(),
        }
    }

    /// Preserve the written operands and operator without folding.
    pub(crate) fn build_written(
        self,
        operands: [crate::kernel::MachineOperandView<'_>; 2],
    ) -> StoredConditionTerm {
        match self {
            Self::Compare(format, relation) => {
                StoredConditionTerm::written_machine_comparison(format, relation, operands)
            }
            Self::Overflows(format, operation) => {
                StoredConditionTerm::written_overflow(format, operation, operands)
            }
        }
    }

    /// Applies the comparison through its smart constructor.
    pub(crate) fn build(
        self,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> crate::kernel::StoredConditionTerm {
        match self {
            Self::Compare(format, relation) => {
                StoredConditionTerm::machine_compare(format, relation, left, right)
            }
            Self::Overflows(format, op) => {
                StoredConditionTerm::machine_overflows(format, op, left, right)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FLOAT_OPERATORS: [FloatBinaryOperator; 4] = [
        FloatBinaryOperator::Add,
        FloatBinaryOperator::Subtract,
        FloatBinaryOperator::Multiply,
        FloatBinaryOperator::Divide,
    ];

    const MACHINE_BINARY_OPERATORS: [MachineBinaryOp; 10] = [
        MachineBinaryOp::Add,
        MachineBinaryOp::Subtract,
        MachineBinaryOp::Multiply,
        MachineBinaryOp::Divide,
        MachineBinaryOp::Remainder,
        MachineBinaryOp::ShiftLeft,
        MachineBinaryOp::ShiftRight,
        MachineBinaryOp::BitwiseAnd,
        MachineBinaryOp::BitwiseOr,
        MachineBinaryOp::BitwiseXor,
    ];

    fn binary_ops() -> Vec<BitvectorBinaryOp> {
        let mut ops = vec![
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Add,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Subtract,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Multiply,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Divide,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::UInt32,
                crate::kernel::MachineBinaryOp::Divide,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Remainder,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::UInt32,
                crate::kernel::MachineBinaryOp::Remainder,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::ShiftLeft,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::ShiftRight,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::UInt32,
                crate::kernel::MachineBinaryOp::ShiftRight,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::BitwiseAnd,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::BitwiseOr,
            ),
            BitvectorBinaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::BitwiseXor,
            ),
        ];
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            for op in MACHINE_BINARY_OPERATORS {
                ops.push(BitvectorBinaryOp::Machine(format, op));
            }
        }
        for operator in FLOAT_OPERATORS {
            ops.push(BitvectorBinaryOp::Float32(operator));
            ops.push(BitvectorBinaryOp::Float64(operator));
        }
        ops
    }

    fn unary_ops() -> Vec<BitvectorUnaryOp> {
        vec![
            BitvectorUnaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineUnaryOp::BitwiseNot,
            ),
            BitvectorUnaryOp::Machine(MachineIntegerType::Int64, MachineUnaryOp::BitwiseNot),
            BitvectorUnaryOp::Machine(MachineIntegerType::UInt64, MachineUnaryOp::BitwiseNot),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64From32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64From32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt32From64),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64FromUInt32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt32),
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt64),
            BitvectorUnaryOp::Float32Negate,
            BitvectorUnaryOp::Float64Negate,
            // Not a 32-to-64-bit extension: those build the typed extension
            // node, their one spelling.
            BitvectorUnaryOp::Cast {
                spelling: MachineCastSpelling::Generic,
                from: MachineIntegerType::Int64,
                to: MachineIntegerType::UInt64,
            },
        ]
    }

    fn variable(id: u64) -> OldMachineTerm {
        OldMachineTerm::Variable(Variable(id))
    }

    #[test]
    fn every_binary_operator_splits_back_from_its_bare_node() {
        for op in binary_ops() {
            let node = op.build_raw(variable(1), variable(2));
            assert_eq!(
                node.as_binary(),
                Some((op, &variable(1), &variable(2))),
                "{op:?}"
            );
            assert_eq!(node.as_unary(), None, "{op:?}");
        }
    }

    #[test]
    fn every_unary_operator_splits_back_from_its_bare_node() {
        for op in unary_ops() {
            let node = op.build_raw(variable(1));
            assert_eq!(node.as_unary(), Some((op, &variable(1))), "{op:?}");
            assert_eq!(node.as_binary(), None, "{op:?}");
        }
    }

    /// The split covers exactly the arithmetic variants: one per binary
    /// machine operator, the two float binaries, and every unary operator
    /// and conversion. Any other variant must be handled by a traversal's
    /// own arm.
    #[test]
    fn the_split_covers_exactly_the_arithmetic_variants() {
        let others = [
            OldMachineTerm::constant(1),
            OldMachineTerm::int64_constant(1),
            OldMachineTerm::uint64_constant(1),
            variable(1),
            OldMachineTerm::If {
                condition: crate::kernel::StoredConditionTerm::constant(true),
                then_term: Box::new(variable(1)),
                else_term: Box::new(variable(2)),
            },
            OldMachineTerm::PureFunctionApplication {
                name: "f".to_string(),
                arguments: vec![variable(1)],
            },
        ];
        for term in others {
            assert_eq!(term.as_binary(), None, "{term:?}");
            assert_eq!(term.as_unary(), None, "{term:?}");
        }
        assert_eq!(binary_ops().len(), 33 + 2 * FLOAT_OPERATORS.len());
        assert_eq!(unary_ops().len(), 12);
    }

    /// `build` is the operator's smart constructor: on symbolic operands that
    /// no rule folds, it produces the same node as `build_raw`.
    #[test]
    fn smart_build_agrees_with_the_bare_node_on_unfoldable_operands() {
        for op in binary_ops() {
            let smart = op.build(variable(1), variable(2));
            let split = smart.as_binary().map(|(split_op, _, _)| split_op);
            assert_eq!(split, Some(op), "{op:?} built {smart:?}");
        }
        for op in unary_ops() {
            let smart = op.build(variable(1));
            let split = smart.as_unary().map(|(split_op, _)| split_op);
            assert_eq!(split, Some(op), "{op:?} built {smart:?}");
        }
    }

    /// Exactly the original 32-bit word operators count as 32-bit: the 13
    /// two-operand word operators and the word complement.
    #[test]
    fn the_32_bit_word_operators_are_exactly_the_original_word_variants() {
        let word_binaries = binary_ops()
            .into_iter()
            .filter(|op| op.is_bitvector32())
            .collect::<Vec<_>>();
        assert_eq!(word_binaries, binary_ops()[..13].to_vec());
        let word_unaries = unary_ops()
            .into_iter()
            .filter(|op| op.is_bitvector32())
            .collect::<Vec<_>>();
        assert_eq!(
            word_unaries,
            vec![BitvectorUnaryOp::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineUnaryOp::BitwiseNot
            )]
        );
    }

    fn comparison_ops() -> Vec<BitvectorComparisonOp> {
        use CompareRelation as R;
        use MachineIntegerType as Ty;
        use OverflowOperation as O;
        let mut ops = Vec::new();
        for format in [Ty::Int32, Ty::Int64, Ty::UInt64] {
            for relation in [
                R::LessThan,
                R::LessEqual,
                R::GreaterThan,
                R::GreaterEqual,
                R::Equal,
            ] {
                // Equality reads no sign: it is filed at the signed format.
                if !(format == Ty::UInt64 && relation == R::Equal) {
                    ops.push(BitvectorComparisonOp::Compare(format, relation));
                }
            }
        }
        for format in [Ty::Int32, Ty::Int64] {
            for op in [O::Add, O::Subtract, O::Multiply, O::Divide, O::ShiftLeft] {
                ops.push(BitvectorComparisonOp::Overflows(format, op));
            }
        }
        ops
    }

    #[test]
    fn every_comparison_splits_back_from_its_bare_node() {
        for op in comparison_ops() {
            let [left, right] = [variable(1), variable(2)];
            let field =
                op.build_written([&left, &right].map(crate::kernel::MachineOperandView::Old));
            let (operator, operands) = field.producer_view().machine_predicate().unwrap();
            assert_eq!(operator, op, "{op:?}");
            assert_eq!(operator.format(), op.format());
            assert!(field.root().unwrap().cached_condition_output().is_none());
            for (written, operand) in [left, right].iter().zip(operands) {
                assert!(
                    crate::kernel::machine_operand_syntax_cmp(
                        crate::kernel::MachineOperandView::Old(written),
                        operand,
                    )
                    .is_eq()
                );
            }
        }
        assert_eq!(comparison_ops().len(), 24);
        assert!(
            crate::kernel::StoredConditionTerm::constant(true)
                .producer_view()
                .comparison()
                .is_none()
        );
    }
}
