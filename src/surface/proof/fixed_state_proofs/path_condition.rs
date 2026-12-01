use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

/// Compares branch facts, both lowered at the branch's own point. In
/// addition to the kernel's canonical forms, accept the
/// ordinary complementary and operand-reversed forms of 32-bit order
/// comparisons, signed or `uint32` (for example, `!(a < b)` and `a >= b`).
pub(in crate::surface::proof) fn path_condition_equivalent(
    left: &Proposition,
    right: &Proposition,
) -> bool {
    use CompareRelation::{
        Equal, GreaterEqual as Ge, GreaterThan as Gt, LessEqual as Le, LessThan as Lt,
    };
    use MachineIntegerType::{Int32, UInt32};

    if condition_polarity_equivalent(left, right) {
        return true;
    }
    let (
        Proposition::ConditionIs(left_condition, left_value),
        Proposition::ConditionIs(right_condition, right_value),
    ) = (left, right)
    else {
        return false;
    };

    match (
        left_condition.written_comparison_operands(),
        right_condition.written_comparison_operands(),
    ) {
        (
            Some((left_format @ (Int32 | UInt32), left_relation, [a, b])),
            Some((right_format @ (Int32 | UInt32), right_relation, [c, d])),
        ) => {
            return match (left_relation, right_relation) {
                (Equal, Equal) => a == d && b == c && left_value == right_value,
                // A complemented or reversed order must keep its signedness.
                _ if left_format != right_format => false,
                (Lt, Ge) | (Ge, Lt) | (Le, Gt) | (Gt, Le) => {
                    a == c && b == d && left_value != right_value
                }
                (Lt, Gt) | (Gt, Lt) | (Le, Ge) | (Ge, Le) => {
                    a == d && b == c && left_value == right_value
                }
                _ => false,
            };
        }
        (None, None) if left_value == right_value => {}
        _ => return false,
    }

    match (
        left_condition.try_old_form(),
        right_condition.try_old_form(),
    ) {
        (
            Some(OldConditionTerm::AddressOffsetEqual(a, b)),
            Some(OldConditionTerm::AddressOffsetEqual(c, d)),
        ) => a == d && b == c,
        (
            Some(OldConditionTerm::AddressEqual(a, b)),
            Some(OldConditionTerm::AddressEqual(c, d)),
        ) => a == d && b == c,
        _ => false,
    }
}
