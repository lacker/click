//! Integer zero/unit identities on classes, not only on written literals.
//!
//! `a + 0`, `0 + a`, `a - 0`, `a * 1` and `1 * a` join `a`'s class, and
//! `a * 0` and `0 * a` join the zero operand's class, whenever that operand's
//! class holds the literal: at registration, or later, when the class first
//! learns `0` or `1`. Only the Integer operations that use the class which
//! learned the literal are revisited. There is no other arithmetic folding.
//! The two literals are registered once per graph with the first such
//! operation, so a machine operand equal to `0` or `1` reaches them through
//! their typed spellings.
use super::{IntegerOperation, PendingUnions, TermClasses};
use crate::persistent::{PersistentMap, PersistentSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum IntegerUnit {
    Zero,
    One,
}

#[derive(Clone, Default)]
pub(super) struct IntegerIdentities {
    /// The unit literal a class holds.
    units: PersistentMap<u64, IntegerUnit>,
    /// An Integer addition, subtraction or multiplication by its value node,
    /// with its operand nodes.
    operations: PersistentMap<u64, (IntegerOperation, u64, u64)>,
    /// The operations each class is an operand of.
    uses: PersistentMap<u64, PersistentSet<u64>>,
    /// Whether the Integer `0` and `1` literals are registered. Their typed
    /// spellings let a machine operand that equals `0` or `1` reach them.
    literals_registered: bool,
}

impl TermClasses {
    /// Record that `node`, an Integer `0` or `1` literal, is in its class.
    pub(super) fn record_integer_unit_literal(&mut self, node: u64, unit: IntegerUnit) {
        let class = self.root(node);
        if self.integer_identities.units.get(&class).is_none() {
            self.integer_identities.units.insert(class, unit);
        }
    }

    /// File an Integer operation whose identity can depend on its operands'
    /// classes, and return the union its operands already establish.
    pub(super) fn register_integer_identity(
        &mut self,
        value: u64,
        operation: IntegerOperation,
        left: u64,
        right: u64,
    ) -> Option<(u64, u64)> {
        if !matches!(
            operation,
            IntegerOperation::Add | IntegerOperation::Subtract | IntegerOperation::Multiply
        ) {
            return None;
        }
        if !self.integer_identities.literals_registered {
            self.integer_identities.literals_registered = true;
            for literal in [0, 1] {
                self.intern_integer(&crate::kernel::IntegerTerm::constant_i64(literal));
            }
        }
        self.integer_identities
            .operations
            .insert(value, (operation, left, right));
        for operand in [left, right] {
            let class = self.root(operand);
            let uses = self
                .integer_identities
                .uses
                .get(&class)
                .cloned()
                .unwrap_or_default();
            self.integer_identities
                .uses
                .insert(class, uses.with_value(value));
        }
        self.integer_identity_union(value)
    }

    /// After `moved` joined `kept`: if exactly one side held a unit literal,
    /// the other side's operations now see it. Revisit only those.
    pub(super) fn merge_integer_identities(
        &mut self,
        moved: u64,
        kept: u64,
        pending: &mut PendingUnions,
    ) {
        let kept_unit = self.integer_identities.units.get(&kept).copied();
        let moved_unit = self.integer_identities.units.get(&moved).copied();
        self.integer_identities.units.remove(&moved);
        let kept_uses = self.integer_identities.uses.get(&kept).cloned();
        let moved_uses = self.integer_identities.uses.get(&moved).cloned();
        self.integer_identities.uses.remove(&moved);
        let revisit = match (kept_unit, moved_unit) {
            (None, Some(unit)) => {
                self.integer_identities.units.insert(kept, unit);
                kept_uses.clone()
            }
            (Some(_), None) => moved_uses.clone(),
            _ => None,
        };
        if let Some(moved_uses) = moved_uses {
            // Fold the smaller set into the larger one.
            let kept_uses = kept_uses.unwrap_or_default();
            let (mut merged, smaller) = if kept_uses.len() < moved_uses.len() {
                (moved_uses, kept_uses)
            } else {
                (kept_uses, moved_uses)
            };
            for id in smaller.iter() {
                crate::instrumentation::record_deterministic_work(1);
                merged = merged.with_value(*id);
            }
            self.integer_identities.uses.insert(kept, merged);
        }
        for value in revisit.iter().flat_map(|uses| uses.iter()) {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(union) = self.integer_identity_union(*value) {
                pending.push(union);
            }
        }
    }

    fn integer_identity_union(&self, value: u64) -> Option<(u64, u64)> {
        use IntegerOperation as Op;
        use IntegerUnit::{One, Zero};
        let (operation, left, right) = *self.integer_identities.operations.get(&value)?;
        let unit = |node: u64| self.integer_identities.units.get(&self.root(node)).copied();
        let equivalent = match (operation, unit(left), unit(right)) {
            (Op::Add, _, Some(Zero)) | (Op::Subtract, _, Some(Zero)) => left,
            (Op::Add, Some(Zero), _) => right,
            (Op::Multiply, Some(Zero), _) | (Op::Multiply, _, Some(One)) => left,
            (Op::Multiply, _, Some(Zero)) | (Op::Multiply, Some(One), _) => right,
            _ => return None,
        };
        Some((value, equivalent))
    }
}
