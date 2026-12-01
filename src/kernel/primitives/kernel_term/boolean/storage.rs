//! Selected native storage identity for retained Boolean value carriers.
use super::*;

impl AtomicConditionKey {
    pub(in crate::kernel) fn machine_predicate(view: BooleanOperandView<'_>) -> Option<Self> {
        let (operator, operands) = view.machine_predicate()?;
        Some(Self::MachinePredicate(
            operator,
            export_machine_operands(operands),
        ))
    }
}

fn export_machine_operands(operands: [MachineOperandView<'_>; 2]) -> Box<[OldMachineTerm; 2]> {
    Box::new(operands.map(|operand| match operand {
        MachineOperandView::Old(term) => term.clone(),
        MachineOperandView::Shared(root) => {
            KernelTermExport::condition_machine_operand(root).expect("written predicate operand")
        }
    }))
}

impl KernelTerm {
    pub(in crate::kernel::primitives) fn cached_predicate_operands(
        &self,
    ) -> Option<(BitvectorComparisonOp, [&OldMachineTerm; 2])> {
        let MachineLeaf::PredicateOperands(operator, operands) = self.0.machine_leaf.0.get()?
        else {
            return None;
        };
        Some((*operator, operands.each_ref()))
    }
}

impl StoredConditionTerm {
    /// Borrow a machine comparison in its producer's written spelling.
    pub(crate) fn written_comparison_operands(
        &self,
    ) -> Option<(MachineIntegerType, CompareRelation, [&OldMachineTerm; 2])> {
        if let Some(written) = self.available_written() {
            return written.written_comparison_operands();
        }
        self.producer_view().comparison()?;
        let (operator, operands) = self.written_machine_predicate_operands()?;
        let BitvectorComparisonOp::Compare(format, relation) = operator else {
            return None;
        };
        Some((format, relation, operands))
    }

    pub(in crate::kernel) fn written_word32_equality_operands(
        &self,
    ) -> Option<[&OldMachineTerm; 2]> {
        let (MachineIntegerType::Int32 | MachineIntegerType::UInt32, CompareRelation::Equal, _) =
            self.producer_view().comparison()?
        else {
            return None;
        };
        self.written_comparison_operands()
            .map(|(_, _, operands)| operands)
    }

    /// Borrow the written operands for worklists over native machine terms.
    /// A cold shared predicate retains only its operand pair.
    pub(crate) fn written_machine_predicate_operands(
        &self,
    ) -> Option<(BitvectorComparisonOp, [&OldMachineTerm; 2])> {
        if let Some(cached) = self.root().and_then(KernelTerm::cached_predicate_operands) {
            return Some(cached);
        }
        if let Some(written) = self.available_written() {
            let (op, left, right) = written.as_bitvector_comparison()?;
            return Some((op, [left, right]));
        }
        let root = self.root()?;
        let (op, operands) = BooleanOperandView::Shared(root).machine_predicate()?;
        let MachineLeaf::PredicateOperands(op, operands) =
            root.0.machine_leaf.0.get_or_init(|| {
                MachineLeaf::PredicateOperands(op, export_machine_operands(operands))
            })
        else {
            unreachable!("machine predicate operands");
        };
        Some((*op, operands.each_ref()))
    }
}

impl<'a> BooleanOperandView<'a> {
    /// Compare the written syntax of Boolean operands in field order. A
    /// nested shared atom uses its exported spelling, even when its producer
    /// supplies a different standalone compatibility output.
    pub(in crate::kernel) fn cmp_written(self, other: Self) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        if let (Self::Native(left), Self::Native(right)) = (self, other) {
            return if std::ptr::eq(left, right) {
                Ordering::Equal
            } else {
                left.cmp(right)
            };
        }
        let mut pending = vec![(self, other)];
        let mut seen = std::collections::HashSet::new();
        let mut left_leaves = std::collections::HashMap::new();
        let mut right_leaves = std::collections::HashMap::new();
        while let Some((left, right)) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            if let (Self::Shared(a), Self::Shared(b)) = (left, right)
                && (a == b || !seen.insert((a.id(), b.id())))
            {
                continue;
            }
            // In written order BoolEqual follows BoolIf, which follows all atoms.
            match (left.equality(), right.equality()) {
                (Some(a), Some(b)) => {
                    pending.extend(a.into_iter().zip(b).rev());
                    continue;
                }
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                _ => {}
            }
            match (left.conditional(), right.conditional()) {
                (Some(a), Some(b)) => {
                    pending.extend(a.into_iter().zip(b).rev());
                    continue;
                }
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                _ => {}
            }
            // Applications follow the other atoms in written order. Their
            // interned argument identity is sufficient for both directions.
            match (left.call_identity(), right.call_identity()) {
                (Some(a), Some(b)) => {
                    let order = a.id.cmp(&b.id);
                    if !order.is_eq() {
                        return order;
                    }
                    continue;
                }
                (Some(_), None) => return Ordering::Greater,
                (None, Some(_)) => return Ordering::Less,
                _ => {}
            }
            let a = left.written_atom(&mut left_leaves);
            let b = right.written_atom(&mut right_leaves);
            let order = a.cmp(&b);
            if !order.is_eq() {
                return order;
            }
        }
        Ordering::Equal
    }

    fn written_atom<'b>(
        self,
        leaves: &'b mut std::collections::HashMap<u64, AtomicConditionKey>,
    ) -> ConditionIdentity<'b>
    where
        'a: 'b,
    {
        if let Self::Shared(root) = self
            && let Some((operator, operands)) = root.cached_predicate_operands()
        {
            return ConditionIdentity::machine_predicate(operator, operands);
        }
        match self {
            Self::Native(value) => value.identity(),
            Self::Shared(root) => match root.node() {
                KernelTermNode::BoolLiteral(value) => ConditionIdentity::Constant(*value),
                KernelTermNode::Variable(variable) => ConditionIdentity::Variable(variable),
                _ => leaves
                    .entry(root.id())
                    .or_insert_with(|| {
                        AtomicConditionKey::machine_predicate(self).unwrap_or_else(|| {
                            AtomicConditionKey::Written(
                                KernelTermExport::condition(root).expect("written Boolean leaf"),
                            )
                        })
                    })
                    .identity(),
            },
        }
    }
}

impl KernelTerm {
    /// Preserve a binder or the exact written predicate used by machine guard readers.
    pub(in crate::kernel) fn written_boolean_atom(&self) -> Option<StoredConditionTerm> {
        if self.ty() == &KernelType::Bool
            && matches!(
                self.node(),
                KernelTermNode::Variable(_)
                    | KernelTermNode::BoolLiteral(_)
                    | KernelTermNode::BoolOverflow { .. }
            )
        {
            return StoredConditionTerm::from_root(self.clone());
        }
        KernelTermExport::condition(self)
            .ok()
            .map(StoredConditionTerm::from_native_input)
    }

    /// A native constructor already produced this exact output. Reuse it in
    /// the existing compatibility slot; reading it must not export its operands
    /// again or change its canonical native spelling.
    pub(crate) fn retain_old_condition_output(&self, value: OldConditionTerm) {
        if matches!(self.node(), KernelTermNode::BoolLiteral(_)) {
            return;
        }
        self.0.argument_leaf.get_or_init(|| {
            Box::new(PureFunctionArgument::Value(ProgramValue::Bool(
                OldMachineTerm::bool_cast_raw(MachineIntegerType::UInt8, value),
            )))
        });
    }

    /// Borrow an output already supplied by a native producer or requested by
    /// a compatibility consumer. This must not initialize the slot: its
    /// initializer itself reads BooleanOperandView::native().
    pub(crate) fn cached_condition_output(&self) -> Option<&OldConditionTerm> {
        let PureFunctionArgument::Value(ProgramValue::Bool(OldMachineTerm::BoolCast {
            value, ..
        })) = self.0.argument_leaf.get()?.as_ref()
        else {
            return None;
        };
        let BooleanOperandView::Native(input) = value.operand_view() else {
            return None;
        };
        Some(input)
    }

    pub(crate) fn old_boolean_value(&self) -> Option<&ProgramValue> {
        let PureFunctionArgument::Value(value) = self.old_boolean_argument()? else {
            unreachable!("Boolean storage descriptor")
        };
        Some(value)
    }

    pub(crate) fn requires_stored_boolean(&self) -> bool {
        BooleanOperandView::Shared(self).is_bool_value_form()
            || matches!(
                self.node(),
                KernelTermNode::IntegerCompare { .. }
                    | KernelTermNode::BoolCompare { .. }
                    | KernelTermNode::BoolOverflow { .. }
            )
    }

    pub(crate) fn boolean_value(&self) -> Option<ProgramValue> {
        // This owned value may outlive its producer. Caching it on the node
        // itself would make the node own itself.
        if self.requires_stored_boolean()
            && (matches!(self.node(), KernelTermNode::BoolCompare { .. })
                || self.cached_condition_output().is_none())
        {
            return Some(ProgramValue::Bool(OldMachineTerm::BoolCast {
                to: MachineIntegerType::UInt8,
                value: StoredConditionTerm::from_root(self.clone()).expect("logical Bool"),
            }));
        }
        self.old_boolean_value().cloned()
    }

    pub(crate) fn old_boolean_argument(&self) -> Option<&PureFunctionArgument> {
        if self.ty() == &KernelType::Program(ProgramType::Bool)
            && let KernelTermNode::Variable(variable) = self.node()
        {
            return Some(
                self.0
                    .argument_leaf
                    .get_or_init(|| {
                        Box::new(PureFunctionArgument::Value(ProgramValue::Bool(
                            OldMachineTerm::Variable(*variable),
                        )))
                    })
                    .as_ref(),
            );
        }
        if self.ty() != &KernelType::Bool {
            return None;
        }
        if let Some(value) = self.0.argument_leaf.get() {
            return Some(value);
        }
        if let KernelTermNode::BoolLiteral(value) = self.node() {
            return Some(
                self.0
                    .argument_leaf
                    .get_or_init(|| {
                        Box::new(PureFunctionArgument::Value(ProgramValue::bool_constant(
                            *value,
                        )))
                    })
                    .as_ref(),
            );
        }
        let condition = KernelTermExport::condition(self).ok()?;
        Some(
            self.0
                .argument_leaf
                .get_or_init(|| {
                    // Integer comparison export constructs a nonconstant
                    // condition directly. Its storage wrapper needs no second
                    // constant-folding constructor.
                    let value = if matches!(self.node(), KernelTermNode::IntegerCompare { .. }) {
                        OldMachineTerm::bool_cast_raw(MachineIntegerType::UInt8, condition)
                    } else {
                        OldMachineTerm::bool_cast(MachineIntegerType::UInt8, condition)
                    };
                    Box::new(PureFunctionArgument::Value(ProgramValue::Bool(value)))
                })
                .as_ref(),
        )
    }
}
