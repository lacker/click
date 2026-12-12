use super::*;
use crate::kernel::RetainedInt64;
#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::{CompareRelation, SharedAddress, SharedAddressOffset, WrittenPointerEquality};
use crate::kernel::{MachineCastSpelling, cast_term};

use num_traits::ToPrimitive;

/// One variable substitution, bitvector or pointer, as the structural walks
/// below see it. The walks over statements, states, resources, propositions
/// and their parts are shared; each method is a leaf where the two
/// substitutions differ, and keeps that substitution's own rule.
trait VariableSubstitution {
    /// Whether condition-evaluation and resource-composition facts are
    /// rewritten. Pointer substitution rewrites them; bitvector substitution
    /// has always left them as they are.
    const SUBSTITUTES_CONDITION_EVIDENCE: bool;

    fn from(&self) -> Variable;
    fn bitvector(&self, term: &OldMachineTerm) -> OldMachineTerm;
    fn stored_word(&self, word: &StoredMachineTerm) -> StoredMachineTerm;
    fn allocation_size(&self, size: &AllocationSize) -> AllocationSize {
        size.map_stored_bytes(|word| self.stored_word(word))
    }
    fn integer(&self, term: &IntegerTerm) -> IntegerTerm;
    fn stored_integer_root(&self, root: KernelTerm) -> KernelTerm;

    fn pointer(&self, pointer: &Address) -> Address;
    /// The address of a local's storage slot.
    fn local_slot(&self, pointer: &Address) -> Address;
    fn term(&self, term: &Term) -> Term;
    fn condition(&self, condition: &StoredConditionTerm) -> StoredConditionTerm;
    fn condition_root(&self, condition: &KernelTerm) -> Option<KernelTerm>;
    fn written_pointer_equality(&self, pair: WrittenPointerEquality<'_>) -> StoredConditionTerm;
    fn stored_overflow(&self, condition: &StoredConditionTerm) -> Option<StoredConditionTerm>;
    fn stored_condition(&self, condition: &StoredConditionTerm) -> StoredConditionTerm {
        if let Some(root) = condition.root() {
            if let Some(mapped) = self.condition_root(root) {
                return StoredConditionTerm::from_root(mapped)
                    .expect("logical condition substitution");
            }
            // Some machine payloads need the written substitution. Recover
            // the exact operands of this producer even after a refused walk.
            if let Some(pair) = condition.pointer_equality() {
                return pair.with_written(|pair| self.written_pointer_equality(pair));
            }
        }
        if condition.producer_view().variable().is_some()
            && let Some(mapped) = self.condition_root(&condition.kernel_operand())
        {
            return StoredConditionTerm::from_root(mapped).expect("Boolean variable substitution");
        }
        self.stored_overflow(condition)
            .unwrap_or_else(|| self.condition(condition))
    }
    fn program_value(&self, value: &ProgramValue) -> ProgramValue;
    fn expression_value(&self, value: &ExecutionValue) -> ExecutionValue;
    /// Native program-value storage applies its existing typed literal
    /// constructor after substitution. Keep that carrier without exporting a
    /// common expression; only an atomic literal crosses this boundary.
    fn stored_program_value(&self, value: &ExecutionValue) -> ExecutionValue {
        let rewritten = self.expression_value(value);
        if let Some(root) = rewritten.shared()
            && let KernelTermNode::MachineLiteral(literal) = root.node()
            && let Some(format) = MachineIntegerType::from_program_type(rewritten.program_type())
        {
            if value.shared() != Some(root)
                && let Some(bits) = MachineOperandView::Shared(root).written_word32()
            {
                match format {
                    MachineIntegerType::Int8 if i8::try_from(bits as i32).is_ok() => {
                        return KernelTerm::written_machine_literal(format, u128::from(bits as u8))
                            .into();
                    }
                    MachineIntegerType::UInt8 if u8::try_from(bits).is_ok() => {
                        return KernelTerm::written_machine_literal(format, u128::from(bits))
                            .into();
                    }
                    MachineIntegerType::Int16 if i16::try_from(bits as i32).is_ok() => {
                        return KernelTerm::written_machine_literal(
                            format,
                            u128::from(bits as u16),
                        )
                        .into();
                    }
                    MachineIntegerType::UInt32
                        if matches!(literal.written_bits(), (MachineIntegerType::Int32, _)) =>
                    {
                        return KernelTerm::written_machine_literal(format, u128::from(bits))
                            .into();
                    }
                    MachineIntegerType::UInt16 if u16::try_from(bits).is_ok() => {
                        return KernelTerm::written_machine_literal(format, u128::from(bits))
                            .into();
                    }
                    _ => {}
                }
            }
            let Some(raw) = literal.value_at(format) else {
                return rewritten;
            };
            let normalized = self.program_value(&raw);
            if normalized != raw {
                return KernelTermImport::default()
                    .argument(&PureFunctionArgument::Value(normalized))
                    .into();
            }
        }
        rewritten
    }

    fn stored_cell(&self, cell: &StoredMemoryValue) -> StoredMemoryValue {
        if cell.value().shared().is_some() && cell.value().machine().is_some() {
            return StoredMemoryValue::from(self.stored_program_value(cell.value()))
                .with_observed(cell.is_observed());
        }
        cell.with_native_value(self.program_value(cell.native()))
    }

    fn program_expression(&self, expression: &ProgramExpression) -> ProgramExpression;
    fn memory(&self, memory: &SymbolicMemory) -> SymbolicMemory;
    fn algebraic_term(&self, term: &AlgebraicTerm) -> AlgebraicTerm;
    fn spec_expression(&self, expression: &SpecExpression) -> SpecExpression;
    fn spec_integer(&self, expression: &SpecIntegerExpression) -> SpecIntegerExpression;
    fn spec_proposition(&self, proposition: &SpecProposition) -> SpecProposition;
}

enum MachineReplacement<'a> {
    Written(&'a OldMachineTerm),
    Retained(StoredMachineTerm),
}

struct BitvectorSubstitution<'a> {
    from: Variable,
    to: MachineReplacement<'a>,
}

impl<'a> BitvectorSubstitution<'a> {
    fn new(from: Variable, to: &'a OldMachineTerm) -> Self {
        Self {
            from,
            to: MachineReplacement::Written(to),
        }
    }

    fn from_operand(from: Variable, to: MachineOperandView<'a>) -> Self {
        match to {
            MachineOperandView::Old(written) => Self::new(from, written),
            MachineOperandView::Shared(root) => Self {
                from,
                to: MachineReplacement::Retained(
                    StoredMachineTerm::from_value(root.clone().into())
                        .expect("machine replacement"),
                ),
            },
        }
    }

    fn operand(&self) -> MachineOperandView<'_> {
        match &self.to {
            MachineReplacement::Written(written) => MachineOperandView::Old(written),
            MachineReplacement::Retained(stored) => stored.operand_view(),
        }
    }

    fn written(&self) -> &OldMachineTerm {
        match &self.to {
            MachineReplacement::Written(written) => written,
            MachineReplacement::Retained(stored) => stored.old_form(),
        }
    }
    fn fold_child(&self, root: &KernelTerm) -> KernelTerm {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        let from = OldMachineTerm::var(self.from);
        let mut rewrite = TermRewrite::for_bits(MachineOperandView::Old(&from), self.operand());
        rewrite.enable_registered_load_resolution();
        let rewritten = rewrite.shared_machine_operand(root);
        if rewrite.refusal().is_none()
            && let Some(value) = rewritten
        {
            return value;
        }
        // Total variable substitution also handles children outside the checked
        // rewrite fragment. Only that selected child needs its written form.
        let written = KernelTermExport::machine(root).expect("machine fold child");
        let value = self.bitvector(&written);
        KernelTerm::retained_machine_operand_in(
            &mut KernelTermImport::for_exact_field_inputs(),
            MachineIntegerType::Int32,
            MachineOperandView::Old(&value),
        )
    }

    fn machine_fold(&self, fold: &KernelFold) -> KernelTerm {
        let [start, end, initial, body] = &fold.arguments;
        let mut body = body.clone();
        let mut binders = [fold.accumulator, fold.item];
        if !binders.contains(&self.from) {
            let replacement = super::variable_collection::machine_capture_variables(self.operand());
            if binders.iter().any(|binder| replacement.contains(binder)) {
                let mut reserved = replacement.clone();
                reserved.extend([self.from, fold.accumulator, fold.item]);
                let operand = MachineOperandView::Shared(&body);
                reserved.extend(super::variable_collection::machine_capture_variables(
                    operand,
                ));
                collect_machine_bound_variables(operand, &mut reserved);
                let mut fresh = KernelVariableGenerator::fresh_for(0, reserved);
                for binder in &mut binders {
                    if replacement.contains(binder) {
                        let next = fresh.next();
                        body = BitvectorSubstitution::new(*binder, &OldMachineTerm::var(next))
                            .fold_child(&body);
                        *binder = next;
                    }
                }
            }
            body = self.fold_child(&body);
        }
        let [accumulator, item] = binders;
        let result = KernelFold {
            index: fold.index,
            accumulator,
            item,
            arguments: [
                self.fold_child(start),
                self.fold_child(end),
                self.fold_child(initial),
                body,
            ],
            names: fold.names.clone(),
        };
        result
            .simplify_machine()
            .unwrap_or_else(|| result.into_term())
    }

    fn pointer_value(&self, pointer: &Pointer) -> Pointer {
        let Some(source) = pointer.counted_application() else {
            return pointer.map_pointers(
                |address| self.pointer(address),
                |count| self.bitvector(count),
            );
        };
        let count = self.counted_application(source);
        // Data, provenance, and count may share a producer or have independently
        // written, numerically equal calls. Rewrite each selected payload once.
        let mut applications =
            std::collections::HashMap::from([(source.payload_id(), count.clone())]);
        let mapped = pointer.map_address_fields(|address| {
            let AddressBase::PureFunctionApplication(old) = &address.base else {
                return self.pointer(address);
            };
            let application = applications
                .entry(old.payload_id())
                .or_insert_with(|| self.counted_application(old));
            Address::new(
                AddressBase::PureFunctionApplication(application.clone()),
                substitute_bitvector_variable_in_pointer_offset(
                    &address.offset,
                    self.from,
                    self.operand(),
                ),
            )
        });
        if count.payload_id() == source.payload_id() {
            mapped
        } else {
            mapped.with_replaced_typed_count(KernelTerm::application_count(&count))
        }
    }

    fn counted_application(&self, application: &SharedPureApplication) -> SharedPureApplication {
        let arguments: Vec<_> = application
            .arguments()
            .iter()
            .map(|argument| walk_pure_function_argument(argument, self))
            .collect();
        // Numeric equality can identify distinct written arguments. Reuse the
        // producer only when the replacement could not affect a slot.
        if arguments == application.arguments()
            && super::variable_collection::application_arguments_exclude_variable(
                application,
                self.from,
            )
        {
            return application.clone();
        }
        SharedPureApplication::intern(application.name().to_owned(), arguments)
    }
}

impl VariableSubstitution for BitvectorSubstitution<'_> {
    const SUBSTITUTES_CONDITION_EVIDENCE: bool = false;

    fn from(&self) -> Variable {
        self.from
    }
    fn bitvector(&self, term: &OldMachineTerm) -> OldMachineTerm {
        substitute_written_bits(term, self)
    }
    fn stored_word(&self, word: &StoredMachineTerm) -> StoredMachineTerm {
        if word.operand_view().variable() == Some(&self.from)
            && let MachineOperandView::Shared(replacement) = self.operand()
        {
            let format = MachineIntegerType::from_program_type(word.value().program_type())
                .expect("stored word format");
            return StoredMachineTerm::from_value(
                replacement.with_machine_observation_type(format).into(),
            )
            .expect("machine replacement");
        }
        let root = word
            .root()
            .expect("a substituted stored word carries its root");
        let format = MachineIntegerType::from_program_type(word.value().program_type())
            .expect("stored word format");
        let rewritten = match root.node() {
            KernelTermNode::MachineLiteral(_) | KernelTermNode::ThreadHandle(_) => {
                return word.clone();
            }
            KernelTermNode::Variable(var) => {
                let source = OldMachineTerm::var(*var);
                let next = self.bitvector(&source);
                return if next == source {
                    word.clone()
                } else {
                    StoredMachineTerm::new(format, next)
                };
            }
            KernelTermNode::Fold(fold) => self.machine_fold(fold),
            KernelTermNode::MemoryLoad { .. } => {
                let Some(read) =
                    substitute_read(MachineOperandView::Shared(root), self.from, self.operand())
                else {
                    return word.clone();
                };
                read.operand(format)
            }
            KernelTermNode::IntegerAddress {
                address,
                object_class,
                ..
            } => {
                let pointer = self.pointer(address.written().expect("written integer address"));
                KernelTerm::rewritten_integer_address(format, &pointer, object_class.clone())
            }
            KernelTermNode::ApplicationCount(count) => {
                KernelTerm::application_count(&self.counted_application(&count.application))
            }
            KernelTermNode::IntegerToMachine {
                destination,
                operand,
            } => KernelTerm::integer_to_machine(
                *destination,
                self.stored_integer_root(operand.clone()),
            )
            .expect("mathematical integer operand"),
            // Renaming preserves written comparisons, including reflexive ones.
            KernelTermNode::BoolCast {
                destination,
                operand,
            } if !crate::kernel::proof::term_rewrite::renaming()
                && let Some(condition) = self.condition_root(operand) =>
            {
                KernelTerm::boolean_cast(*destination, condition)
            }
            _ => {
                let source = OldMachineTerm::var(self.from);
                let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits(
                    MachineOperandView::Old(&source),
                    self.operand(),
                );
                rewrite
                    .shared_machine_operand(root)
                    .expect("substitution rewrites a stored word's root")
            }
        };
        StoredMachineTerm::from_root(rewritten.with_machine_observation_type(format))
            .expect("stored machine conversion")
    }
    fn integer(&self, term: &IntegerTerm) -> IntegerTerm {
        substitute_bitvector_variable_in_integer(term, self.from, self.operand())
    }
    fn stored_integer_root(&self, root: KernelTerm) -> KernelTerm {
        if root.is_mathematical_integer() {
            return root;
        }
        let source = OldMachineTerm::var(self.from);
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
            &source,
            self.operand(),
        );
        let result = rewrite.retained_integer_field(&root);
        if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
            return refused_substitution(error, root);
        }
        if let Some(result) = result {
            return result;
        }
        let value = self.integer(root.integer_native_compat().expect("Integer field"));
        KernelTermImport::for_exact_field_inputs().integer(&value.into())
    }
    fn pointer(&self, pointer: &Address) -> Address {
        substitute_bitvector_variable_in_pointer(pointer, self.from, self.operand())
    }
    fn local_slot(&self, pointer: &Address) -> Address {
        pointer.clone()
    }
    fn term(&self, term: &Term) -> Term {
        match term {
            Term::Condition(condition) => Term::Condition(self.stored_condition(condition)),
            Term::Bitvector32(word) => Term::Bitvector32(self.stored_word(word)),
            Term::ProgramValue(value) => {
                Term::ProgramValue(self.stored_program_value(value.value()).into())
            }
            // Machine and Integer binders are distinct, even with the same variable identity.
            Term::Integer(integer) => Term::Integer(self.integer(integer.old_form()).into()),
            Term::PointerOffset(offset) => Term::PointerOffset(
                substitute_bitvector_variable_in_stored_offset(offset, self.from, self.operand()),
            ),
            Term::Sequence(sequence) => Term::Sequence(walk_sequence(sequence, self)),
            Term::Algebraic(term) => Term::Algebraic(self.algebraic_field(term)),
            // A point names a place, not a term: substitution keeps it.
            Term::ArrayReadPoint(point) => Term::ArrayReadPoint(point.clone()),
            Term::ExecutionState(state) => {
                Term::ExecutionState(Box::new(walk_execution_state(state, self)))
            }
        }
    }
    fn condition(&self, condition: &StoredConditionTerm) -> StoredConditionTerm {
        substitute_bitvector_variable_in_condition(condition, self.from, self.operand())
    }
    fn condition_root(&self, condition: &KernelTerm) -> Option<KernelTerm> {
        substitute_bitvector_variable_in_common_condition(condition, self.from, self.operand())
    }
    fn written_pointer_equality(&self, pair: WrittenPointerEquality<'_>) -> StoredConditionTerm {
        match pair {
            WrittenPointerEquality::Offset(offsets) => {
                let [left, right] = offsets.map(|offset| {
                    substitute_bitvector_variable_in_pointer_offset(
                        offset,
                        self.from,
                        self.operand(),
                    )
                });
                if crate::kernel::proof::term_rewrite::renaming() {
                    WrittenPointerEquality::Offset([&left, &right]).stored()
                } else {
                    StoredConditionTerm::address_offset_equal(&left, &right)
                }
            }
            WrittenPointerEquality::Pointer(pointers) => {
                let values = pointers.map(|pointer| self.pointer_value(pointer));
                WrittenPointerEquality::Pointer(values.each_ref()).stored()
            }
            WrittenPointerEquality::Address([left, right]) => {
                substitute_written_address_equality(left, right, self)
            }
        }
    }
    fn stored_overflow(&self, condition: &StoredConditionTerm) -> Option<StoredConditionTerm> {
        let (format, operation, operands) = condition.producer_view().overflow()?;
        let written = operands.map(MachineOperandView::written_predicate_operand);
        Some(substitute_machine_predicate(
            crate::kernel::BitvectorComparisonOp::Overflows(format, operation),
            written.each_ref().map(|operand| operand.as_ref()),
            self,
        ))
    }
    fn program_value(&self, value: &ProgramValue) -> ProgramValue {
        substitute_bitvector_variable_in_program_value(value, self.from, self.operand())
    }
    fn expression_value(&self, value: &ExecutionValue) -> ExecutionValue {
        if let Some(root) = value.shared() {
            let source = OldMachineTerm::var(self.from);
            if let Some(rewritten) = crate::kernel::proof::term_rewrite::TermRewrite::for_bits(
                MachineOperandView::Old(&source),
                self.operand(),
            )
            .shared_machine_operand(root)
            {
                return rewritten.into();
            }
        }
        self.program_value(&value.native()).into()
    }
    fn program_expression(&self, expression: &ProgramExpression) -> ProgramExpression {
        substitute_bitvector_variable_in_program_expression(expression, self.from, self.operand())
    }
    fn memory(&self, memory: &SymbolicMemory) -> SymbolicMemory {
        substitute_bitvector_variable_in_memory(memory, self.from, self.operand())
    }
    fn algebraic_term(&self, term: &AlgebraicTerm) -> AlgebraicTerm {
        self.algebraic_field(&term.clone().into())
            .into_native_compat()
    }
    fn spec_expression(&self, expression: &SpecExpression) -> SpecExpression {
        substitute_bitvector_variable_in_spec_expression(expression, self.from, self.operand())
    }
    fn spec_integer(&self, expression: &SpecIntegerExpression) -> SpecIntegerExpression {
        substitute_bitvector_variable_in_spec_integer(expression, self.from, self.operand())
    }
    fn spec_proposition(&self, proposition: &SpecProposition) -> SpecProposition {
        substitute_bitvector_variable_in_spec_proposition(proposition, self.from, self.operand())
    }
}

struct PointerSubstitution<'a> {
    from: Variable,
    to: &'a Address,
}

impl VariableSubstitution for PointerSubstitution<'_> {
    const SUBSTITUTES_CONDITION_EVIDENCE: bool = true;

    fn from(&self) -> Variable {
        self.from
    }
    fn bitvector(&self, term: &OldMachineTerm) -> OldMachineTerm {
        term.clone()
    }
    fn stored_word(&self, word: &StoredMachineTerm) -> StoredMachineTerm {
        word.clone()
    }
    fn integer(&self, term: &IntegerTerm) -> IntegerTerm {
        term.clone()
    }
    fn stored_integer_root(&self, root: KernelTerm) -> KernelTerm {
        root
    }
    fn pointer(&self, pointer: &Address) -> Address {
        substitute_pointer_variable_in_pointer(pointer, self.from, self.to)
    }
    fn local_slot(&self, pointer: &Address) -> Address {
        self.pointer(pointer)
    }
    fn term(&self, term: &Term) -> Term {
        substitute_pointer_variable_in_term(term, self.from, self.to)
    }
    fn condition(&self, condition: &StoredConditionTerm) -> StoredConditionTerm {
        substitute_pointer_variable_in_condition(condition, self.from, self.to)
    }
    fn condition_root(&self, condition: &KernelTerm) -> Option<KernelTerm> {
        substitute_pointer_variable_in_common_condition(condition, self.from, self.to)
    }
    fn written_pointer_equality(&self, pair: WrittenPointerEquality<'_>) -> StoredConditionTerm {
        match pair {
            WrittenPointerEquality::Offset(_) => pair.stored(),
            WrittenPointerEquality::Address([left, right]) => {
                substitute_written_address_equality(left, right, self)
            }
            WrittenPointerEquality::Pointer([left, right]) => {
                // The native rewriter reserves carriers across both operands
                // and owns the refusal result of a full-pointer rewrite.
                crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(
                    self.from, self.to,
                )
                .substitute_written_pointer_comparison(left, right)
            }
        }
    }
    fn stored_overflow(&self, condition: &StoredConditionTerm) -> Option<StoredConditionTerm> {
        condition
            .producer_view()
            .overflow()
            .map(|_| condition.clone())
    }
    fn program_value(&self, value: &ProgramValue) -> ProgramValue {
        substitute_pointer_variable_in_program_value(value, self.from, self.to)
    }
    fn expression_value(&self, value: &ExecutionValue) -> ExecutionValue {
        if let Some(root) = value.shared()
            && let Some(rewritten) =
                crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(
                    self.from, self.to,
                )
                .shared_machine_operand(root)
        {
            return rewritten.into();
        }
        self.program_value(&value.native()).into()
    }
    fn program_expression(&self, expression: &ProgramExpression) -> ProgramExpression {
        substitute_pointer_variable_in_program_expression(expression, self.from, self.to)
    }
    fn memory(&self, memory: &SymbolicMemory) -> SymbolicMemory {
        substitute_pointer_variable_in_memory(memory, self.from, self.to)
    }
    fn algebraic_term(&self, term: &AlgebraicTerm) -> AlgebraicTerm {
        substitute_pointer_variable_in_algebraic_term(term, self.from, self.to)
    }
    fn spec_expression(&self, expression: &SpecExpression) -> SpecExpression {
        substitute_pointer_variable_in_spec_expression(expression, self.from, self.to)
    }
    fn spec_integer(&self, expression: &SpecIntegerExpression) -> SpecIntegerExpression {
        substitute_pointer_variable_in_spec_integer(expression, self.from, self.to)
    }
    fn spec_proposition(&self, proposition: &SpecProposition) -> SpecProposition {
        substitute_pointer_variable_in_spec_proposition(proposition, self.from, self.to)
    }
}

pub(crate) fn substitute_bitvector_variable_in_proposition<'a>(
    proposition: &Proposition,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> Proposition {
    walk_proposition(
        proposition,
        &BitvectorSubstitution::from_operand(from, to.into()),
    )
}

/// Substitution for proof search: `None` when the enclosing work budget runs
/// out during the walk. The exhaustion is already recorded as the tactic's
/// pending limit, so the search drops this instance and the tactic reports an
/// unsuccessful search instead of a partial proposition.
pub(crate) fn try_substitute_bitvector_variable_in_proposition<'a>(
    proposition: &Proposition,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> Option<Proposition> {
    let previous = BUDGETED_WALK.with(|walk| walk.replace(Some(false)));
    let result = walk_proposition(
        proposition,
        &BitvectorSubstitution::from_operand(from, to.into()),
    );
    let exhausted = BUDGETED_WALK.with(|walk| walk.replace(previous)) == Some(true);
    (!exhausted).then_some(result)
}

thread_local! {
    /// `Some(exhausted)` inside [`try_substitute_bitvector_variable_in_proposition`].
    /// Every substitution the walk performs, including ones its helpers start
    /// afresh, reports an exhausted work budget here instead of panicking.
    static BUDGETED_WALK: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

/// A budgeted walk records an exhausted work budget and continues with the
/// unrewritten input, which its caller then discards. Any other refusal, and
/// any refusal outside a budgeted walk, is an invariant failure.
fn refused_substitution<T>(error: IntegerPureSubstitutionError, unchanged: T) -> T {
    if error == IntegerPureSubstitutionError::WorkLimitExceeded
        && BUDGETED_WALK.with(|walk| {
            walk.get().is_some() && {
                walk.set(Some(true));
                true
            }
        })
    {
        return unchanged;
    }
    panic!("integer substitution refused: {error}")
}

/// Restate an exit fact using a scalar equality from that exit. An effect
/// summary already describes a checked transition between recorded memory
/// states. Retain that entire fact, even within a previous exit disjunction.
pub(in crate::kernel) fn restate_loop_exit_scalar<'a>(
    proposition: &Proposition,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> Proposition {
    substitute_bitvector_variable_in_proposition(proposition, from, to)
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_execution_statement<'a>(
    statement: &ProgramStatement,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> ProgramStatement {
    walk_execution_statement(
        statement,
        &BitvectorSubstitution::from_operand(from, to.into()),
    )
}

#[cfg(test)]
fn substitute_bitvector_variable_in_execution_state<'a>(
    state: &ExecutionState,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> ExecutionState {
    walk_execution_state(state, &BitvectorSubstitution::from_operand(from, to.into()))
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_resource<'a>(
    resource: &Resource,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> Resource {
    walk_resource(
        resource,
        &BitvectorSubstitution::from_operand(from, to.into()),
    )
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_program_function<'a>(
    function: &ProgramFunction,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> ProgramFunction {
    walk_program_function(
        function,
        &BitvectorSubstitution::from_operand(from, to.into()),
    )
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_resource_spec<'a>(
    resource: &ResourceSpec,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> ResourceSpec {
    walk_resource_spec(
        resource,
        &BitvectorSubstitution::from_operand(from, to.into()),
    )
}

pub(crate) fn substitute_pointer_variable_in_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &Address,
) -> Proposition {
    walk_proposition(proposition, &PointerSubstitution { from, to })
}

/// Bind a pointer witness without discarding its subobject provenance.
pub(crate) fn substitute_pointer_value_in_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &Pointer,
) -> Result<Proposition, String> {
    let c = std::collections::BTreeMap::from([(
        from,
        crate::kernel::proof::term_rewrite::TypedProgramValueReplacement::Pointer(to.clone()),
    )]);
    let integers = Default::default();
    let algebraic = Default::default();
    let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_typed_variables(
        &c, &integers, &algebraic,
    );
    let result = rewrite.substitute_proposition(proposition);
    match rewrite.refusal() {
        None => Ok(result),
        Some(reason) => Err(format!("pointer witness substitution refused: {reason:?}")),
    }
}

fn substitute_pointer_variable_in_algebraic_value(
    value: &AlgebraicValue,
    from: Variable,
    to: &Address,
) -> AlgebraicValue {
    walk_algebraic_value(value, &PointerSubstitution { from, to })
}

fn substitute_pointer_variable_in_pure_function_argument(
    argument: &PureFunctionArgument,
    from: Variable,
    to: &Address,
) -> PureFunctionArgument {
    walk_pure_function_argument(argument, &PointerSubstitution { from, to })
}

fn substitute_pointer_variable_in_sequence(
    sequence: &SequenceTerm,
    from: Variable,
    to: &Address,
) -> SequenceTerm {
    walk_sequence(sequence, &PointerSubstitution { from, to })
}

#[cfg(test)]
fn substitute_pointer_variable_in_execution_statement(
    statement: &ProgramStatement,
    from: Variable,
    to: &Address,
) -> ProgramStatement {
    walk_execution_statement(statement, &PointerSubstitution { from, to })
}

fn substitute_pointer_variable_in_execution_state(
    state: &ExecutionState,
    from: Variable,
    to: &Address,
) -> ExecutionState {
    walk_execution_state(state, &PointerSubstitution { from, to })
}

#[cfg(test)]
fn substitute_pointer_variable_in_resource(
    resource: &Resource,
    from: Variable,
    to: &Address,
) -> Resource {
    walk_resource(resource, &PointerSubstitution { from, to })
}

#[cfg(test)]
fn substitute_pointer_variable_in_program_function(
    function: &ProgramFunction,
    from: Variable,
    to: &Address,
) -> ProgramFunction {
    walk_program_function(function, &PointerSubstitution { from, to })
}

fn walk_algebraic_value<'a, S: VariableSubstitution + ?Sized>(
    value: impl Into<ResourceFieldValue<'a>>,
    s: &S,
) -> AlgebraicValue {
    match value.into() {
        ResourceFieldValue::Program(value) => AlgebraicValue::Program(s.program_value(value)),
        ResourceFieldValue::Integer(value) => AlgebraicValue::Integer(s.integer(value)),
        ResourceFieldValue::Algebraic(value) => AlgebraicValue::Algebraic(s.algebraic_term(value)),
    }
}

fn walk_program_expression_outcome<S: VariableSubstitution + ?Sized>(
    outcome: &ExpressionOutcome<StoredProgramValue>,
    s: &S,
) -> ExpressionOutcome<StoredProgramValue> {
    match outcome {
        ExpressionOutcome::Value(value) => ExpressionOutcome::Value(StoredProgramValue::from(
            s.stored_program_value(value.value()),
        )),
        ExpressionOutcome::UndefinedBehavior(kind) => {
            ExpressionOutcome::UndefinedBehavior(kind.clone())
        }
        ExpressionOutcome::RuntimeError(kind) => ExpressionOutcome::RuntimeError(kind.clone()),
    }
}

fn walk_program_function<S: VariableSubstitution + ?Sized>(
    function: &ProgramFunction,
    s: &S,
) -> ProgramFunction {
    let mut interface = function.contract_interface().clone();
    interface.resource_requires = function
        .resource_requires()
        .iter()
        .map(|resource| walk_resource_spec(resource, s))
        .collect();
    interface.resource_ensures = function
        .resource_ensures()
        .iter()
        .map(|resource| walk_resource_spec(resource, s))
        .collect();
    interface.resource_constructors = function
        .resource_constructors()
        .iter()
        .map(|resource| walk_resource_spec(resource, s))
        .collect();
    interface.contract_requires = function
        .contract_requires()
        .iter()
        .map(|proposition| s.spec_proposition(proposition))
        .collect();
    interface.contract_ensures = function
        .contract_ensures()
        .iter()
        .map(|proposition| s.spec_proposition(proposition))
        .collect();
    interface.exceptional_ensures = function
        .exceptional_ensures()
        .iter()
        .map(|proposition| s.spec_proposition(proposition))
        .collect();
    interface.contract_mutable = function
        .contract_mutable()
        .iter()
        .map(|segment| walk_memory_segment(segment, s))
        .collect();
    // The declared measure is read at states like a `requires` is, so it is
    // rewritten with them; leaving it behind would make a substituted
    // interface rank the recursion by the pre-substitution names.
    interface.recursion_measure = interface
        .recursion_measure
        .iter()
        .map(|measure| walk_ranking_component(measure, s))
        .collect();
    interface.composite_resource_definitions = function
        .composite_resource_definitions()
        .iter()
        .map(|definition| CompositeResourceDefinition {
            resource_parameters: definition
                .resource_parameters
                .iter()
                .map(|spec| walk_resource_spec(spec, s))
                .collect(),
            instance_schema: definition.instance_schema.clone(),
            thread_confined: definition.thread_confined,
            contains_mutex_authority: definition.contains_mutex_authority,
            authorized: definition.authorized,
            sealed: definition.sealed,
            reaches_population: definition.reaches_population,
            owned_footprint_unnamed: definition.owned_footprint_unnamed,
            fact_source_indices: definition.fact_source_indices.clone(),
            fact_source_spellings: definition.fact_source_spellings.clone(),
            name: definition.name.clone(),
            parameters: definition.parameters.clone(),
            witnesses: definition.witnesses.clone(),
            condition: definition
                .condition
                .as_ref()
                .map(|condition| s.spec_proposition(condition)),
            matched: definition.matched.as_ref().map(|body| ResourceMatchBody {
                field_index: body.field_index,
                algebraic_type: body.algebraic_type.clone(),
                arms: body
                    .arms
                    .iter()
                    .map(|arm| ResourceMatchArm {
                        children: arm
                            .children
                            .iter()
                            .map(|child| ResourceChildSpec {
                                name: child.name.clone(),
                                resource: child.resource.clone(),
                                binding: child.binding,
                                field_bindings: child.field_bindings.clone(),
                                arguments: child
                                    .arguments
                                    .iter()
                                    .map(|argument| s.spec_expression(argument))
                                    .collect(),
                            })
                            .collect(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        binding_types: arm.binding_types.clone(),
                        binding_variables: arm.binding_variables.clone(),
                        contains: arm
                            .contains
                            .iter()
                            .map(|resource| walk_resource_spec(resource, s))
                            .collect(),
                        facts: arm
                            .facts
                            .iter()
                            .map(|fact| s.spec_proposition(fact))
                            .collect(),
                    })
                    .collect(),
            }),
            recursive: definition.recursive,
            matched_recursive: definition.matched_recursive,
            facts_read_counts: definition.facts_read_counts,
            facts_claim_liveness: definition.facts_claim_liveness,
            contains: definition
                .contains
                .iter()
                .map(|resource| walk_resource_spec(resource, s))
                .collect(),
            children: definition
                .children
                .iter()
                .map(|child| ResourceChildSpec {
                    arguments: child
                        .arguments
                        .iter()
                        .map(|argument| s.spec_expression(argument))
                        .collect(),
                    ..child.clone()
                })
                .collect(),
            facts: definition
                .facts
                .iter()
                .map(|fact| s.spec_proposition(fact))
                .collect(),
        })
        .collect();
    interface.predicate_unfoldings = function
        .predicate_unfoldings()
        .iter()
        .map(|unfolding| PredicateUnfolding {
            requirement_source: unfolding.requirement_source.clone(),
            clause: unfolding.clause,
            predicate: s.spec_proposition(&unfolding.predicate),
            body: s.spec_proposition(&unfolding.body),
        })
        .collect();
    interface.resource_transfer_rule = std::sync::Arc::new(
        crate::kernel::functions::SummaryResourceTransferRule::compile(&interface),
    );
    ProgramFunction {
        program_entry: function.program_entry,
        name: function.name.clone(),
        inline_body: function.inline_body,
        body: walk_execution_statement(function.body(), s),
        source_body: walk_execution_statement(function.source_body(), s),
        control_targets: std::sync::Arc::new(
            function
                .control_targets
                .iter()
                .map(|(identity, target)| {
                    (
                        *identity,
                        ControlTarget {
                            statement_index: target.statement_index,
                            remaining: std::sync::Arc::new(walk_execution_statement(
                                &target.remaining,
                                s,
                            )),
                        },
                    )
                })
                .collect(),
        ),
        contract_interface: std::sync::Arc::new(interface),
        global_variables: function.global_variables.clone(),
        global_arrays: function.global_arrays.clone(),
        static_variables: function.static_variables.clone(),
        static_storage: function.static_storage.clone(),
        string_literals: function.string_literals.clone(),
        address_taken_locals: Default::default(),
        loop_source_index: Default::default(),
        callee_static_storage: function.callee_static_storage.clone(),
        natural_loop_source: function.natural_loop_source,
    }
}

fn walk_program_function_outcome<S: VariableSubstitution + ?Sized>(
    outcome: &FunctionOutcome,
    s: &S,
) -> FunctionOutcome {
    match outcome {
        FunctionOutcome::Return { value, state } => FunctionOutcome::Return {
            value: s.expression_value(value).into(),
            state: Box::new(walk_execution_state(state, s)),
        },
        FunctionOutcome::Throw { value, state } => FunctionOutcome::Throw {
            value: s.expression_value(value).into(),
            state: Box::new(walk_execution_state(state, s)),
        },
        FunctionOutcome::VerificationDiverges => FunctionOutcome::VerificationDiverges,
        FunctionOutcome::UndefinedBehavior(kind) => {
            FunctionOutcome::UndefinedBehavior(kind.clone())
        }
        FunctionOutcome::RuntimeError(kind) => FunctionOutcome::RuntimeError(kind.clone()),
    }
}

fn walk_program_function_specification<S: VariableSubstitution + ?Sized>(
    specification: &FunctionSpecification,
    s: &S,
) -> FunctionSpecification {
    FunctionSpecification {
        state: walk_execution_state(specification.state(), s),
        arguments: specification
            .arguments()
            .iter()
            .map(|argument| s.program_expression(argument))
            .collect(),
        requires: specification
            .requires()
            .iter()
            .map(|requirement| walk_proposition(requirement, s))
            .collect(),
        outcome: walk_program_function_outcome(specification.outcome(), s),
    }
}

fn walk_memory_segment<S: VariableSubstitution + ?Sized>(
    segment: &MemorySegment,
    s: &S,
) -> MemorySegment {
    MemorySegment {
        base: s.program_expression(&segment.base),
        start: s.program_expression(&segment.start),
        end: s.program_expression(&segment.end),
        element_width: segment.element_width,
        uninitialized: segment.uninitialized,
        value_runs: segment.value_runs.clone(),
        guard: segment
            .guard
            .as_ref()
            .map(|guard| s.spec_proposition(guard)),
    }
}

fn walk_ranking_component<S: VariableSubstitution + ?Sized>(
    measure: &RankingComponent,
    s: &S,
) -> RankingComponent {
    match measure {
        RankingComponent::ProgramExpression(expression) => {
            RankingComponent::ProgramExpression(s.program_expression(expression))
        }
        RankingComponent::Pure { source, expression } => RankingComponent::Pure {
            source: source.clone(),
            expression: s.spec_expression(expression),
        },
        RankingComponent::PureInteger { source, expression } => RankingComponent::PureInteger {
            source: source.clone(),
            expression: s.spec_integer(expression),
        },
    }
}

fn walk_resource<S: VariableSubstitution + ?Sized>(resource: &Resource, s: &S) -> Resource {
    match resource {
        Resource::Star(pair) => {
            Resource::star(walk_resource(&pair.0, s), walk_resource(&pair.1, s))
        }
        Resource::Footprint(_) | Resource::Parameter(_) | Resource::Emp => resource.clone(),
        Resource::PopulationAuthority(description) => Resource::PopulationAuthority(
            description.map_values(|value| walk_algebraic_value(value, s)),
        ),
        Resource::Publication(right) => Resource::Publication(PublicationRight {
            side: right.side,
            payload: right.payload.map_values(|v| walk_algebraic_value(v, s)),
            flag: s.pointer(&right.flag),
            observed: right
                .observed
                .as_ref()
                .map(|value| StoredProgramValue::from(s.stored_program_value(value.value()))),
        }),
        Resource::MutexUse(identity) => Resource::MutexUse(MutexUseIdentity {
            protected: identity.protected.as_ref().map(|p| {
                if identity.binding.is_none() {
                    p.map_values(|v| walk_algebraic_value(v, s))
                } else {
                    p.clone()
                }
            }),
            binding: identity.binding,
            initialization: identity.initialization,
            mutex: if identity.binding.is_none() {
                s.pointer(&identity.mutex)
            } else {
                identity.mutex.clone()
            },
        }),
        Resource::ConditionalMutexGuard(carrier) => {
            let mut mapped = (**carrier).clone();
            mapped.held = s.stored_condition(&carrier.held);
            Resource::ConditionalMutexGuard(std::sync::Arc::new(mapped))
        }
        Resource::MutexGuard(identity) => Resource::MutexGuard(MutexIdentity {
            epoch: identity.epoch,
            mutex: if identity.epoch.is_none() {
                s.pointer(&identity.mutex)
            } else {
                identity.mutex.clone()
            },
        }),
        Resource::MutexLive(identity) => Resource::MutexLive(MutexIdentity {
            epoch: identity.epoch,
            mutex: if identity.epoch.is_none() {
                s.pointer(&identity.mutex)
            } else {
                identity.mutex.clone()
            },
        }),
        Resource::Instance(instance) => {
            let mut result = instance.clone();
            result.arguments = instance
                .arguments
                .iter()
                .map(|value| walk_algebraic_value(value, s))
                .collect();
            result.fields =
                ResourceFieldValues::from_stored((0..instance.fields.len()).map(|index| {
                    match instance.fields.stored_field(index).expect("field index") {
                        StoredResourceField::Input(value) => {
                            StoredResourceField::Input(walk_algebraic_value(&value, s))
                        }
                        StoredResourceField::Program(value) => {
                            StoredResourceField::from_program(s.stored_program_value(value.value()))
                        }
                        StoredResourceField::Integer(root) => {
                            StoredResourceField::Integer(s.stored_integer_root(root))
                        }
                        StoredResourceField::Algebraic(root) => {
                            let value = root.algebraic_native_term().expect("algebraic field");
                            StoredResourceField::from_minted(AlgebraicValue::Algebraic(
                                s.algebraic_term(value),
                            ))
                        }
                    }
                }));
            result.resource_arguments = crate::kernel::ResourceReference::map_captured_values(
                instance.resource_arguments(),
                |value| walk_algebraic_value(value, s),
            );
            Resource::Instance(result)
        }
        Resource::Memory(range) => Resource::Memory(walk_memory_range(range, s)),
        Resource::Iterated(iterated) => Resource::iterated(
            iterated.map_terms(|term| s.stored_word(term), |pointer| s.pointer(pointer)),
        ),
        Resource::Composite { name, arguments } => Resource::Composite {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| walk_algebraic_value(argument, s))
                .collect(),
        },
        Resource::Token { name, arguments } => Resource::Token {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| walk_algebraic_value(argument, s))
                .collect(),
        },
    }
}

fn walk_execution_state<S: VariableSubstitution + ?Sized>(
    state: &ExecutionState,
    s: &S,
) -> ExecutionState {
    let bindings = state
        .locals
        .bindings
        .iter()
        .map(|(name, binding)| {
            let binding = match binding {
                LocalBinding::Object {
                    storage_declared,
                    value,
                    program_type,
                    slot,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                } => LocalBinding::Object {
                    storage_declared: *storage_declared,
                    value: s.expression_value(value).into(),
                    program_type: *program_type,
                    slot: s.local_slot(slot),
                    volatile: *volatile,
                    pointee_volatile: *pointee_volatile,
                    constant: *constant,
                    pointee_constant: *pointee_constant,
                },
                LocalBinding::UninitializedObject {
                    program_type,
                    slot,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                } => LocalBinding::UninitializedObject {
                    program_type: *program_type,
                    slot: s.local_slot(slot),
                    volatile: *volatile,
                    pointee_volatile: *pointee_volatile,
                    constant: *constant,
                    pointee_constant: *pointee_constant,
                },
                LocalBinding::GlobalObject {
                    program_type,
                    slot,
                    library_value,
                    volatile,
                    pointee_volatile,
                    constant,
                    pointee_constant,
                } => LocalBinding::GlobalObject {
                    program_type: *program_type,
                    slot: s.local_slot(slot),
                    library_value: library_value.clone(),
                    volatile: *volatile,
                    pointee_volatile: *pointee_volatile,
                    constant: *constant,
                    pointee_constant: *pointee_constant,
                },
                LocalBinding::ArrayObject {
                    element_type,
                    length,
                    slot,
                    constant,
                } => LocalBinding::ArrayObject {
                    element_type: *element_type,
                    length: *length,
                    slot: s.local_slot(slot),
                    constant: *constant,
                },
                LocalBinding::AggregateObject {
                    layout,
                    slot,
                    constant,
                    proof_input_for,
                } => LocalBinding::AggregateObject {
                    layout: layout.clone(),
                    slot: s.local_slot(slot),
                    constant: *constant,
                    proof_input_for: proof_input_for.clone(),
                },
            };
            (name.clone(), binding)
        })
        .collect::<crate::persistent::PersistentMap<_, _>>();
    let slots = state
        .locals
        .slots
        .iter()
        .map(|(pointer, name)| (s.local_slot(pointer), name.clone()))
        .collect();
    ExecutionState {
        literal_values: state.literal_values.clone(),
        mint_log: state.mint_log.clone(),
        aggregate_step_objects: state
            .aggregate_step_objects
            .iter()
            .map(|(step, pointer)| (*step, s.pointer(pointer)))
            .collect(),
        step_results: state.step_results.as_ref().map(|results| {
            std::sync::Arc::new(
                results
                    .iter()
                    .map(|(call, value)| (*call, s.expression_value(value).into()))
                    .collect(),
            )
        }),
        locals: LocalEnvironment::from_parts(bindings, slots),
        aggregate_destination: state.aggregate_destination.as_ref().map(|destination| {
            std::sync::Arc::new(AggregateDestination {
                pointer: s.pointer(&destination.pointer),
                layout: destination.layout.clone(),
            })
        }),
        at: state
            .at
            .as_ref()
            .map(|at| crate::kernel::primitives::StateAt {
                memory: s.memory(&at.memory),
                // Renaming values leaves the state where its path put it.
                point: at.point.clone(),
            }),
        resource_bindings: state.resource_bindings.clone(),
        instance_field_scope: walk_resource_context(&state.instance_field_scope, s),
        body_field_view: state.body_field_view.clone(),
        resources: walk_resource_context(&state.resources, s)
            .with_borrow_dependency_state(state.resources.borrow_dependency_state()),
        borrow_ledger: state.borrow_ledger.clone(),
        borrow_participant: state.borrow_participant,
        thread_ledger: state.thread_ledger.clone(),
        mutex_ledger: state.mutex_ledger.clone(),
        mutex_input_reservations: state.mutex_input_reservations.clone(),
        opaque_mutex_acquisitions: state.opaque_mutex_acquisitions.clone(),
        named_mutex_authorities: state.named_mutex_authorities.clone(),
        preserves_mutex_protocols: state.preserves_mutex_protocols,
        population_access: state.population_access.clone(),
        pending_thread_create: state.pending_thread_create.as_ref().map(|pending| {
            pending.map_terms(
                |status| s.stored_word(status),
                |resources| walk_resource_context(resources, s),
                |pointer| s.pointer(pointer),
                |value| s.program_value(value),
                |memory| s.memory(memory),
            )
        }),
        next_local_frame: state.next_local_frame,
        next_local_lifetime: state.next_local_lifetime,
        enclosing_frame_holds_locals: state.enclosing_frame_holds_locals,
        observed_population_families: state.observed_population_families.clone(),
        population_effects: std::sync::Arc::new(crate::kernel::primitives::PopulationEffects {
            creation: state.population_effects.creation.clone(),
            predicate_count_permissions: state
                .population_effects
                .predicate_count_permissions
                .clone(),
        }),
    }
}

fn walk_execution_statement<S: VariableSubstitution + ?Sized>(
    statement: &ProgramStatement,
    s: &S,
) -> ProgramStatement {
    match statement {
        ProgramStatement::ThrowOpaque(_)
        | ProgramStatement::BuiltinConstantP { .. }
        | ProgramStatement::Skip
        | ProgramStatement::EndAutomaticLifetimes { .. }
        | ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::DeclareAggregate { .. } => statement.clone(),

        ProgramStatement::Declare { .. } => {
            let mut statement = statement.clone();
            if let ProgramStatement::Declare {
                initializer,
                zero_fill,
                ..
            } = &mut statement
            {
                *initializer = initializer
                    .as_ref()
                    .map(|value| s.program_expression(value));
                if let Some(fill) = zero_fill
                    && !fill.written_elements.is_empty()
                {
                    fill.written_elements = fill
                        .written_elements
                        .iter()
                        .map(|(index, value)| (*index, s.program_expression(value)))
                        .collect();
                }
            }
            statement
        }
        ProgramStatement::Assign {
            name,
            expression,
            source,
            prior_result,
        } => ProgramStatement::Assign {
            source: source.clone(),
            name: name.clone(),
            expression: s.program_expression(expression),
            prior_result: *prior_result,
        },
        ProgramStatement::CallConstruct {
            target,
            function_name,
            arguments,
        } => ProgramStatement::CallConstruct {
            target: target.clone(),
            function_name: function_name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| s.program_expression(argument))
                .collect(),
        },
        ProgramStatement::Call {
            function_name,
            arguments,
            callee,
            dispatch,
            reference_binding,
        } => ProgramStatement::Call {
            function_name: function_name.clone(),
            dispatch: *dispatch,
            reference_binding: reference_binding.clone(),
            arguments: arguments
                .iter()
                .map(|argument| s.program_expression(argument))
                .collect(),
            callee: callee.as_ref().map(|callee| Callee {
                pointer: s.program_expression(&callee.pointer),
                pointer_type: callee.pointer_type,
            }),
        },
        ProgramStatement::CreateClosure {
            step,
            closure,
            captures,
            source,
        } => ProgramStatement::CreateClosure {
            step: *step,
            closure: closure.clone(),
            source: source.clone(),
            captures: captures
                .iter()
                .map(|value| s.program_expression(value))
                .collect(),
        },
        ProgramStatement::CallResult {
            aggregate_layout,
            call,
            function_name,
            arguments,
            result_type,
            result_aggregate_layout,
            result_pointee_constant,
            dispatch,
            callee,
            ..
        } => ProgramStatement::CallResult {
            aggregate_layout: aggregate_layout.clone(),
            call: *call,
            function_name: function_name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| s.program_expression(argument))
                .collect(),
            result_type: *result_type,
            result_aggregate_layout: result_aggregate_layout.clone(),
            result_pointee_constant: *result_pointee_constant,
            dispatch: *dispatch,
            callee: callee.as_ref().map(|callee| Callee {
                pointer: s.program_expression(&callee.pointer),
                pointer_type: callee.pointer_type,
            }),
        },
        ProgramStatement::HeapAllocate {
            target,
            bytes,
            zeroed,
            object_type,
            ends_program_on_failure,
        } => ProgramStatement::HeapAllocate {
            target: target.clone(),
            bytes: s.program_expression(bytes),
            zeroed: *zeroed,
            object_type: object_type.clone(),
            ends_program_on_failure: *ends_program_on_failure,
        },
        ProgramStatement::HeapFree { pointer } => ProgramStatement::HeapFree {
            pointer: s.program_expression(pointer),
        },
        ProgramStatement::Assert { condition, label } => ProgramStatement::Assert {
            condition: s.program_expression(condition),
            label: label.clone(),
        },
        ProgramStatement::StepValue {
            aggregate_layout,
            steps,
            expression,
            value_type,
            pointee_constant,
            ..
        } => ProgramStatement::StepValue {
            aggregate_layout: aggregate_layout.clone(),
            steps: steps.clone(),
            expression: s.program_expression(expression),
            value_type: *value_type,
            pointee_constant: *pointee_constant,
        },
        ProgramStatement::LoopTest {
            aggregate_steps,
            condition,
            ..
        } => ProgramStatement::LoopTest {
            aggregate_steps: aggregate_steps.clone(),
            condition: s.program_expression(condition),
        },
        ProgramStatement::Seq(statements) => ProgramStatement::Seq(
            statements.map(|statement| std::sync::Arc::new(walk_execution_statement(statement, s))),
        ),
        ProgramStatement::Return(expression) => {
            ProgramStatement::Return(s.program_expression(expression))
        }
        ProgramStatement::Throw(expression) => {
            ProgramStatement::Throw(s.program_expression(expression))
        }
        ProgramStatement::TryCatchInt32 {
            try_body,
            binding,
            handler,
        } => ProgramStatement::TryCatchInt32 {
            try_body: Box::new(walk_execution_statement(try_body, s)),
            binding: binding.clone(),
            handler: Box::new(walk_execution_statement(handler, s)),
        },
        ProgramStatement::UnwindCleanup { body, cleanup } => ProgramStatement::UnwindCleanup {
            body: Box::new(walk_execution_statement(body, s)),
            cleanup: Box::new(walk_execution_statement(cleanup, s)),
        },
        ProgramStatement::Store { pointer, value } => ProgramStatement::Store {
            pointer: s.program_expression(pointer),
            value: s.program_expression(value),
        },
        ProgramStatement::TypedStore {
            pointer,
            value,
            value_type,
            access_class,
            volatile,
            pointee_constant,
            source,
        } => ProgramStatement::TypedStore {
            pointer: s.program_expression(pointer),
            value: s.program_expression(value),
            value_type: *value_type,
            access_class: access_class.clone(),
            volatile: *volatile,
            pointee_constant: *pointee_constant,
            source: source.clone(),
        },
        ProgramStatement::CopyAggregate {
            target,
            source,
            layout,
        } => ProgramStatement::CopyAggregate {
            target: s.program_expression(target),
            source: s.program_expression(source),
            layout: layout.clone(),
        },
        ProgramStatement::InitializeScalarArray {
            target,
            source,
            element_type,
            count,
            copy,
            fresh,
        } => ProgramStatement::InitializeScalarArray {
            target: s.program_expression(target),
            source: s.program_expression(source),
            element_type: *element_type,
            count: *count,
            copy: *copy,
            fresh: *fresh,
        },
        ProgramStatement::Update {
            target,
            operator,
            operand,
        } => ProgramStatement::Update {
            target: s.program_expression(target),
            operator: *operator,
            operand: s.program_expression(operand),
        },
        ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } => ProgramStatement::If {
            condition: s.program_expression(condition),
            then_branch: Box::new(walk_execution_statement(then_branch, s)),
            else_branch: Box::new(walk_execution_statement(else_branch, s)),
        },
        ProgramStatement::Loop {
            test,
            update,
            invariant,
            invariant_checks,
            effect_checks,
            resource_specs,
            ranking_measures,
            structural_measure,
            body,
            backedge_target,
            natural_exit_target,
        } => ProgramStatement::Loop {
            test: LoopTestRegion {
                statement: std::sync::Arc::new(walk_execution_statement(&test.statement, s)),
                position: test.position,
            },
            update: update
                .as_ref()
                .map(|step| std::sync::Arc::new(walk_execution_statement(step, s))),
            structural_measure: structural_measure.clone(),
            ranking_measures: ranking_measures
                .iter()
                .map(|measure| walk_ranking_component(measure, s))
                .collect(),
            resource_specs: resource_specs
                .iter()
                .map(|resource| walk_resource_spec(resource, s))
                .collect(),
            invariant: invariant
                .iter()
                .map(|proposition| walk_proposition(proposition, s))
                .collect(),
            invariant_checks: invariant_checks
                .iter()
                .map(|check| LoopInvariantCheck {
                    proposition: s.spec_proposition(check.proposition()),
                    entry_context: check.entry_context.clone(),
                    preservation_context: check.preservation_context.clone(),
                })
                .collect(),
            effect_checks: effect_checks
                .iter()
                .map(|check| LoopEffectCheck {
                    effect: walk_loop_effect(check.effect(), s),
                    span: check.span,
                    context: check.context.clone(),
                    origin: check.origin,
                    validated_ranges: check.validated_ranges.as_ref().map(|ranges| {
                        ranges
                            .iter()
                            .map(|range| walk_memory_range(range, s))
                            .collect()
                    }),
                })
                .collect(),
            backedge_target: *backedge_target,
            natural_exit_target: *natural_exit_target,
            body: Box::new(walk_execution_statement(body, s)),
        },
        ProgramStatement::Switch { expression, cases } => ProgramStatement::Switch {
            expression: s.program_expression(expression),
            cases: cases
                .iter()
                .map(|case| SwitchCase {
                    value: case.value,
                    body: Box::new(walk_execution_statement(&case.body, s)),
                })
                .collect(),
        },
    }
}

fn walk_execution_statement_outcome<S: VariableSubstitution + ?Sized>(
    outcome: &StatementOutcome,
    s: &S,
) -> StatementOutcome {
    match outcome {
        StatementOutcome::Normal(state) => {
            StatementOutcome::Normal(Box::new(walk_execution_state(state, s)))
        }
        StatementOutcome::LoopTestFalse(state) => {
            StatementOutcome::LoopTestFalse(Box::new(walk_execution_state(state, s)))
        }
        StatementOutcome::Break(state) => {
            StatementOutcome::Break(Box::new(walk_execution_state(state, s)))
        }
        StatementOutcome::Continue(state) => {
            StatementOutcome::Continue(Box::new(walk_execution_state(state, s)))
        }
        StatementOutcome::Jump { target, state } => StatementOutcome::Jump {
            target: *target,
            state: Box::new(walk_execution_state(state, s)),
        },
        StatementOutcome::Return { value, state } => StatementOutcome::Return {
            value: s.expression_value(value).into(),
            state: Box::new(walk_execution_state(state, s)),
        },
        StatementOutcome::Throw { value, state } => StatementOutcome::Throw {
            value: s.expression_value(value).into(),
            state: Box::new(walk_execution_state(state, s)),
        },
        StatementOutcome::VerificationDiverges => StatementOutcome::VerificationDiverges,
        StatementOutcome::UndefinedBehavior(kind) => {
            StatementOutcome::UndefinedBehavior(kind.clone())
        }
        StatementOutcome::RuntimeError(kind) => StatementOutcome::RuntimeError(kind.clone()),
    }
}

fn walk_loop_effect<S: VariableSubstitution + ?Sized>(effect: &LoopEffect, s: &S) -> LoopEffect {
    match effect {
        LoopEffect::Mutable(segments) => LoopEffect::Mutable(
            segments
                .iter()
                .map(|segment| MemorySegment {
                    base: s.program_expression(&segment.base),
                    start: s.program_expression(&segment.start),
                    end: s.program_expression(&segment.end),
                    element_width: segment.element_width,
                    uninitialized: segment.uninitialized,
                    value_runs: segment.value_runs.clone(),
                    guard: segment
                        .guard
                        .as_ref()
                        .map(|guard| s.spec_proposition(guard)),
                })
                .collect(),
        ),
    }
}

fn walk_proposition<S: VariableSubstitution + ?Sized>(
    proposition: &Proposition,
    s: &S,
) -> Proposition {
    match proposition {
        Proposition::VolatileAccess(event) => {
            Proposition::VolatileAccess(std::sync::Arc::new(VolatileAccess {
                pointer: s.pointer(&event.pointer),
                value: StoredProgramValue::from(s.stored_program_value(event.value.value())),
                id: event.id,
                kind: event.kind,
                value_type: event.value_type,
            }))
        }
        Proposition::Equal(left, right) => Proposition::Equal(s.term(left), s.term(right)),
        Proposition::SequenceMembership { element, sequence } => Proposition::SequenceMembership {
            element: s.stored_program_value(element.value()).into(),
            sequence: walk_sequence(sequence, s),
        },
        Proposition::ConditionIs(condition, value) => {
            Proposition::condition_is(s.stored_condition(condition), *value)
        }
        Proposition::Predicate { name, arguments } => Proposition::Predicate {
            name: name.clone(),
            arguments: arguments.iter().map(|argument| s.term(argument)).collect(),
        },
        Proposition::ProgramExpressionEvaluates {
            state,
            expression,
            outcome,
        } => Proposition::ProgramExpressionEvaluates {
            state: Box::new(walk_execution_state(state, s)),
            expression: s.program_expression(expression),
            outcome: walk_program_expression_outcome(outcome, s),
        },
        Proposition::ProgramConditionEvaluates {
            state,
            condition,
            outcome,
        } if S::SUBSTITUTES_CONDITION_EVIDENCE => Proposition::ProgramConditionEvaluates {
            state: Box::new(walk_execution_state(state, s)),
            condition: s.program_expression(condition),
            outcome: outcome.clone(),
        },
        Proposition::ProgramStatementVerifies {
            state,
            statement,
            outcome,
        } => Proposition::ProgramStatementVerifies {
            state: Box::new(walk_execution_state(state, s)),
            statement: Box::new(walk_execution_statement(statement, s)),
            outcome: walk_execution_statement_outcome(outcome, s),
        },
        Proposition::ProgramFunctionVerifies {
            state,
            function,
            arguments,
            outcome,
        } => {
            let state = walk_execution_state(state, s);
            let function = walk_program_function(function, s);
            let arguments = arguments
                .iter()
                .map(|argument| s.program_expression(argument))
                .collect();
            Proposition::ProgramFunctionVerifies {
                state: Box::new(state),
                function: Box::new(function),
                arguments,
                outcome: walk_program_function_outcome(outcome, s),
            }
        }
        Proposition::ProgramFunctionPartiallySatisfiesSpecification {
            function,
            specification,
        } => Proposition::ProgramFunctionPartiallySatisfiesSpecification {
            function: Box::new(walk_program_function(function, s)),
            specification: Box::new(walk_program_function_specification(specification, s)),
        },
        Proposition::MemoryLoads {
            memory,
            pointer,
            outcome,
            point,
        } => Proposition::MemoryLoads {
            point: point.clone(),
            memory: s.memory(memory),
            pointer: s.pointer(pointer),
            outcome: walk_program_expression_outcome(outcome, s),
        },
        Proposition::MemoryReadDefined {
            at,
            memory,
            pointer,
            value_type,
            point,
        } => Proposition::MemoryReadDefined {
            point: point.clone(),
            at: *at,
            memory: s.memory(memory),
            pointer: s.pointer(pointer),
            value_type: *value_type,
        },
        Proposition::MemoryCanStore {
            memory,
            pointer,
            byte_width,
            point,
        } => Proposition::MemoryCanStore {
            point: point.clone(),
            memory: s.memory(memory),
            pointer: s.pointer(pointer),
            byte_width: *byte_width,
        },
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide,
            point,
        } => Proposition::MemoryLoadable {
            point: point.clone(),
            memory: s.memory(memory),
            base: s.pointer(base),
            bytes: crate::kernel::StoredMachineTerm::from_value(s.expression_value(bytes.value()))
                .expect("substitution preserves count type"),
            wide: *wide,
        },
        Proposition::ResourceSeparate { left, right } => Proposition::ResourceSeparate {
            left: Box::new(walk_resource(left, s)),
            right: Box::new(walk_resource(right, s)),
        },
        Proposition::ResourceViewable {
            memory,
            point,
            resource,
        } => crate::kernel::resource_viewable(
            &s.memory(memory),
            point.clone(),
            walk_resource(resource, s),
        ),
        Proposition::ResourceContains { parent, child } => Proposition::ResourceContains {
            parent: Box::new(walk_resource(parent, s)),
            child: Box::new(walk_resource(child, s)),
        },
        Proposition::ResourceComposition(resources) if S::SUBSTITUTES_CONDITION_EVIDENCE => {
            Proposition::ResourceComposition(walk_resource_context(resources, s))
        }
        Proposition::And(left, right) => Proposition::And(
            Box::new(walk_proposition(left, s)),
            Box::new(walk_proposition(right, s)),
        ),
        Proposition::Or(left, right) => Proposition::Or(
            Box::new(walk_proposition(left, s)),
            Box::new(walk_proposition(right, s)),
        ),
        Proposition::Not(body) => Proposition::Not(Box::new(walk_proposition(body, s))),
        Proposition::Implies(left, right) => Proposition::Implies(
            Box::new(walk_proposition(left, s)),
            Box::new(walk_proposition(right, s)),
        ),
        // A substituted term mentions only the variables of quantifiers
        // that enclose this one, which are all taller than it, so a binder
        // is never captured and is kept.
        Proposition::ForAll {
            var,
            sort,
            body,
            name,
        } if **var != s.from() => {
            let body = walk_proposition(body, s);
            debug_assert!(crate::kernel::quantifiers::binder_covers_body(*var, &body));
            Proposition::ForAll {
                var: *var,
                sort: sort.clone(),
                name: name.clone(),
                body: Box::new(body),
            }
        }
        Proposition::Exists {
            name,
            var,
            sort,
            body,
        } if **var != s.from() => {
            let body = walk_proposition(body, s);
            debug_assert!(crate::kernel::quantifiers::binder_covers_body(*var, &body));
            Proposition::Exists {
                name: name.clone(),
                var: *var,
                sort: sort.clone(),
                body: Box::new(body),
            }
        }
        proposition => proposition.clone(),
    }
}

fn walk_pure_function_argument<S: VariableSubstitution + ?Sized>(
    argument: &PureFunctionArgument,
    s: &S,
) -> PureFunctionArgument {
    match argument {
        PureFunctionArgument::Integer(value) => {
            PureFunctionArgument::Integer(s.integer(value.as_ref()).into())
        }
        PureFunctionArgument::SharedMachine(value) => PureFunctionArgument::SharedMachine(
            crate::kernel::memory_history::map_shared_pointer_index_with_selected_roots(
                value,
                |leaf| Some(s.bitvector(leaf)),
                crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
                |_| true,
                |root| {
                    if matches!(root.node(), KernelTermNode::Variable(_)) {
                        return Ok(None);
                    }
                    if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) {
                        let word = StoredMachineTerm::from_root(root.clone()).ok_or(())?;
                        return Ok(s.stored_word(&word).root().cloned());
                    }
                    let result = s.expression_value(&ExecutionValue::Shared(root.clone()));
                    let (format, view) = result.machine().ok_or(())?;
                    Ok(Some(KernelTerm::retained_machine_operand(format, view)))
                },
            )
            .unwrap_or_else(|| value.clone()),
        ),
        PureFunctionArgument::Value(value) => PureFunctionArgument::Value(s.program_value(value)),
        PureFunctionArgument::Algebraic(value) => {
            PureFunctionArgument::algebraic(s.algebraic_term(value))
        }
        PureFunctionArgument::ArrayRef {
            point,
            pointer,
            element_type,
        } => PureFunctionArgument::ArrayRef {
            // The array's point names where it is read; substitution keeps it.
            point: point.clone(),
            pointer: s.program_value(pointer),
            element_type: *element_type,
        },
    }
}

fn walk_resource_fact<S: VariableSubstitution + ?Sized>(
    resource: &ResourceFact,
    s: &S,
) -> ResourceFact {
    match resource {
        ResourceFact::Own(resource, quantity) => ResourceFact::own_quantity_stored(
            walk_resource(resource, s),
            crate::kernel::StoredMachineTerm::from_value(s.expression_value(quantity.value()))
                .expect("substitution preserves quantity type"),
        ),
        ResourceFact::View(resource) => ResourceFact::View(walk_resource(resource, s)),
    }
}

fn walk_resource_context<S: VariableSubstitution + ?Sized>(
    resources: &ResourceContext,
    s: &S,
) -> ResourceContext {
    // Structural theorem/state substitution has no current proof assumptions.
    // Do not inherit the old graph: its equalities name the pre-substitution
    // variables. A resulting live proof input is published at its admission
    // boundary before execution; this helper performs no resource lookup.
    ResourceContext::new().unchecked_with_facts(
        resources
            .facts()
            .iter()
            .map(|resource| walk_resource_fact(resource, s)),
    )
}

fn walk_resource_spec<S: VariableSubstitution + ?Sized>(
    resource: &ResourceSpec,
    s: &S,
) -> ResourceSpec {
    let mut substituted = ResourceSpec::new(
        walk_resource_term(resource.term(), s),
        resource.access(),
        match resource.quantity() {
            ResourceQuantity::One => ResourceQuantity::One,
            ResourceQuantity::Count(quantity) => {
                ResourceQuantity::Count(s.program_expression(quantity))
            }
        },
        resource.role(),
        resource.state_source(),
    )
    .expect("pointer substitution preserves resource validity")
    .with_resource_arguments(resource.resource_arguments().to_vec());
    substituted.view_iteration = resource.view_iteration.as_deref().map(|(index, lo, hi)| {
        Box::new((
            index.clone(),
            s.program_expression(lo),
            s.program_expression(hi),
        ))
    });
    substituted.cell_layout = resource.cell_layout.clone();
    match resource.mutex_authority_binding() {
        Some((identity, binder)) => substituted
            .with_mutex_authority_binding(identity, binder.to_string())
            .expect("pointer substitution preserves mutex authority binding"),
        None => substituted,
    }
}

fn walk_resource_term<S: VariableSubstitution + ?Sized>(
    resource: &ResourceTerm,
    s: &S,
) -> ResourceTerm {
    match resource {
        ResourceTerm::Instance {
            identity,
            binder,
            schema,
            resource,
        } => ResourceTerm::Instance {
            identity: *identity,
            binder: binder.clone(),
            schema: schema.clone(),
            resource: Box::new(walk_resource_term(resource, s)),
        },
        ResourceTerm::PopulationAuthority {
            protected,
            population_arity,
            state_source: retained_state,
        } => ResourceTerm::PopulationAuthority {
            population_arity: *population_arity,
            protected: Box::new(ResourceTypeSpec {
                resource: Box::new(walk_resource_spec(&protected.resource, s)),
                schema: protected.schema.clone(),
            }),
            state_source: *retained_state,
        },
        ResourceTerm::MutexGuard {
            mutex,
            state_source: retained_state,
        } => ResourceTerm::MutexGuard {
            mutex: Box::new(s.program_expression(mutex)),
            state_source: *retained_state,
        },
        ResourceTerm::MutexLive {
            mutex,
            state_source: retained_state,
        } => ResourceTerm::MutexLive {
            mutex: Box::new(s.program_expression(mutex)),
            state_source: *retained_state,
        },
        ResourceTerm::Publication {
            side,
            payload,
            flag,
            state_source: retained_state,
        } => ResourceTerm::Publication {
            side: *side,
            payload: Box::new(ResourceTypeSpec {
                resource: Box::new(walk_resource_spec(&payload.resource, s)),
                schema: payload.schema.clone(),
            }),
            flag: Box::new(s.program_expression(flag)),
            state_source: *retained_state,
        },
        ResourceTerm::MutexUse {
            mutex,
            state_source: retained_state,
            protected,
        } => ResourceTerm::MutexUse {
            protected: protected.as_ref().map(|p| {
                Box::new(ResourceTypeSpec {
                    resource: Box::new(walk_resource_spec(&p.resource, s)),
                    schema: p.schema.clone(),
                })
            }),
            mutex: Box::new(s.program_expression(mutex)),
            state_source: *retained_state,
        },
        ResourceTerm::Iterated(spec) => ResourceTerm::Iterated(Box::new(
            spec.map_expressions(|expression| s.program_expression(expression)),
        )),
        ResourceTerm::Memory(segment) => ResourceTerm::Memory(MemorySegment {
            base: s.program_expression(&segment.base),
            start: s.program_expression(&segment.start),
            end: s.program_expression(&segment.end),
            element_width: segment.element_width,
            uninitialized: segment.uninitialized,
            value_runs: segment.value_runs.clone(),
            guard: segment
                .guard
                .as_ref()
                .map(|guard| s.spec_proposition(guard)),
        }),
        ResourceTerm::Composite {
            name,
            arguments,
            argument_state_sources,
            parameter_types,
        } => ResourceTerm::Composite {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| s.spec_expression(argument))
                .collect(),
            argument_state_sources: argument_state_sources.clone(),
            parameter_types: parameter_types.clone(),
        },
        ResourceTerm::Token {
            name,
            arguments,
            argument_state_sources,
            parameter_types,
        } => ResourceTerm::Token {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| s.spec_expression(argument))
                .collect(),
            argument_state_sources: argument_state_sources.clone(),
            parameter_types: parameter_types.clone(),
        },
    }
}

fn walk_sequence<S: VariableSubstitution + ?Sized>(sequence: &SequenceTerm, s: &S) -> SequenceTerm {
    let node = match sequence.node.as_ref() {
        SequenceTermNode::Literal(values) => SequenceTermNode::Literal(values.map_values(
            |value| s.program_value(value),
            |value| s.stored_program_value(value),
        )),
        SequenceTermNode::Concat(left, right) => {
            SequenceTermNode::Concat(walk_sequence(left, s), walk_sequence(right, s))
        }
    };
    SequenceTerm {
        element_type: sequence.element_type,
        node: std::sync::Arc::new(node),
    }
}

fn walk_memory_range<S: VariableSubstitution + ?Sized>(range: &MemoryRange, s: &S) -> MemoryRange {
    let mut result = range
        .with_base(s.pointer(&range.base))
        .map_stored_bounds(|bound| s.stored_word(bound))
        .with_provenance(s.pointer(&range.provenance))
        .with_bounds_owner(
            range.carrier_owner().map(|origin| s.pointer(origin)),
            range.carrier_known(),
        );
    if !range.formation_coverage.is_empty() {
        result.formation_coverage = range
            .formation_coverage
            .iter()
            .map(|fact| walk_proposition(fact, s))
            .collect();
    }
    result
}

#[cfg(test)]
mod resource_frame_substitution_tests {
    use super::*;

    #[test]
    fn thin_pointer_domain_binder_rename_keeps_written_pair() {
        let declarations = [("a", ProgramType::Int32), ("b", ProgramType::Int64)];
        for order in [declarations, [declarations[1], declarations[0]]] {
            for written_input in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let offset = AddressOffset::raw_add(
                    AddressOffset::constant(0),
                    AddressOffset::scaled_int32_node(OldMachineTerm::constant(0), 4),
                );
                let from = Variable(991116);
                let local = |name: &str, ty| {
                    let id = LocalBindingId::new(
                        LocalFunctionId::new(None, "thin_domain_binder".into()),
                        false,
                        0,
                        Some(name.into()),
                    );
                    id.initialize_program_type(ty);
                    Pointer::new(
                        Address::new(
                            AddressBase::AutomaticLocal {
                                binding: id,
                                instance: LocalStorageInstance::Implicit,
                            },
                            offset.clone(),
                        ),
                        ProgramType::Int32Pointer,
                    )
                    .with_provenance(Address::symbolic(from))
                };
                let [left, right] = order.map(|(name, ty)| local(name, ty));
                assert_eq!(left.address(), right.address());
                let condition = StoredConditionTerm::written_pointer_equal(&left, &right);
                if written_input {
                    condition
                        .producer_view()
                        .written_pointer_values()
                        .expect("written pointer equality");
                }

                let body = Proposition::condition_is(condition, true);

                let target = Address::symbolic(Variable(991117));
                let mut rewrite =
                    crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(
                        from, &target,
                    );
                let ordinary = rewrite.substitute_proposition(&body);
                assert!(rewrite.refusal().is_none());
                assert_eq!(ordinary.literal_condition(), Some((true, true)));
                let renamed = crate::kernel::quantifiers::close_forall(
                    BinderName::written("p"),
                    from,
                    Sort::ProgramPointer(ProgramType::Int32Pointer),
                    &body,
                )
                .unwrap();
                let Proposition::ForAll { var, body, .. } = renamed else {
                    panic!("expected binder")
                };
                let Proposition::ConditionIs(condition, true) = body.as_ref() else {
                    panic!("expected condition")
                };
                let Some(crate::kernel::PointerEquality::Pointer(pair)) =
                    condition.pointer_equality()
                else {
                    panic!("pointer-base pass reduced the written pair: {condition:?}");
                };
                for (value, (name, ty)) in pair.iter().zip(order) {
                    let pointer = value.export().unwrap();
                    assert_eq!(&pointer.address().offset, &offset);
                    assert_eq!(pointer.provenance(), &Address::symbolic(*var));
                    let AddressBase::AutomaticLocal { binding, .. } = &pointer.address().base
                    else {
                        panic!("expected local")
                    };
                    assert_eq!(
                        (binding.spelling(), binding.program_type()),
                        (Some(name), Some(ty))
                    );
                }
            }
        }
    }

    #[test]
    fn pointer_and_offset_substitution_keep_the_written_producer_under_a_binder() {
        let declarations = [
            ("first", ProgramType::Int32),
            ("second", ProgramType::Int64),
        ];
        let index = Variable(991101);
        let end = Variable(991102);
        let provenance = Variable(991103);
        let item = Variable(991104);
        let count = Variable(991106);
        let scaled = |start, end| {
            // Closing the quantifier preserves even the written zero addend.
            AddressOffset::raw_add(
                AddressOffset::constant(0),
                AddressOffset::scaled_int32_node(
                    OldMachineTerm::RangeFold {
                        start: Box::new(OldMachineTerm::var(start)),
                        end: Box::new(end),
                        initial: Box::new(OldMachineTerm::constant(0)),
                        accumulator: Variable(991105),
                        item,
                        body: Box::new(OldMachineTerm::var(item)),
                    },
                    4,
                ),
            )
        };
        for order in [declarations, [declarations[1], declarations[0]]] {
            for cached in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let offset = scaled(index, OldMachineTerm::var(end));
                let pointers = order.map(|(name, ty)| {
                    let owner = LocalFunctionId::new(None, "pointer_equality_binder".into());
                    let binding = LocalBindingId::new(owner, false, 0, Some(name.into()));
                    binding.initialize_program_type(ty);
                    let address = Address::new(
                        AddressBase::AutomaticLocal {
                            binding,
                            instance: LocalStorageInstance::Implicit,
                        },
                        offset.clone(),
                    );
                    Pointer::new(address, ProgramType::Int32Pointer)
                        .with_provenance(Address::symbolic(provenance))
                        .with_bounds(Some(SubobjectBounds::new(
                            Address::symbolic(provenance),
                            OldMachineTerm::var(end),
                        )))
                        .with_element_count(OldMachineTerm::var(count))
                });
                assert_eq!(pointers[0].address(), pointers[1].address());
                let [a, b] = &pointers;
                let pointer_test = WrittenPointerEquality::Pointer([a, b]).stored();
                let three = AddressOffset::constant(3);
                let offset_test = WrittenPointerEquality::Offset([&offset, &three]).stored();
                for predicate in [&pointer_test, &offset_test] {
                    if cached {
                        let _ = format!("{:?}", predicate.producer_view());
                    }
                }
                let body = Proposition::And(
                    Proposition::condition_is(pointer_test.clone(), true).into(),
                    Proposition::condition_is(offset_test.clone(), true).into(),
                );
                let quantified = crate::kernel::quantifiers::close_forall(
                    BinderName::written("i"),
                    index,
                    Sort::ProgramInt32,
                    &body,
                )
                .unwrap();
                let Proposition::ForAll { var, body, .. } = &quantified else {
                    panic!("expected binder")
                };
                let Proposition::And(p, o) = body.as_ref() else {
                    panic!("expected both predicates")
                };
                let check_pointers = |proposition: &Proposition,
                                      expected: &AddressOffset,
                                      count: &OldMachineTerm| {
                    let Proposition::ConditionIs(field, true) = proposition else {
                        panic!("expected pointer predicate")
                    };
                    let Some(crate::kernel::PointerEquality::Pointer(pair)) =
                        field.pointer_equality()
                    else {
                        panic!("lost written pointer pair")
                    };
                    for (value, (name, ty)) in pair.iter().zip(order) {
                        let pointer = value.export().unwrap();
                        let AddressBase::AutomaticLocal { binding, .. } = &pointer.address().base
                        else {
                            panic!("expected local")
                        };
                        assert_eq!(
                            (binding.spelling(), binding.program_type()),
                            (Some(name), Some(ty))
                        );
                        assert_eq!(&pointer.address().offset, expected);
                        assert_eq!(pointer.written_element_count(), Some(count));
                        assert_eq!(pointer.provenance(), &Address::symbolic(provenance));
                        let bounds = pointer.array_object().bounds().unwrap();
                        assert_eq!(bounds.start(), &Address::symbolic(provenance));
                        assert_eq!(bounds.width(), &OldMachineTerm::var(end));
                    }
                };
                let expected = scaled(**var, OldMachineTerm::var(end));
                check_pointers(p, &expected, &OldMachineTerm::var(count));
                let Proposition::ConditionIs(field, true) = o.as_ref() else {
                    panic!("expected offset predicate")
                };
                let Some(crate::kernel::PointerEquality::Offset([a, b])) = field.pointer_equality()
                else {
                    panic!("renaming folded the written offset equality")
                };
                assert_eq!([a, b], [expected.shared(), three.shared()]);
                assert_eq!(
                    substitute_bitvector_variable_in_proposition(
                        &quantified,
                        **var,
                        &OldMachineTerm::constant(5)
                    ),
                    quantified
                );

                let replacement = OldMachineTerm::constant(7);
                let instance =
                    substitute_bitvector_variable_in_proposition(&quantified, end, &replacement);
                let length = OldMachineTerm::uint64_constant(11);
                let instance =
                    substitute_bitvector_variable_in_proposition(&instance, count, &length);
                let Proposition::ForAll { body, .. } = &instance else {
                    panic!("expected binder")
                };
                let Proposition::And(p, o) = body.as_ref() else {
                    panic!("expected both predicates")
                };
                let written_offset =
                    substitute_bitvector_variable_in_pointer_offset(&expected, end, &replacement);
                check_pointers(p, &written_offset, &length);
                assert_eq!(o.literal_condition(), Some((false, true)));
            }
        }
    }

    #[test]
    fn address_equality_renaming_under_a_binder_preserves_both_declarations() {
        let declarations = [
            ("first", ProgramType::Int32),
            ("second", ProgramType::Int64),
        ];
        let index = Variable(10998572);
        let free = Variable(10998573);
        let renamed = Variable(10998574);
        let offset = |a, b| {
            AddressOffset::raw_add(
                AddressOffset::scaled_int32_node(OldMachineTerm::var(a), 4),
                AddressOffset::scaled_int32_node(OldMachineTerm::var(b), 8),
            )
        };
        for order in [declarations, [declarations[1], declarations[0]]] {
            let _session = crate::kernel::VerificationSession::enter();
            let [left, right] = order.map(|(name, ty)| {
                let owner = LocalFunctionId::new(None, "address_equality_binder".into());
                let binding = LocalBindingId::new(owner, false, 0, Some(name.into()));
                binding.initialize_program_type(ty);
                Address::new(
                    AddressBase::AutomaticLocal {
                        binding,
                        instance: LocalStorageInstance::Implicit,
                    },
                    offset(index, free),
                )
            });
            assert_eq!(left, right);
            let written = |a, b| {
                Proposition::condition_is(StoredConditionTerm::written_address_equal(a, b), true)
            };
            let zero = AddressOffset::constant(0);
            let body = Proposition::And(
                Box::new(written(&left, &right)),
                Box::new(written(
                    &left.with_offset(zero.clone()),
                    &right.with_offset(zero.clone()),
                )),
            );
            let quantified = crate::kernel::quantifiers::close_forall(
                BinderName::written("index"),
                index,
                Sort::ProgramInt32,
                &body,
            )
            .unwrap();
            let mapped = crate::kernel::quantifiers::rename_quantified_variable(
                &quantified,
                free,
                renamed,
                &Sort::ProgramInt32,
            )
            .unwrap();
            let Proposition::ForAll { var, body, .. } = &mapped else {
                panic!("expected forall")
            };
            let Proposition::And(indexed, constant) = body.as_ref() else {
                panic!("expected both address premises");
            };
            let check_addresses = |premise: &Proposition, expected_offset: AddressOffset| {
                let Proposition::ConditionIs(condition, true) = premise else {
                    panic!("expected condition")
                };
                let Some(crate::kernel::PointerEquality::Address(arguments)) =
                    condition.pointer_equality()
                else {
                    panic!("renaming folded the written address equality");
                };
                for (address, (name, ty)) in arguments.iter().zip(order) {
                    let AddressBase::AutomaticLocal { binding, .. } = address.atom() else {
                        panic!("expected automatic local");
                    };
                    assert_eq!(
                        (binding.spelling(), binding.program_type()),
                        (Some(name), Some(ty))
                    );
                    assert_eq!(address.offset(), expected_offset.shared());
                }
            };
            check_addresses(constant, zero);
            check_addresses(indexed, offset(**var, renamed));
            let shadowed = substitute_bitvector_variable_in_proposition(
                &mapped,
                **var,
                &OldMachineTerm::constant(3),
            );
            assert_eq!(shadowed, mapped);

            let instance = substitute_bitvector_variable_in_proposition(
                &mapped,
                renamed,
                &OldMachineTerm::var(free),
            );
            let Proposition::ForAll { body, .. } = &instance else {
                panic!("expected forall")
            };
            let Proposition::And(indexed, constant) = body.as_ref() else {
                panic!("expected both address premises")
            };
            check_addresses(indexed, offset(**var, free));
            assert_eq!(constant.literal_condition(), Some((true, true)));
        }
    }

    #[test]
    fn pointer_substitution_in_condition_terms_preserves_each_declaration() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(10998570);
        let root = KernelTerm::address_equal_raw([
            Address::symbolic(from).into_shared(),
            Address::symbolic(Variable(10998571)).into_shared(),
        ]);
        let term = Term::Condition(StoredConditionTerm::from_root(root.clone()).unwrap());
        let declarations = [
            ("first", ProgramType::Int32),
            ("second", ProgramType::Int64),
        ];
        let results = declarations.map(|(name, ty)| {
            let owner = LocalFunctionId::new(None, "condition_term_pointer_substitution".into());
            owner.record_declaration_spelling(name, false);
            let binding = LocalBindingId::new(owner, false, 0, Some(name.into()));
            binding.initialize_program_type(ty);
            let address = Address::new(
                AddressBase::AutomaticLocal {
                    binding,
                    instance: LocalStorageInstance::Implicit,
                },
                AddressOffset::constant(0),
            );
            substitute_pointer_variable_in_term(&term, from, &address)
        });
        for (result, (name, ty)) in results.iter().zip(declarations) {
            let Term::Condition(condition) = result else {
                panic!("expected condition")
            };
            let KernelTermNode::AddressEqual { arguments, .. } = condition.root().unwrap().node()
            else {
                panic!("expected address equality")
            };
            let AddressBase::AutomaticLocal { binding, .. } = arguments[0].atom() else {
                panic!("expected automatic local")
            };
            assert_eq!(binding.spelling(), Some(name));
            assert_eq!(binding.program_type(), Some(ty));
        }
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn pointer_substitution_in_a_boolean_call_keeps_its_integer_guard() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(10998576);
        let replacement = Address::symbolic(Variable(10998577));
        let right = Address::symbolic(Variable(10998578));
        let comparison = KernelTerm::integer_comparison(
            crate::kernel::IntegerComparisonOperator::LessEqual,
            [
                KernelTerm::variable(KernelType::Integer, Variable(10998579)),
                KernelTerm::integer_literal(4.into()),
            ],
        )
        .unwrap();
        let call = |left: &Address| {
            KernelTerm::fixture_call(
                KernelType::Bool,
                "within".into(),
                vec![
                    comparison.clone(),
                    KernelTerm::address_equal_raw([left.shared().clone(), right.shared().clone()]),
                ],
            )
        };
        let term = Term::Condition(
            StoredConditionTerm::from_root(call(&Address::symbolic(from))).unwrap(),
        );
        let Term::Condition(mapped) =
            substitute_pointer_variable_in_term(&term, from, &replacement)
        else {
            panic!("expected Boolean call");
        };
        assert!(
            mapped
                .operand_view()
                .syntax_equal(BooleanOperandView::Shared(&call(&replacement)))
        );
        assert!(!comparison.has_cached_native_argument());
    }

    #[test]
    fn condition_terms_and_mutex_guards_rewrite_the_same_stored_operand() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(10998561);
        let to = Variable(10998562);
        let word = |var| KernelTerm::variable(KernelType::Program(ProgramType::Int32), var);
        let comparison = |var| {
            KernelTerm::boolean_comparison_raw(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [word(var), KernelTerm::int32_literal(7)],
            )
        };
        let root = comparison(from);
        let held = StoredConditionTerm::from_root(root.clone()).unwrap();
        let mutex = MutexIdentity {
            mutex: Address::symbolic(from),
            epoch: Some(99),
        };
        let guard = ConditionalMutexGuard {
            identity: InstanceId::from_variable(Variable(10998563)),
            guard: mutex.clone(),
            initialization: mutex,
            held: held.clone(),
        };
        let replacement = OldMachineTerm::var(to);
        let Term::Condition(term) =
            substitute_bitvector_variable_in_term(&Term::Condition(held), from, &replacement)
        else {
            panic!("expected a condition term")
        };
        let Resource::ConditionalMutexGuard(mapped) = substitute_bitvector_variable_in_resource(
            &Resource::ConditionalMutexGuard(std::sync::Arc::new(guard.clone())),
            from,
            &replacement,
        ) else {
            panic!("expected a conditional guard")
        };
        assert_eq!(term.root(), Some(&comparison(to)));
        assert_eq!(mapped.held.root(), term.root());
        assert_eq!(mapped.guard, guard.guard);
        assert_eq!(mapped.initialization, guard.initialization);
        assert_eq!(mapped.identity, guard.identity);
        assert!(!root.has_cached_native_argument());
    }

    #[test]
    fn guard_substitution_renames_abstract_authority_but_preserves_concrete_acquisition() {
        let variable = Variable(71_900);
        let address = Address::symbolic(variable);
        let replacement = Address::symbolic(Variable(71_901));
        let abstract_guard = Resource::MutexGuard(MutexIdentity {
            epoch: None,
            mutex: address.clone(),
        });
        let concrete_guard = Resource::MutexGuard(MutexIdentity {
            epoch: Some(123),
            mutex: address,
        });
        assert_eq!(
            substitute_pointer_variable_in_resource(&abstract_guard, variable, &replacement),
            Resource::MutexGuard(MutexIdentity {
                epoch: None,
                mutex: replacement.clone()
            })
        );
        assert_eq!(
            substitute_pointer_variable_in_resource(&concrete_guard, variable, &replacement),
            concrete_guard
        );
    }

    #[test]
    fn lifetime_substitution_renames_abstract_authority_but_preserves_concrete_initialization() {
        let variable = Variable(71_900);
        let address = Address::symbolic(variable);
        let replacement = Address::symbolic(Variable(71_901));
        let abstract_guard = Resource::MutexLive(MutexIdentity {
            epoch: None,
            mutex: address.clone(),
        });
        let concrete_guard = Resource::MutexLive(MutexIdentity {
            epoch: Some(123),
            mutex: address,
        });
        assert_eq!(
            substitute_pointer_variable_in_resource(&abstract_guard, variable, &replacement),
            Resource::MutexLive(MutexIdentity {
                epoch: None,
                mutex: replacement.clone()
            })
        );
        assert_eq!(
            substitute_pointer_variable_in_resource(&concrete_guard, variable, &replacement),
            concrete_guard
        );
    }

    #[test]
    fn use_substitution_preserves_exact_share_and_diagnostic_address() {
        let variable = Variable(71_900);
        let address = Address::new(
            AddressBase::Symbolic(variable),
            AddressOffset::scaled_int32_node(OldMachineTerm::var(variable), 1),
        );
        let live = ResourceFact::own(Resource::MutexLive(MutexIdentity {
            epoch: Some(123),
            mutex: address,
        }));
        let resources = ResourceContext::new()
            .try_compose_with_fact(live.clone(), &PureFactContext::new())
            .unwrap();
        let support = resources.unique_owned_occurrence_for_fact(&live).unwrap().0;
        let ledger = crate::kernel::borrows::BorrowLedger::new();
        let participant = ledger.fresh_participant().unwrap();
        let (ledger, borrow) = ledger
            .lend_mutex_use(participant, participant, support, live)
            .unwrap();
        let fact = ledger
            .mutex_use_resource(borrow.usage, participant)
            .unwrap();
        let resource = fact.resource();
        assert_eq!(
            substitute_pointer_variable_in_resource(
                resource,
                variable,
                &Address::symbolic(Variable(71_901))
            ),
            *resource
        );
        assert_eq!(
            substitute_bitvector_variable_in_resource(
                resource,
                variable,
                &OldMachineTerm::constant(4)
            ),
            *resource
        );
    }

    #[test]
    fn unrelated_binder_preserves_nested_offset_state() {
        let base = SymbolicMemory::new();
        let metadata = Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::raw_add(
                AddressOffset::raw_add(
                    AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(100_000)), 4),
                    AddressOffset::constant(8),
                ),
                AddressOffset::constant(4),
            ),
        );
        let retained_state = crate::kernel::intern_memory(
            base.store(metadata, crate::kernel::test_terms::int32_literal_value(7)),
        );
        let rewritten = substitute_bitvector_variable_in_memory(
            retained_state.memory(),
            Variable(2_000_000),
            &OldMachineTerm::var(Variable(3_200_000)),
        );
        assert_eq!(
            crate::kernel::intern_memory(rewritten).arena_id(),
            retained_state.arena_id()
        );
    }

    #[test]
    fn state_substitutions_preserve_the_exact_borrow_ledger_root() {
        let ledger = crate::kernel::borrows::BorrowLedger::new();
        let participant = ledger.fresh_participant().expect("participant identity");
        let state = ExecutionState::new()
            .with_local("x", crate::kernel::test_terms::int32_variable_value(71_100))
            .with_borrow_ledger(Some(ledger))
            .with_borrow_participant(Some(participant));
        let bitvector_substituted = substitute_bitvector_variable_in_execution_state(
            &state,
            Variable(71_100),
            &OldMachineTerm::constant(4),
        );
        let pointer_substituted = substitute_pointer_variable_in_execution_state(
            &state,
            Variable(71_100),
            &Address::symbolic(Variable(71_101)),
        );

        let original = state.borrow_ledger().expect("state has ledger");
        assert!(
            original.shares_storage_with(
                bitvector_substituted
                    .borrow_ledger()
                    .expect("bitvector substitution has ledger")
            )
        );
        assert!(
            original.shares_storage_with(
                pointer_substituted
                    .borrow_ledger()
                    .expect("pointer substitution has ledger")
            )
        );
        assert_eq!(
            bitvector_substituted.borrow_participant(),
            Some(participant)
        );
        assert_eq!(pointer_substituted.borrow_participant(), Some(participant));
    }

    fn inherited_check(range: MemoryRange) -> LoopEffectCheck {
        LoopEffectCheck {
            effect: LoopEffect::Mutable(Vec::new()),
            span: LoopEffectSpan::Whole,
            context: None,
            origin: LoopEffectOrigin::InheritedResourceDerived,
            validated_ranges: Some(vec![range]),
        }
    }

    #[test]
    fn bitvector_substitution_rewrites_validated_inherited_ranges() {
        let from = Variable(71_001);
        // Range bounds are held as shared roots; import the written words.
        let bound = |word: OldMachineTerm| {
            StoredMachineTerm::from_root(
                crate::kernel::KernelTermImport::default()
                    .machine(MachineIntegerType::Int32, &word),
            )
            .expect("int32 bound")
        };
        let range = MemoryRange::from_bound_operands(
            Address::new(
                AddressBase::Concrete("substitution:range".into()),
                AddressOffset::scaled_int32_node(OldMachineTerm::var(from), 4),
            ),
            bound(OldMachineTerm::var(from)),
            bound(binary_node!(
                Int32,
                Add,
                OldMachineTerm::var(from),
                OldMachineTerm::constant(1),
            )),
            4,
            crate::kernel::RangeIndexKind::Int32,
        );
        let statement = ProgramStatement::Loop {
            test: crate::kernel::LoopTestRegion::expression(
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::LoopTestPosition::BeforeBody,
            ),
            update: None,
            invariant: Vec::new(),
            invariant_checks: Vec::new(),
            effect_checks: vec![inherited_check(range)],
            resource_specs: Vec::new(),
            ranking_measures: Vec::new(),
            structural_measure: None,
            body: Box::new(ProgramStatement::Skip),
            backedge_target: None,
            natural_exit_target: None,
        };
        let substituted = substitute_bitvector_variable_in_execution_statement(
            &statement,
            from,
            &OldMachineTerm::constant(4),
        );
        let ProgramStatement::Loop { effect_checks, .. } = substituted else {
            panic!("substitution changed the statement shape");
        };
        let actual = effect_checks[0]
            .validated_ranges()
            .expect("validated carrier must be retained");
        assert_eq!(actual[0].start(), &OldMachineTerm::constant(4));
        assert_eq!(actual[0].end(), &OldMachineTerm::constant(5));
        assert_eq!(actual[0].base.offset, AddressOffset::constant(16));
    }

    #[test]
    fn pointer_substitution_rewrites_validated_ranges_and_derived_interface() {
        let from = Variable(71_002);
        let replacement = Address::new(
            AddressBase::Concrete("substitution:replacement".into()),
            AddressOffset::constant(2),
        );
        let range = MemoryRange::new(
            Address::new(AddressBase::Symbolic(from), AddressOffset::constant(0)),
            OldMachineTerm::constant(0),
            OldMachineTerm::constant(1),
        );
        let statement = ProgramStatement::Loop {
            test: crate::kernel::LoopTestRegion::expression(
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::LoopTestPosition::BeforeBody,
            ),
            update: None,
            invariant: Vec::new(),
            invariant_checks: Vec::new(),
            effect_checks: vec![inherited_check(range)],
            resource_specs: Vec::new(),
            ranking_measures: Vec::new(),
            structural_measure: None,
            body: Box::new(ProgramStatement::Skip),
            backedge_target: None,
            natural_exit_target: None,
        };
        let substituted =
            substitute_pointer_variable_in_execution_statement(&statement, from, &replacement);
        let ProgramStatement::Loop { effect_checks, .. } = substituted else {
            panic!("substitution changed the statement shape");
        };
        assert_eq!(
            effect_checks[0].validated_ranges().unwrap()[0].base.offset,
            replacement.offset
        );

        let derived_segment = MemorySegment::new(
            ProgramExpression::value(ProgramValue::pointer(Address::new(
                AddressBase::Symbolic(from),
                AddressOffset::constant(0),
            ))),
            ProgramExpression::value(int32(0)),
            ProgramExpression::value(int32(1)),
        );
        let function =
            ProgramFunction::new(ProgramType::Void, "substitution", Vec::new(), statement)
                .with_contract(
                    Vec::new(),
                    Vec::new(),
                    vec![derived_segment],
                    Vec::new(),
                    true,
                )
                .with_resource_summary(Vec::new(), Vec::new())
                .with_resource_derived_mutable_frame();
        let substituted =
            substitute_pointer_variable_in_program_function(&function, from, &replacement);
        assert!(substituted.resource_derived_mutable_frame());
        assert_eq!(
            substituted.contract_mutable()[0].base,
            ProgramExpression::value(ProgramValue::pointer(replacement))
        );
    }
}

/// Resolves load variables in a proposition through
/// defining-equation propositions (`v == load(retained_state, ptr)`), restoring
/// the load terms. For surface-form synthesis, where the internal
/// names have no surface form but their loads do.
/// Resolves load variables in a proposition through the
/// thread-local registry, restoring the load terms the internal names
/// stand for. For surface-form synthesis when no defining equation is
/// in scope: the registry is the mint's own record of what each canonical
/// variable names.
pub fn resolve_load_variables_from_registry(proposition: &Proposition) -> Proposition {
    let mut variables = std::collections::BTreeSet::new();
    super::variable_collection::collect_proposition_bitvector_variables(
        proposition,
        &mut variables,
    );
    let mut resolved = proposition.clone();
    for variable in variables {
        if !crate::kernel::eval::is_load_variable(&variable) {
            continue;
        }
        let Some(load) = crate::kernel::eval::registered_load_origin_read_for_variable(&variable)
        else {
            continue;
        };
        resolved = if let Some(root) = load.integer_operand() {
            substitute_bitvector_variable_in_proposition(
                &resolved,
                variable,
                MachineOperandView::Shared(&root),
            )
        } else {
            substitute_bitvector_variable_in_proposition(&resolved, variable, &load.into_word())
        };
    }
    resolved
}

/// Capture-avoiding substitution for an algebraic quantifier variable.
///
/// Algebraic values can contain C and Integer fields, but only algebraic
/// binders shadow this substitution.  `TermRewrite` owns the corresponding
/// capture avoidance for constructor-match binders; this traversal adds the
/// proposition-quantifier layer that its leaf-only proposition API
/// deliberately does not cross.
pub(crate) fn substitute_algebraic_variable_in_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &AlgebraicTerm,
) -> Proposition {
    fn rewritten_term(term: &Term, from: Variable, to: &AlgebraicTerm) -> Term {
        let source = AlgebraicTerm {
            algebraic_type: to.algebraic_type.clone(),
            node: AlgebraicTermNode::Variable(from),
        };
        crate::kernel::proof::term_rewrite::TermRewrite::new(&source, to).term(term)
    }

    match proposition {
        Proposition::VolatileAccess(_) | Proposition::SequenceMembership { .. } => {
            let source = AlgebraicTerm {
                algebraic_type: to.algebraic_type.clone(),
                node: AlgebraicTermNode::Variable(from),
            };
            crate::kernel::proof::term_rewrite::TermRewrite::new(&source, to)
                .proposition(proposition)
        }
        Proposition::Equal(left, right) => Proposition::Equal(
            rewritten_term(left, from, to),
            rewritten_term(right, from, to),
        ),
        Proposition::ConditionIs(condition, value) => {
            let leaf = Proposition::condition_is(condition.clone(), *value);
            let source = AlgebraicTerm {
                algebraic_type: to.algebraic_type.clone(),
                node: AlgebraicTermNode::Variable(from),
            };
            crate::kernel::proof::term_rewrite::TermRewrite::new(&source, to).proposition(&leaf)
        }
        Proposition::Predicate { name, arguments } => Proposition::Predicate {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| rewritten_term(argument, from, to))
                .collect(),
        },
        Proposition::And(left, right) => Proposition::And(
            Box::new(substitute_algebraic_variable_in_proposition(left, from, to)),
            Box::new(substitute_algebraic_variable_in_proposition(
                right, from, to,
            )),
        ),
        Proposition::Or(left, right) => Proposition::Or(
            Box::new(substitute_algebraic_variable_in_proposition(left, from, to)),
            Box::new(substitute_algebraic_variable_in_proposition(
                right, from, to,
            )),
        ),
        Proposition::Not(body) => Proposition::Not(Box::new(
            substitute_algebraic_variable_in_proposition(body, from, to),
        )),
        Proposition::Implies(left, right) => Proposition::Implies(
            Box::new(substitute_algebraic_variable_in_proposition(left, from, to)),
            Box::new(substitute_algebraic_variable_in_proposition(
                right, from, to,
            )),
        ),
        Proposition::ForAll {
            var,
            sort,
            body,
            name,
        } if **var != from => Proposition::ForAll {
            var: *var,
            sort: sort.clone(),
            name: name.clone(),
            body: Box::new(substitute_algebraic_variable_in_proposition(body, from, to)),
        },
        Proposition::Exists {
            name,
            var,
            sort,
            body,
        } if **var != from => Proposition::Exists {
            name: name.clone(),
            var: *var,
            sort: sort.clone(),
            body: Box::new(substitute_algebraic_variable_in_proposition(body, from, to)),
        },
        // Kernel execution propositions cannot contain algebraic terms except
        // through their proposition-valued specification fields, and those
        // are never legal directly under a Surface algebraic quantifier.
        proposition => proposition.clone(),
    }
}

/// Applies a finite substitution to free variables simultaneously.
///
/// Sequentially applying a map is unsound when one replacement mentions a
/// variable that is also a key in the map: the later replacement rewrites the
/// value just installed by the earlier one.  Stage every source through a
/// fresh variable first, then install the requested replacements in a second
/// pass.  The ordinary substitution routine handles capture avoidance at each
/// quantifier boundary.
#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variables_in_proposition(
    proposition: &Proposition,
    substitutions: &BTreeMap<Variable, OldMachineTerm>,
) -> Proposition {
    if substitutions.is_empty() {
        return proposition.clone();
    }

    let mut reserved = BTreeSet::new();
    collect_proposition_bitvector_variables(proposition, &mut reserved);
    collect_proposition_bound_variables(proposition, &mut reserved);
    for (source, replacement) in substitutions {
        reserved.insert(*source);
        collect_bitvector_variables(replacement, &mut reserved);
    }

    let mut fresh_variables = KernelVariableGenerator::fresh_for(0, reserved);
    let staged = substitutions
        .keys()
        .map(|source| (*source, fresh_variables.next()))
        .collect::<Vec<_>>();

    let mut result = proposition.clone();
    for (source, temporary) in &staged {
        result = substitute_bitvector_variable_in_proposition(
            &result,
            *source,
            &OldMachineTerm::var(*temporary),
        );
    }
    for (source, temporary) in staged {
        result = substitute_bitvector_variable_in_proposition(
            &result,
            temporary,
            &substitutions[&source],
        );
    }
    result
}

pub(in crate::kernel) fn collect_proposition_bound_variables(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    let mut depth = 0;
    let mut current = proposition;
    while let Proposition::Implies(_, body) = current {
        depth += 1;
        current = body;
    }
    if depth > 128 {
        let mut pending = vec![proposition];
        while let Some(proposition) = pending.pop() {
            match proposition {
                Proposition::And(left, right)
                | Proposition::Or(left, right)
                | Proposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                Proposition::Not(body) => pending.push(body),
                Proposition::ForAll { var, body, .. } | Proposition::Exists { var, body, .. } => {
                    variables.insert(**var);
                    pending.push(body);
                }
                proposition => collect_proposition_bound_variables_one(proposition, variables),
            }
        }
        return;
    }
    collect_proposition_bound_variables_one(proposition, variables);
}

fn collect_proposition_bound_variables_one(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
) {
    match proposition {
        Proposition::VolatileAccess(event) => {
            collect_pointer_bound_variables(&event.pointer, variables);
            collect_expression_value_bound_variables(event.value.value(), variables);
        }
        Proposition::Equal(left, right) => {
            collect_term_bound_variables(left, variables);
            collect_term_bound_variables(right, variables);
        }
        Proposition::SequenceMembership { element, sequence } => {
            collect_expression_value_bound_variables(element.value(), variables);
            collect_sequence_bound_variables(sequence, variables);
        }
        Proposition::ConditionIs(condition, _) => {
            collect_stored_condition_bound_variables(condition, variables);
        }
        Proposition::Predicate { arguments, .. } => {
            for argument in arguments {
                collect_term_bound_variables(argument, variables);
            }
        }
        Proposition::ProgramExpressionEvaluates {
            state,
            expression,
            outcome,
        } => {
            collect_execution_state_bound_variables(state, variables);
            collect_program_expression_bound_variables(expression, variables);
            collect_expression_outcome_bound_variables(outcome, variables);
        }
        Proposition::ProgramConditionEvaluates {
            state, condition, ..
        } => {
            collect_execution_state_bound_variables(state, variables);
            collect_program_expression_bound_variables(condition, variables);
        }
        Proposition::ProgramStatementVerifies {
            state,
            statement,
            outcome,
        } => {
            collect_execution_state_bound_variables(state, variables);
            collect_execution_statement_bound_variables(statement, variables);
            collect_statement_outcome_bound_variables(outcome, variables);
        }
        Proposition::ProgramFunctionVerifies {
            state,
            function,
            arguments,
            outcome,
        } => {
            collect_execution_state_bound_variables(state, variables);
            collect_program_function_bound_variables(function, variables);
            for argument in arguments {
                collect_program_expression_bound_variables(argument, variables);
            }
            collect_function_outcome_bound_variables(outcome, variables);
        }
        Proposition::ProgramFunctionPartiallySatisfiesSpecification {
            function,
            specification,
        } => {
            collect_program_function_bound_variables(function, variables);
            collect_program_function_specification_bound_variables(specification, variables);
        }
        Proposition::MemoryLoads {
            memory,
            pointer,
            outcome,
            ..
        } => {
            collect_memory_bound_variables(memory, variables);
            collect_pointer_bound_variables(pointer, variables);
            collect_expression_outcome_bound_variables(outcome, variables);
        }
        Proposition::MemoryReadDefined {
            memory, pointer, ..
        }
        | Proposition::MemoryCanStore {
            memory, pointer, ..
        } => {
            collect_memory_bound_variables(memory, variables);
            collect_pointer_bound_variables(pointer, variables);
        }
        Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            ..
        } => {
            collect_memory_bound_variables(memory, variables);
            collect_pointer_bound_variables(base, variables);
            collect_expression_value_bound_variables(bytes.value(), variables);
        }
        Proposition::ResourceViewable {
            memory, resource, ..
        } => {
            collect_memory_bound_variables(memory, variables);
            collect_resource_bound_variables(resource, variables);
        }
        Proposition::ResourceSeparate { left, right }
        | Proposition::ResourceContains {
            parent: left,
            child: right,
        } => {
            collect_resource_bound_variables(left, variables);
            collect_resource_bound_variables(right, variables);
        }
        Proposition::ResourceComposition(resources) => {
            for fact in resources.facts() {
                collect_resource_bound_variables(fact.resource(), variables);
            }
        }
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            collect_proposition_bound_variables(left, variables);
            collect_proposition_bound_variables(right, variables);
        }
        Proposition::Not(body) => collect_proposition_bound_variables(body, variables),
        Proposition::ForAll { var, body, .. } | Proposition::Exists { var, body, .. } => {
            variables.insert(**var);
            collect_proposition_bound_variables(body, variables);
        }
    }
}

fn collect_term_bound_variables(term: &Term, variables: &mut BTreeSet<Variable>) {
    match term {
        Term::Condition(condition) => {
            collect_stored_condition_bound_variables(condition, variables)
        }
        Term::Bitvector32(bits) => collect_machine_bound_variables(bits.operand_view(), variables),
        Term::Integer(integer) => {
            if integer
                .root()
                .is_some_and(|root| matches!(root.node(), KernelTermNode::Match(_)))
            {
                // Integer match freshness uses the same carrier-aware walk
                // as the native match, including its scrutinee and arm scopes.
                super::variable_collection::collect_term_bitvector_variables(term, variables);
            } else {
                collect_integer_bound_variables(integer.old_form(), variables);
            }
        }
        Term::PointerOffset(offset) => {
            let root = offset.root();
            root.visit_root_in_order(false, |node| {
                if let Some(index) = node.index() {
                    collect_machine_bound_variables(MachineOperandView::Shared(index), variables);
                }
            });
        }
        Term::ProgramValue(value) => {
            if let Some(root) = value.root()
                && root.is_shared_machine_operand()
                && value.value().machine().is_some()
            {
                collect_shared_bound_variables(root, variables);
            } else {
                collect_program_value_bound_variables(value.old_form(), variables);
            }
        }
        Term::Sequence(sequence) => collect_sequence_bound_variables(sequence, variables),
        Term::Algebraic(term) => collect_algebraic_bound_variables(term.old_form(), variables),
        Term::ExecutionState(state) => collect_execution_state_bound_variables(state, variables),
        // A point binds nothing: it names a place.
        Term::ArrayReadPoint(_) => {}
    }
}

fn collect_sequence_bound_variables(sequence: &SequenceTerm, variables: &mut BTreeSet<Variable>) {
    match sequence.node.as_ref() {
        SequenceTermNode::Literal(values) => {
            for index in 0..values.len() {
                if let Some(value) = values.retained_value_ref(index) {
                    collect_expression_value_bound_variables(value, variables);
                } else {
                    collect_program_value_bound_variables(values.get(index).unwrap(), variables);
                }
            }
        }
        SequenceTermNode::Concat(left, right) => {
            collect_sequence_bound_variables(left, variables);
            collect_sequence_bound_variables(right, variables);
        }
    }
}

/// Resource fields read a retained machine word through its operand, as
/// [`ExecutionValue::machine`] gives it, and a pointer through
/// [`crate::kernel::ResourceFieldValues::pointer`], without exporting the
/// field; other fields walk their stored value.
fn collect_resource_field_bound_variables(
    fields: &crate::kernel::ResourceFieldValues,
    variables: &mut BTreeSet<Variable>,
) {
    for index in 0..fields.len() {
        match fields
            .retained_program(index)
            .and_then(ExecutionValue::machine)
        {
            Some((_, operand)) => collect_machine_bound_variables(operand, variables),
            None => match fields.pointer(index) {
                Some(pointer) => collect_written_pointer_bound_variables(pointer, variables),
                None => collect_algebraic_value_bound_variables(
                    fields.get(index).expect("field index"),
                    variables,
                ),
            },
        }
    }
}

fn collect_expression_value_bound_variables(
    value: &ExecutionValue,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some((_, operand)) = value.machine() {
        collect_machine_bound_variables(operand, variables);
    } else {
        collect_program_value_bound_variables(&value.native(), variables);
    }
}

/// The addresses and wide-pointer metadata a pointer mentions.
fn collect_written_pointer_bound_variables(pointer: &Pointer, variables: &mut BTreeSet<Variable>) {
    for address in pointer.pointers() {
        collect_pointer_bound_variables(address, variables);
    }
    for count in pointer.metadata_operands() {
        collect_machine_bound_variables(count, variables);
    }
}

fn collect_program_value_bound_variables(value: &ProgramValue, variables: &mut BTreeSet<Variable>) {
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_program_value_bound_variables(&record.numeric, variables);
            collect_program_value_bound_variables(
                &ProgramValue::Pointer(*record.pointer.clone()),
                variables,
            );
        }
        ProgramValue::Bool(bits) => collect_bitvector_bound_variables(bits.old_form(), variables),
        ProgramValue::Float32(bits) => {
            collect_bitvector_bound_variables(bits.old_form(), variables)
        }
        ProgramValue::Float64(bits) => {
            collect_bitvector_bound_variables(bits.old_form(), variables)
        }
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (_, operand) = value
                .written_integer_operand()
                .expect("wide integer operand");
            collect_machine_bound_variables(operand, variables);
        }
        ProgramValue::Pointer(pointer) => {
            collect_written_pointer_bound_variables(pointer, variables)
        }
        ProgramValue::Parameter(term) => collect_algebraic_bound_variables(term, variables),
        ProgramValue::Void => {}
    }
}

fn collect_algebraic_value_bound_variables<'a>(
    value: impl Into<ResourceFieldValue<'a>>,
    variables: &mut BTreeSet<Variable>,
) {
    match value.into() {
        ResourceFieldValue::Program(value) => {
            collect_program_value_bound_variables(value, variables)
        }
        ResourceFieldValue::Integer(value) => collect_integer_bound_variables(value, variables),
        ResourceFieldValue::Algebraic(value) => collect_algebraic_bound_variables(value, variables),
    }
}

fn collect_program_expression_bound_variables(
    expression: &ProgramExpression,
    variables: &mut BTreeSet<Variable>,
) {
    match expression {
        ProgramExpression::Value(value) => {
            if let Some((_, word)) = value.value().written_machine() {
                collect_machine_bound_variables(word, variables);
            } else {
                collect_program_value_bound_variables(value.old_form(), variables);
            }
        }
        ProgramExpression::Variable(_)
        | ProgramExpression::StringLiteral(_)
        | ProgramExpression::FunctionAddress(_)
        | ProgramExpression::StepResult { .. } => {}
        ProgramExpression::Cast { expression, .. } => {
            collect_program_expression_bound_variables(expression, variables);
        }
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_program_expression_bound_variables(condition, variables);
            collect_program_expression_bound_variables(then_branch, variables);
            collect_program_expression_bound_variables(else_branch, variables);
        }
        ProgramExpression::Negate(expression)
        | ProgramExpression::FloatNegate(expression)
        | ProgramExpression::FloatClassification { expression, .. }
        | ProgramExpression::EnumField {
            value: expression, ..
        }
        | ProgramExpression::EnumIs {
            value: expression, ..
        }
        | ProgramExpression::SliceLength(expression)
        | ProgramExpression::SliceData(expression) => {
            collect_program_expression_bound_variables(expression, variables);
        }
        ProgramExpression::EnumConstruct { fields, .. } => {
            for field in fields {
                collect_program_expression_bound_variables(field, variables);
            }
        }
        ProgramExpression::AddressOf(body)
        | ProgramExpression::CheckedObjectAddress(body)
        | ProgramExpression::Not(body)
        | ProgramExpression::Load(body)
        | ProgramExpression::BitwiseNot(body) => {
            collect_program_expression_bound_variables(body, variables)
        }
        ProgramExpression::PointerOffsetBytes { pointer, .. }
        | ProgramExpression::Subobject { pointer, .. }
        | ProgramExpression::TypedLoad { pointer, .. } => {
            collect_program_expression_bound_variables(pointer, variables)
        }
        crate::kernel::binary_c_expression!(left, right)
        | ProgramExpression::SliceFromRawParts {
            data: left,
            count: right,
        } => {
            collect_program_expression_bound_variables(left, variables);
            collect_program_expression_bound_variables(right, variables);
        }
    }
}

pub(in crate::kernel) fn collect_execution_statement_bound_variables(
    statement: &ProgramStatement,
    variables: &mut BTreeSet<Variable>,
) {
    match statement {
        ProgramStatement::ThrowOpaque(_)
        | ProgramStatement::BuiltinConstantP { .. }
        | ProgramStatement::Skip
        | ProgramStatement::EndAutomaticLifetimes { .. }
        | ProgramStatement::Break
        | ProgramStatement::Continue
        | ProgramStatement::Goto { .. }
        | ProgramStatement::DeclareAggregate { .. } => {}

        ProgramStatement::Declare {
            initializer,
            zero_fill,
            ..
        } => {
            for expression in initializer
                .iter()
                .chain(zero_fill.iter().flat_map(ZeroFill::expressions))
            {
                collect_program_expression_bound_variables(expression, variables);
            }
        }
        ProgramStatement::Assign { expression, .. }
        | ProgramStatement::Return(expression)
        | ProgramStatement::Throw(expression)
        | ProgramStatement::Assert {
            condition: expression,
            ..
        }
        | ProgramStatement::LoopTest {
            condition: expression,
            ..
        }
        | ProgramStatement::StepValue { expression, .. } => {
            collect_program_expression_bound_variables(expression, variables)
        }
        ProgramStatement::CreateClosure {
            captures: arguments,
            ..
        }
        | ProgramStatement::CallConstruct { arguments, .. }
        | ProgramStatement::Call { arguments, .. }
        | ProgramStatement::CallResult { arguments, .. } => {
            for argument in arguments {
                collect_program_expression_bound_variables(argument, variables);
            }
        }
        ProgramStatement::HeapAllocate { bytes, .. } => {
            collect_program_expression_bound_variables(bytes, variables)
        }
        ProgramStatement::HeapFree { pointer } => {
            collect_program_expression_bound_variables(pointer, variables)
        }
        ProgramStatement::Seq(statements) => {
            for statement in statements.iter() {
                collect_execution_statement_bound_variables(statement, variables);
            }
        }
        ProgramStatement::TryCatchInt32 {
            try_body, handler, ..
        }
        | ProgramStatement::UnwindCleanup {
            body: try_body,
            cleanup: handler,
        } => {
            collect_execution_statement_bound_variables(try_body, variables);
            collect_execution_statement_bound_variables(handler, variables);
        }
        ProgramStatement::Store { pointer, value }
        | ProgramStatement::TypedStore { pointer, value, .. } => {
            collect_program_expression_bound_variables(pointer, variables);
            collect_program_expression_bound_variables(value, variables);
        }
        ProgramStatement::CopyAggregate { target, source, .. }
        | ProgramStatement::InitializeScalarArray { target, source, .. } => {
            collect_program_expression_bound_variables(target, variables);
            collect_program_expression_bound_variables(source, variables);
        }
        ProgramStatement::Update {
            target, operand, ..
        } => {
            collect_program_expression_bound_variables(target, variables);
            collect_program_expression_bound_variables(operand, variables);
        }
        ProgramStatement::If {
            condition,
            then_branch,
            else_branch,
        } => {
            collect_program_expression_bound_variables(condition, variables);
            collect_execution_statement_bound_variables(then_branch, variables);
            collect_execution_statement_bound_variables(else_branch, variables);
        }
        ProgramStatement::Loop {
            test: loop_test,
            update,
            invariant,
            invariant_checks,
            effect_checks,
            body,
            ..
        } => {
            let condition = loop_test.source_condition();
            let test = loop_test.source_region();
            if let Some(condition) = condition {
                collect_program_expression_bound_variables(condition, variables);
            }
            for proposition in invariant {
                collect_proposition_bound_variables(proposition, variables);
            }
            for check in invariant_checks {
                collect_spec_proposition_bound_variables(check.proposition(), variables);
            }
            for check in effect_checks {
                collect_loop_effect_bound_variables(check.effect(), variables);
            }
            collect_execution_statement_bound_variables(body, variables);
            if let Some(test) = test {
                collect_execution_statement_bound_variables(&test.statement, variables);
            }
            if let Some(update) = update {
                collect_execution_statement_bound_variables(update, variables);
            }
        }
        ProgramStatement::Switch { expression, cases } => {
            collect_program_expression_bound_variables(expression, variables);
            for case in cases {
                collect_execution_statement_bound_variables(&case.body, variables);
            }
        }
    }
}

fn collect_loop_effect_bound_variables(effect: &LoopEffect, variables: &mut BTreeSet<Variable>) {
    let LoopEffect::Mutable(segments) = effect;
    for segment in segments {
        collect_memory_segment_bound_variables(segment, variables);
    }
}

fn collect_memory_segment_bound_variables(
    segment: &MemorySegment,
    variables: &mut BTreeSet<Variable>,
) {
    collect_program_expression_bound_variables(&segment.base, variables);
    collect_program_expression_bound_variables(&segment.start, variables);
    collect_program_expression_bound_variables(&segment.end, variables);
    if let Some(guard) = segment.guard() {
        collect_spec_proposition_bound_variables(guard, variables);
    }
}

pub(in crate::kernel) fn collect_execution_state_bound_variables(
    state: &ExecutionState,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some(destination) = &state.aggregate_destination {
        collect_pointer_bound_variables(&destination.pointer, variables);
    }
    for binding in state.locals.bindings.values() {
        if let LocalBinding::Object { value, .. } = binding {
            collect_expression_value_bound_variables(value, variables);
        }
    }
    collect_memory_bound_variables(state.memory(), variables);
    for fact in state.resources.facts() {
        collect_resource_bound_variables(fact.resource(), variables);
    }
}

pub(in crate::kernel) fn collect_statement_outcome_bound_variables(
    outcome: &StatementOutcome,
    variables: &mut BTreeSet<Variable>,
) {
    match outcome {
        StatementOutcome::Normal(state)
        | StatementOutcome::LoopTestFalse(state)
        | StatementOutcome::Break(state)
        | StatementOutcome::Continue(state)
        | StatementOutcome::Jump { state, .. } => {
            collect_execution_state_bound_variables(state, variables)
        }
        StatementOutcome::Return { value, state } | StatementOutcome::Throw { value, state } => {
            collect_expression_value_bound_variables(value, variables);
            collect_execution_state_bound_variables(state, variables);
        }
        StatementOutcome::VerificationDiverges
        | StatementOutcome::UndefinedBehavior(_)
        | StatementOutcome::RuntimeError(_) => {}
    }
}

fn collect_function_outcome_bound_variables(
    outcome: &FunctionOutcome,
    variables: &mut BTreeSet<Variable>,
) {
    match outcome {
        FunctionOutcome::Return { value, state } | FunctionOutcome::Throw { value, state } => {
            collect_expression_value_bound_variables(value, variables);
            collect_execution_state_bound_variables(state, variables);
        }
        FunctionOutcome::VerificationDiverges
        | FunctionOutcome::UndefinedBehavior(_)
        | FunctionOutcome::RuntimeError(_) => {}
    }
}

fn collect_spec_proposition_bound_variables(
    proposition: &SpecProposition,
    variables: &mut BTreeSet<Variable>,
) {
    match proposition {
        SpecProposition::ForAllMachineInteger { variable, body, .. }
        | SpecProposition::ForAllInt32 { variable, body, .. }
        | SpecProposition::ForAllPointer { variable, body, .. }
        | SpecProposition::ExistsMachineInteger { variable, body, .. }
        | SpecProposition::ExistsInt32 { variable, body, .. }
        | SpecProposition::ExistsPointer { variable, body, .. } => {
            variables.insert(*variable);
            collect_spec_proposition_bound_variables(body, variables);
        }
        SpecProposition::And(left, right)
        | SpecProposition::Or(left, right)
        | SpecProposition::Implies(left, right) => {
            collect_spec_proposition_bound_variables(left, variables);
            collect_spec_proposition_bound_variables(right, variables);
        }
        SpecProposition::Not(body) => collect_spec_proposition_bound_variables(body, variables),
        _ => {}
    }
}

fn collect_resource_spec_bound_variables(
    resource: &ResourceSpec,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some((_, lo, hi)) = resource.view_iteration.as_deref() {
        collect_program_expression_bound_variables(lo, variables);
        collect_program_expression_bound_variables(hi, variables);
    }
    match resource.term() {
        ResourceTerm::Instance { resource, .. } => {
            collect_resource_term_bound_variables(resource, variables)
        }
        ResourceTerm::PopulationAuthority { protected, .. } => {
            collect_resource_spec_bound_variables(&protected.resource, variables)
        }
        ResourceTerm::MutexGuard { mutex, .. } | ResourceTerm::MutexLive { mutex, .. } => {
            collect_program_expression_bound_variables(mutex, variables)
        }
        ResourceTerm::MutexUse {
            mutex, protected, ..
        } => {
            collect_program_expression_bound_variables(mutex, variables);
            if let Some(protected) = protected {
                collect_resource_spec_bound_variables(&protected.resource, variables);
            }
        }
        ResourceTerm::Publication { flag, payload, .. } => {
            collect_program_expression_bound_variables(flag, variables);
            collect_resource_spec_bound_variables(&payload.resource, variables);
        }
        ResourceTerm::Memory(segment) => collect_memory_segment_bound_variables(segment, variables),
        ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
            for argument in arguments {
                if let Some(argument) = argument.as_program() {
                    collect_program_expression_bound_variables(argument, variables);
                }
            }
        }
        ResourceTerm::Iterated(spec) => {
            for expression in spec.expressions() {
                collect_program_expression_bound_variables(expression, variables);
            }
        }
    }
    if let ResourceQuantity::Count(quantity) = resource.quantity() {
        collect_program_expression_bound_variables(quantity, variables);
    }
}

fn collect_resource_term_bound_variables(
    resource: &ResourceTerm,
    variables: &mut BTreeSet<Variable>,
) {
    match resource {
        ResourceTerm::Instance { resource, .. } => {
            collect_resource_term_bound_variables(resource, variables)
        }
        ResourceTerm::PopulationAuthority { protected, .. } => {
            collect_resource_spec_bound_variables(&protected.resource, variables)
        }
        ResourceTerm::MutexGuard { mutex, .. } | ResourceTerm::MutexLive { mutex, .. } => {
            collect_program_expression_bound_variables(mutex, variables)
        }
        ResourceTerm::MutexUse {
            mutex, protected, ..
        } => {
            collect_program_expression_bound_variables(mutex, variables);
            if let Some(protected) = protected {
                collect_resource_spec_bound_variables(&protected.resource, variables);
            }
        }
        ResourceTerm::Publication { flag, payload, .. } => {
            collect_program_expression_bound_variables(flag, variables);
            collect_resource_spec_bound_variables(&payload.resource, variables);
        }
        ResourceTerm::Memory(segment) => collect_memory_segment_bound_variables(segment, variables),
        ResourceTerm::Composite { arguments, .. } | ResourceTerm::Token { arguments, .. } => {
            for argument in arguments {
                if let Some(argument) = argument.as_program() {
                    collect_program_expression_bound_variables(argument, variables);
                }
            }
        }
        ResourceTerm::Iterated(spec) => {
            for expression in spec.expressions() {
                collect_program_expression_bound_variables(expression, variables);
            }
        }
    }
}

pub(in crate::kernel) fn collect_program_function_bound_variables(
    function: &ProgramFunction,
    variables: &mut BTreeSet<Variable>,
) {
    collect_program_function_contract_interface_bound_variables(
        function.contract_interface(),
        variables,
    );
    collect_execution_statement_bound_variables(function.body(), variables);
}

/// Collects only bound variables in the body-independent contract interface.
/// This is the companion to the bitvector collector used for named callback
/// contracts; no template statement or storage is traversed.
pub(in crate::kernel) fn collect_program_function_contract_interface_bound_variables(
    interface: &FunctionContractInterface,
    variables: &mut BTreeSet<Variable>,
) {
    for resource in interface
        .proof_parameters()
        .iter()
        .chain(interface.resource_requires())
        .chain(interface.resource_ensures())
        .chain(interface.resource_constructors())
    {
        collect_resource_spec_bound_variables(resource, variables);
    }
    for proposition in interface
        .contract_requires()
        .iter()
        .chain(interface.contract_ensures())
        .chain(interface.exceptional_ensures())
    {
        collect_spec_proposition_bound_variables(proposition, variables);
    }
    for segment in interface.contract_mutable() {
        collect_memory_segment_bound_variables(segment, variables);
    }
}

fn collect_program_function_specification_bound_variables(
    specification: &FunctionSpecification,
    variables: &mut BTreeSet<Variable>,
) {
    collect_execution_state_bound_variables(specification.state(), variables);
    for argument in specification.arguments() {
        collect_program_expression_bound_variables(argument, variables);
    }
    for requirement in specification.requires() {
        collect_proposition_bound_variables(requirement, variables);
    }
    collect_function_outcome_bound_variables(specification.outcome(), variables);
}

fn collect_expression_outcome_bound_variables(
    outcome: &ExpressionOutcome<StoredProgramValue>,
    variables: &mut BTreeSet<Variable>,
) {
    if let ExpressionOutcome::Value(value) = outcome {
        collect_expression_value_bound_variables(value.value(), variables);
    }
}

fn collect_pointer_bound_variables(pointer: &Address, variables: &mut BTreeSet<Variable>) {
    match &pointer.base {
        AddressBase::PureFunctionApplication(_) => {
            collect_proposition_capture_variables(
                &Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::written_address_equal(pointer, pointer),
                    true,
                ),
                variables,
            );
        }
        AddressBase::FunctionSymbolic(variable)
        | AddressBase::Symbolic(variable)
        | AddressBase::ExternalObject(variable) => {
            variables.insert(*variable);
        }
        AddressBase::ContractResult
        | AddressBase::ContractException
        | AddressBase::AggregateReturn { .. }
        | AddressBase::StaticObject { .. }
        | AddressBase::AutomaticLocal { .. }
        | AddressBase::ReferenceCarrier { .. }
        | AddressBase::Concrete(_)
        | AddressBase::StringLiteral { .. }
        | AddressBase::Function(_)
        | AddressBase::ExternalArgument
        | AddressBase::Load(_)
        | AddressBase::SliceData(_)
        | AddressBase::Heap(_)
        | AddressBase::Temporary(_) => {}
    }
    collect_pointer_offset_bound_variables(&pointer.offset, variables);
}

#[cfg(test)]
thread_local! {
    static MEMORY_BOUND_CELL_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A debug cross-check's own whole collection is not counted.
#[cfg(test)]
fn count_memory_bound_cell_visit() {
    if !crate::instrumentation::in_uncharged_debug_check() {
        MEMORY_BOUND_CELL_VISITS.with(|count| count.set(count.get() + 1));
    }
}

/// The memory cells bound-variable collection visited on this thread so far.
#[cfg(test)]
pub(crate) fn memory_bound_cell_visits() -> usize {
    MEMORY_BOUND_CELL_VISITS.with(std::cell::Cell::get)
}

fn collect_memory_bound_variables(memory: &SymbolicMemory, variables: &mut BTreeSet<Variable>) {
    // While a fact set reserves a fact's variables, an interned state's
    // bound variables are walked once: they depend on the state alone,
    // and the set already reserves those of every state walked before.
    // A state derived from one already walked adds only the bound
    // variables of the entries it changed since.
    if let Some(shared) = crate::kernel::primitives::interned_storage_of(memory) {
        if crate::kernel::reasoning::variable_collection::bound_state_already_reserved(
            shared.arena_id(),
        ) {
            return;
        }
        if let Some(base) =
            crate::kernel::reasoning::variable_collection::bound_reserved_base(&shared)
        {
            // The whole walk this replaces charged nothing; the diffs it
            // reads charge per change, so they run uncharged.
            crate::instrumentation::without_charging(|| {
                collect_memory_bound_variables_entering(base.memory(), memory, variables);
            });
            return;
        }
    }
    for pointer in memory
        .heap
        .uninitialized_objects
        .keys()
        .chain(memory.heap.initialized.as_map().keys())
    {
        collect_pointer_bound_variables(pointer, variables);
    }
    for (pointer, byte) in memory.heap.initialized.partial_map().iter() {
        collect_pointer_bound_variables(pointer, variables);
        if let Some(value) = &byte.value {
            collect_program_value_bound_variables(value, variables);
        }
    }
    for contents in memory.blocks.values() {
        collect_machine_bound_variables(contents.allocation_size().byte_operand(), variables);
    }
    for (pointer, value) in memory.cells.concrete().iter() {
        #[cfg(test)]
        count_memory_bound_cell_visit();
        collect_pointer_bound_variables(pointer, variables);
        collect_expression_value_bound_variables(value.value(), variables);
    }
    // A run's slots are named uniformly per spelling shape wherever
    // `run_shape_representatives` says so, and then mention the same bound
    // variables as their shape's representative (a slot's own load variable
    // is never a binder); otherwise every slot is visited.
    for run in memory.cells.runs() {
        let slots = crate::kernel::reasoning::memory_resolution::run_shape_representatives(run)
            .unwrap_or_else(|| run.live_indexes().collect());
        for index in slots {
            collect_pointer_bound_variables(&run.slot_pointer(index), variables);
            collect_program_value_bound_variables(&run.value(index), variables);
        }
    }
}

/// [`collect_memory_bound_variables`] over only the entries `memory` holds
/// differently from `base`: with `base`'s bound variables these include
/// all of `memory`'s, and each is one of `memory`'s.
fn collect_memory_bound_variables_entering(
    base: &SymbolicMemory,
    memory: &SymbolicMemory,
    variables: &mut BTreeSet<Variable>,
) {
    for (before, after) in [
        (
            &base.heap.uninitialized_objects,
            &memory.heap.uninitialized_objects,
        ),
        (
            base.heap.initialized.as_map(),
            memory.heap.initialized.as_map(),
        ),
    ] {
        for change in before.diff(after) {
            let pointer = change.key();
            if after.contains_key(pointer) {
                collect_pointer_bound_variables(pointer, variables);
            }
        }
    }
    let before = base.heap.initialized.partial_map();
    let after = memory.heap.initialized.partial_map();
    for change in before.diff(after) {
        let pointer = change.key();
        if let Some(byte) = after.get(pointer) {
            collect_pointer_bound_variables(pointer, variables);
            if let Some(value) = &byte.value {
                collect_program_value_bound_variables(value, variables);
            }
        }
    }
    for change in base.blocks.diff(&memory.blocks) {
        if let Some(contents) = memory.blocks.get(change.key()) {
            collect_machine_bound_variables(contents.allocation_size().byte_operand(), variables);
        }
    }
    for change in base.cells.concrete().diff(memory.cells.concrete()) {
        let pointer = change.key();
        if let Some(value) = memory.cells.concrete().get(pointer) {
            #[cfg(test)]
            count_memory_bound_cell_visit();
            collect_pointer_bound_variables(pointer, variables);
            collect_expression_value_bound_variables(value.value(), variables);
        }
    }
    for (_, after) in base.cells.run_diff(&memory.cells) {
        let Some(run) = after else {
            continue;
        };
        let slots = crate::kernel::reasoning::memory_resolution::run_shape_representatives(run)
            .unwrap_or_else(|| run.live_indexes().collect());
        for index in slots {
            collect_pointer_bound_variables(&run.slot_pointer(index), variables);
            collect_program_value_bound_variables(&run.value(index), variables);
        }
    }
}

fn collect_resource_bound_variables(resource: &Resource, variables: &mut BTreeSet<Variable>) {
    match resource {
        Resource::Star(pair) => {
            collect_resource_bound_variables(&pair.0, variables);
            collect_resource_bound_variables(&pair.1, variables);
        }
        Resource::Emp | Resource::Footprint(_) => {}
        Resource::Parameter(v) => {
            variables.insert(*v);
        }
        Resource::PopulationAuthority(description) => {
            description
                .visit_values(|value| collect_algebraic_value_bound_variables(value, variables));
        }
        Resource::MutexUse(identity) => {
            if let Some(p) = &identity.protected {
                p.visit_values(|v| collect_algebraic_value_bound_variables(v, variables));
            }
            if identity.binding.is_none() {
                collect_pointer_bound_variables(&identity.mutex, variables);
            }
        }
        Resource::ConditionalMutexGuard(carrier) => {
            collect_stored_condition_bound_variables(&carrier.held, variables)
        }
        Resource::MutexGuard(identity) | Resource::MutexLive(identity) => {
            if identity.epoch.is_none() {
                let pointer = &identity.mutex;
                collect_pointer_bound_variables(pointer, variables);
            }
        }
        Resource::Publication(right) => {
            right
                .payload
                .visit_values(|v| collect_algebraic_value_bound_variables(v, variables));
            collect_pointer_bound_variables(&right.flag, variables);
            if let Some(value) = &right.observed {
                collect_expression_value_bound_variables(value.value(), variables);
            }
        }
        Resource::Instance(instance) => {
            collect_resource_field_bound_variables(&instance.arguments, variables);
            collect_resource_field_bound_variables(&instance.fields, variables);
            crate::kernel::ResourceReference::visit_captured_values(
                instance.resource_arguments(),
                |value| {
                    collect_algebraic_value_bound_variables(value, variables);
                },
            );
        }

        Resource::Memory(range) => {
            collect_memory_range_bound_variables(range, variables);
        }
        Resource::Iterated(iterated) => {
            for pointer in iterated.pointers() {
                collect_pointer_bound_variables(pointer, variables);
            }
            for operand in iterated.operands() {
                collect_machine_bound_variables(operand, variables);
            }
        }
        Resource::Composite { arguments, .. } | Resource::Token { arguments, .. } => {
            collect_resource_field_bound_variables(arguments, variables);
        }
    }
}

fn collect_memory_range_bound_variables(range: &MemoryRange, variables: &mut BTreeSet<Variable>) {
    collect_pointer_bound_variables(&range.base, variables);
    let (start, end) = range.retained_bounds();
    collect_machine_bound_variables(start.operand_view(), variables);
    collect_machine_bound_variables(end.operand_view(), variables);
}

/// Collects identities introduced by `RangeFold` binders inside a term.
/// `collect_bitvector_variables` intentionally removes those identities from
/// its result because they are not free; freshness construction needs the
/// bound identities as well so a logical or fold binder cannot reuse one.
fn collect_machine_bound_variables(
    operand: MachineOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
) {
    // A written value or variable introduces no binder. Binders live on
    // enclosing quantifiers, matches and folds.
    if operand.written_leaf().is_some() {
        return;
    }
    match operand {
        MachineOperandView::Old(word) => collect_bitvector_bound_variables(word, variables),
        MachineOperandView::Shared(root) => collect_shared_bound_variables(root, variables),
    }
}

fn collect_stored_condition_bound_variables(
    condition: &StoredConditionTerm,
    variables: &mut BTreeSet<Variable>,
) {
    match condition.operand_view() {
        BooleanOperandView::Shared(root) => collect_shared_bound_variables(root, variables),
    }
}

fn push_offset_indices<'a>(
    offset: &'a crate::kernel::SharedAddressOffset,
    pending: &mut Vec<&'a KernelTerm>,
) {
    offset.visit_root_while(|node| {
        if super::variable_collection::checked_collection_checkpoint() {
            return false;
        }
        pending.extend(node.index());
        true
    });
}

fn collect_call_bound_variables(
    arguments: &[PureFunctionArgument],
    variables: &mut BTreeSet<Variable>,
) {
    for argument in arguments {
        collect_call_argument_bound_variables(argument, variables);
    }
}

fn collect_written_call_bound_variables(
    slots: &[crate::kernel::WrittenWordSlot],
    variables: &mut BTreeSet<Variable>,
) {
    use crate::kernel::{ApplicationSlot, WrittenCompoundPart as Part, WrittenWordSlot as Slot};

    let mut pending = vec![slots.iter()];
    while let Some(slots) = pending.last_mut() {
        if super::variable_collection::checked_collection_checkpoint() {
            return;
        }
        let Some(slot) = slots.next() else {
            pending.pop();
            continue;
        };
        match slot {
            Slot::Call(call) => pending.push(call.parts().1.iter()),
            Slot::Produced(producer)
                if let MachineOperandView::Shared(root) = producer.operand_view()
                    && (root.node().written_word_slots().is_some()
                        || matches!(
                            root.node(),
                            KernelTermNode::MachineWordCall { .. } | KernelTermNode::Match(_)
                        )) =>
            {
                collect_shared_bound_variables(root, variables);
            }
            Slot::MixedCall(call) => {
                for slot in call.parts().1 {
                    match slot {
                        ApplicationSlot::Scalar { producer, .. } => {
                            if let Some(root) = slot.retained_compound_machine_argument() {
                                collect_shared_bound_variables(root, variables);
                            } else {
                                collect_scalar_producer_bound_variables(producer, variables);
                            }
                        }
                        ApplicationSlot::Input(argument) => {
                            collect_call_argument_bound_variables(argument, variables);
                        }
                    }
                }
            }
            Slot::Compound(compound) => {
                for part in compound.parts() {
                    match part {
                        Part::Leaf(slot) => {
                            collect_written_call_bound_variables(
                                std::slice::from_ref(slot),
                                variables,
                            );
                        }
                        Part::Choice(condition) => collect_condition_view_bound_variables(
                            condition.variable_collection_view(),
                            variables,
                        ),
                        Part::Fold(accumulator, item) => variables.extend([*accumulator, *item]),
                        Part::Match(scrutinee, declarations) => {
                            collect_algebraic_bound_variables(scrutinee.old_form(), variables);
                            for declaration in declarations {
                                for binding in &declaration.bindings {
                                    if binding.machine_variable().is_none() {
                                        collect_algebraic_value_bound_variables(
                                            &binding.written(),
                                            variables,
                                        );
                                    }
                                }
                            }
                        }
                        Part::Cast(..) | Part::Atom(_) => {}
                    }
                }
            }
            _ => collect_bitvector_bound_variables(slot.written(), variables),
        }
    }
}

fn collect_application_bound_variables(
    application: &SharedPureApplication,
    variables: &mut BTreeSet<Variable>,
) {
    for index in 0..application.arity() {
        if let Some(root) = application
            .written_machine_argument(index)
            .and_then(|value| value.root())
        {
            collect_shared_bound_variables(root, variables);
        } else {
            collect_call_argument_bound_variables(application.argument(index), variables);
        }
    }
}

fn collect_call_argument_bound_variables(
    argument: &PureFunctionArgument,
    variables: &mut BTreeSet<Variable>,
) {
    match argument {
        PureFunctionArgument::SharedMachine(value) => {
            collect_machine_bound_variables(value.operand_view(), variables);
        }
        PureFunctionArgument::Value(value) => {
            collect_program_value_bound_variables(value, variables)
        }
        PureFunctionArgument::Algebraic(term) => collect_algebraic_bound_variables(term, variables),
        PureFunctionArgument::Integer(_) => {}
        // The array's point binds nothing: it names a place.
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_program_value_bound_variables(pointer, variables);
        }
    }
}

/// A scalar call argument's bound variables, read from its retained value
/// without exporting a shared root to its native form.
fn collect_scalar_producer_bound_variables(
    producer: &crate::kernel::RetainedProgramValue,
    variables: &mut BTreeSet<Variable>,
) {
    match producer.value() {
        ExecutionValue::Native(value) => collect_program_value_bound_variables(value, variables),
        ExecutionValue::Shared(root) => collect_shared_bound_variables(root, variables),
    }
}

/// A typed call argument's bound variables, read from its root: an Integer
/// argument binds nothing, a machine integer is its own operand, and any
/// other root is walked by [`collect_shared_bound_variables`].
fn push_call_argument_root<'a>(
    argument: &'a KernelTerm,
    pending: &mut Vec<&'a KernelTerm>,
    variables: &mut BTreeSet<Variable>,
) {
    match argument.ty() {
        crate::kernel::KernelType::Integer => {}
        crate::kernel::KernelType::Program(ty)
            if MachineIntegerType::from_program_type(*ty).is_some() =>
        {
            collect_machine_bound_variables(MachineOperandView::Shared(argument), variables);
        }
        _ => pending.push(argument),
    }
}

fn collect_shared_bound_variables(root: &KernelTerm, variables: &mut BTreeSet<Variable>) {
    let mut pending = vec![root];
    let mut seen = std::collections::HashSet::new();
    while let Some(root) = pending.pop() {
        if super::variable_collection::checked_collection_checkpoint() {
            return;
        }
        if root.is_shared_machine_operand()
            && !root.has_machine_reads()
            && !root.has_machine_conversions()
            && !root.has_machine_folds()
            && !root.has_machine_matches()
        {
            continue;
        }
        if !seen.insert(root.id()) {
            continue;
        }
        match root.node() {
            KernelTermNode::Variable(variable)
                if matches!(
                    root.ty(),
                    crate::kernel::KernelType::Algebraic(_) | crate::kernel::KernelType::Integer
                ) =>
            {
                variables.insert(*variable);
            }
            _ if root.ty() == &crate::kernel::KernelType::Integer => {
                let PureFunctionArgument::Integer(term) =
                    crate::kernel::KernelTermExport::default()
                        .argument(root)
                        .expect("written Integer match field")
                else {
                    unreachable!("Integer match field");
                };
                collect_integer_bound_variables(&term, variables);
            }
            KernelTermNode::BoolLiteral(_) | KernelTermNode::Variable(_) => {}
            KernelTermNode::Constructor(constructor) => pending.extend(&constructor.fields),
            KernelTermNode::ProgramParameter { operand } => pending.push(operand),
            KernelTermNode::MachineBinary { arguments, .. }
            | KernelTermNode::BoolOverflow { arguments, .. }
            | KernelTermNode::BoolCompare { arguments, .. }
            | KernelTermNode::BoolEqual { arguments } => pending.extend(arguments),
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. }
            | KernelTermNode::BoolCast { operand, .. } => pending.push(operand),
            KernelTermNode::MachineIf { arguments }
            | KernelTermNode::BoolIf { arguments }
            | KernelTermNode::AlgebraicIf { arguments } => pending.extend(arguments),
            KernelTermNode::AddressEqual { arguments, .. } => {
                for address in arguments {
                    push_offset_indices(address.offset(), &mut pending);
                }
            }
            KernelTermNode::AddressOffsetEqual { arguments } => {
                for offset in arguments {
                    push_offset_indices(offset, &mut pending);
                }
            }
            KernelTermNode::PointerEqual(pair) => {
                for pointer in pair.arguments() {
                    pending.extend(pointer.len());
                    for address in pointer.addresses() {
                        push_offset_indices(address.offset(), &mut pending);
                    }
                }
            }
            KernelTermNode::Call { arguments, .. }
                if root.ty() == &crate::kernel::KernelType::Bool
                    || root.is_shared_machine_operand() =>
            {
                for argument in arguments {
                    if let Some(written) = argument.written_argument() {
                        collect_call_argument_bound_variables(written, variables);
                    } else if argument.ty() == &crate::kernel::KernelType::Bool
                        || (root.is_shared_machine_operand()
                            && argument.is_shared_machine_operand())
                    {
                        pending.push(argument);
                    } else {
                        push_call_argument_root(argument, &mut pending, variables);
                    }
                }
            }
            KernelTermNode::IntegerCompare { .. }
            | KernelTermNode::FloatIdentity { .. }
            | KernelTermNode::FloatCompare { .. }
            | KernelTermNode::FloatClassify { .. }
            | KernelTermNode::AlgebraicEqual { .. } => {
                collect_condition_view_bound_variables(BooleanOperandView::Shared(root), variables);
            }
            _ if root.ty() == &crate::kernel::KernelType::Bool => {
                collect_condition_view_bound_variables(BooleanOperandView::Shared(root), variables);
            }
            KernelTermNode::ApplicationCount(count) => {
                collect_application_bound_variables(&count.application, variables);
            }
            KernelTermNode::MachineWordCall { arguments, .. } => pending.extend(arguments),
            // As a native call argument, an Integer argument binds nothing.
            KernelTermNode::FloatCall(call) => pending.extend(
                call.arguments
                    .iter()
                    .filter(|argument| argument.ty() != &crate::kernel::KernelType::Integer),
            ),
            KernelTermNode::MachineObservationInput { observation, .. }
                if let Some(application) = observation.captured_machine_application() =>
            {
                collect_application_bound_variables(application, variables);
            }
            KernelTermNode::MachineObservationInput { observation, .. }
                if let Some((_, slots)) = observation.written_call_parts() =>
            {
                collect_written_call_bound_variables(slots, variables);
            }
            node if let Some((_, slots)) = node.written_word_slots() => {
                collect_written_call_bound_variables(slots, variables);
            }
            KernelTermNode::Fold(fold) => {
                variables.extend([fold.accumulator, fold.item]);
                pending.extend(&fold.arguments);
            }
            KernelTermNode::Match(matched) => {
                pending.extend(&matched.arguments);
                pending.extend(matched.arms.iter().flat_map(|arm| &arm.bindings));
            }
            KernelTermNode::AlgebraicRead(read) => {
                let (point, address) = read.parts();
                collect_memory_bitvector_variables(point.seen_memory().memory(), variables);
                collect_pointer_offset_bound_variables(
                    &address.written().expect("retained read address").offset,
                    variables,
                );
            }
            KernelTermNode::AlgebraicCall(call) => {
                for (argument, shared) in call.arguments.iter().zip(&call.shared_machine_arguments)
                {
                    match shared {
                        Some(value) => {
                            collect_machine_bound_variables(value.operand_view(), variables)
                        }
                        None => push_call_argument_root(argument, &mut pending, variables),
                    }
                }
            }
            _ if matches!(
                root.ty(),
                crate::kernel::KernelType::Algebraic(_) | crate::kernel::KernelType::ArrayRef(_)
            ) || matches!(
                root.ty(),
                crate::kernel::KernelType::Program(ty)
                    if ty.is_pointer() || ty.is_slice_pointer()
            ) =>
            {
                // A pointer, or an array's pointer (its point binds nothing),
                // is read through its handle's written view in place.
                let pointer = match root.node() {
                    KernelTermNode::ArrayReference { pointer, .. } => pointer,
                    _ => root,
                };
                if let Some(pointer) = pointer
                    .pointer_payload()
                    .and_then(crate::kernel::SharedPointer::written_view)
                {
                    collect_written_pointer_bound_variables(pointer, variables);
                } else {
                    let field = crate::kernel::KernelTermExport::default()
                        .argument(root)
                        .expect("written match field");
                    collect_call_argument_bound_variables(&field, variables);
                }
            }
            // Freshness also reserves identities inside states and declarations.
            KernelTermNode::MemoryLoad { point, address, .. } => {
                collect_memory_bitvector_variables(point.seen_memory().memory(), variables);
                collect_pointer_offset_bound_variables(
                    &address.written().expect("retained read address").offset,
                    variables,
                );
            }
            KernelTermNode::FloatRead(read) => {
                let (point, address) = read.parts();
                collect_memory_bitvector_variables(point.seen_memory().memory(), variables);
                collect_pointer_offset_bound_variables(
                    &address.written().expect("retained read address").offset,
                    variables,
                );
            }
            KernelTermNode::IntegerAddress { address, .. } => {
                collect_pointer_offset_bound_variables(
                    &address.written().expect("address observation").offset,
                    variables,
                );
            }
            KernelTermNode::IntegerToMachine { operand, .. }
            | KernelTermNode::FloatNegate { operand } => pending.push(operand),
            KernelTermNode::FloatBinary { arguments, .. } => pending.extend(arguments),
            KernelTermNode::Call { arguments, .. } => pending.extend(arguments),
            KernelTermNode::ImportedScalar(input) => {
                collect_bitvector_bound_variables(input.value(), variables);
            }
            KernelTermNode::ThreadHandle(_)
            | KernelTermNode::MachineLiteral(_)
            | KernelTermNode::FloatLiteral { .. } => {}
            KernelTermNode::NativeDescriptor(_)
            | KernelTermNode::ObservedArgument(_)
            | KernelTermNode::CallArgument(_) => {
                if let Some(argument) = root.written_argument() {
                    collect_call_argument_bound_variables(argument, variables);
                }
            }
            KernelTermNode::FloatConvert { .. } => {
                collect_bitvector_bound_variables(
                    &crate::kernel::KernelTermExport::machine(root).expect("machine payload"),
                    variables,
                );
            }
            _ => {
                // A retained native input is its own selected payload.
                let word = root
                    .retained_machine_input()
                    .or_else(|| root.written_machine_input())
                    .expect("machine payload");
                collect_bitvector_bound_variables(word, variables);
            }
        }
    }
}

fn collect_bitvector_bound_variables(term: &OldMachineTerm, variables: &mut BTreeSet<Variable>) {
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_) => {}
        OldMachineTerm::RetainedVariable(_) => {}
        crate::kernel::binary_bitvector32_term!(left, right) => {
            collect_bitvector_bound_variables(left, variables);
            collect_bitvector_bound_variables(right, variables);
        }
        OldMachineTerm::FloatArithmetic(operation) => {
            for operand in operation.written_operands() {
                collect_bitvector_bound_variables(operand, variables);
            }
        }
        crate::kernel::OldMachineTerm::RetainedUnary(unary)
            if unary.parts().0 == crate::kernel::MachineIntegerType::Int32 =>
        {
            let value = unary.written_child();
            collect_bitvector_bound_variables(value, variables);
        }
        OldMachineTerm::BoolCast { value, .. } => {
            collect_stored_condition_bound_variables(value, variables)
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_view_bound_variables(condition.variable_collection_view(), variables);
            collect_bitvector_bound_variables(then_term, variables);
            collect_bitvector_bound_variables(else_term, variables);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            collect_bitvector_bound_variables(start, variables);
            collect_bitvector_bound_variables(end, variables);
            collect_bitvector_bound_variables(initial, variables);
            variables.insert(*accumulator);
            variables.insert(*item);
            collect_bitvector_bound_variables(body, variables);
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                collect_bitvector_bound_variables(argument, variables);
            }
        }
        OldMachineTerm::ClickFunctionApplication { arguments, .. } => {
            collect_call_bound_variables(arguments, variables);
        }
        OldMachineTerm::PureApplicationCount(application) => {
            collect_application_bound_variables(application, variables);
        }
        OldMachineTerm::AlgebraicMatch { scrutinee, arms } => {
            collect_algebraic_bound_variables(scrutinee, variables);
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_bound_variables(binding, variables);
                }
                collect_bitvector_bound_variables(&arm.body, variables);
            }
        }
        OldMachineTerm::MemoryLoad(memory, pointer, _) => {
            // SymbolicMemory states are immutable kernel values; their free
            // variable collector remains the source of truth for state
            // contents, while the pointer can contain nested fold terms.
            collect_memory_bitvector_variables(memory.seen_memory().memory(), variables);
            collect_pointer_offset_bound_variables(&pointer.offset, variables);
        }
        OldMachineTerm::IntegerAddress(pointer, _) => {
            collect_pointer_offset_bound_variables(&pointer.offset, variables);
        }
        OldMachineTerm::IntegerToMachine { value, .. } => {
            collect_integer_bound_variables(value, variables);
        }

        cast_term!(Int64From32, value)
        | OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value,
            ..
        }
        | cast_term!(UInt64From32, value)
        | cast_term!(UInt32From64, value)
        | cast_term!(Int64FromUInt32, value)
        | cast_term!(UInt64FromInt32, value)
        | cast_term!(UInt64FromInt64, value) => collect_bitvector_bound_variables(value, variables),
        OldMachineTerm::RetainedUnary(unary) => {
            let value = unary.written_child();
            collect_bitvector_bound_variables(value, variables)
        }
        crate::kernel::binary_wide_term!(left, right) => {
            collect_bitvector_bound_variables(left, variables);
            collect_bitvector_bound_variables(right, variables);
        }
    }
}

fn collect_algebraic_bound_variables(term: &AlgebraicTerm, variables: &mut BTreeSet<Variable>) {
    match &term.node {
        AlgebraicTermNode::Variable(variable) => {
            // Algebraic variables share the kernel identity namespace with
            // scalar variables and binders. Freshness must reserve them too.
            variables.insert(*variable);
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let read =
                AlgebraicTermNode::written_memory_read(memory, pointer, &term.algebraic_type);
            let (point, pointer, _) = read.written_read_parts();
            collect_memory_bitvector_variables(point.seen_memory().memory(), variables);
            collect_pointer_offset_bound_variables(&pointer.offset, variables);
        }
        AlgebraicTermNode::Constructor { fields, .. } => {
            for field in fields {
                collect_algebraic_value_bound_variables(field, variables);
            }
        }
        AlgebraicTermNode::Match { scrutinee, arms } => {
            collect_algebraic_bound_variables(scrutinee, variables);
            for arm in arms {
                for binding in &arm.bindings {
                    collect_algebraic_value_bound_variables(binding, variables);
                }
                collect_algebraic_bound_variables(&arm.body, variables);
            }
        }
        AlgebraicTermNode::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                match argument {
                    PureFunctionArgument::SharedMachine(value) => {
                        collect_machine_bound_variables(value.operand_view(), variables);
                    }
                    PureFunctionArgument::Value(value) => {
                        collect_program_value_bound_variables(value, variables)
                    }
                    PureFunctionArgument::Algebraic(term) => {
                        collect_algebraic_bound_variables(term, variables)
                    }
                    PureFunctionArgument::Integer(_) => {}
                    // The array's point binds nothing: it names a place.
                    PureFunctionArgument::ArrayRef { pointer, .. } => {
                        collect_program_value_bound_variables(pointer, variables);
                    }
                }
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_view_bound_variables(condition.variable_collection_view(), variables);
            collect_algebraic_bound_variables(then_term, variables);
            collect_algebraic_bound_variables(else_term, variables);
        }
    }
}

fn collect_condition_view_bound_variables(
    view: BooleanOperandView<'_>,
    variables: &mut BTreeSet<Variable>,
) {
    use super::variable_collection::{ConditionInput, visit_checked_condition_inputs};
    visit_checked_condition_inputs(view, |input| match input {
        ConditionInput::Variable(_) => {}
        ConditionInput::IntegerOperands(operands) => {
            for operand in operands {
                collect_shared_integer_bound_variables(operand, variables);
            }
        }
        ConditionInput::MachineOperands(operands) => {
            for operand in operands {
                collect_machine_bound_variables(operand, variables);
            }
        }
        ConditionInput::PointerEquality(root) => collect_shared_bound_variables(root, variables),
        ConditionInput::FloatOperand(value) => collect_bitvector_bound_variables(value, variables),
        ConditionInput::AlgebraicOperand(value) => value.for_each_machine_operand(|operand| {
            collect_machine_bound_variables(operand, variables)
        }),
        ConditionInput::Argument(argument) => {
            collect_call_argument_bound_variables(argument, variables)
        }
    });
}

fn collect_pointer_offset_bound_variables(
    offset: &AddressOffset,
    variables: &mut BTreeSet<Variable>,
) {
    offset.for_each_scaled_operand(|value| {
        collect_machine_bound_variables(value.operand_view(), variables);
    });
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_word<'a>(
    word: &StoredMachineTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> StoredMachineTerm {
    BitvectorSubstitution::from_operand(from, to.into()).stored_word(word)
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_term<'a>(
    term: &Term,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> Term {
    BitvectorSubstitution::from_operand(from, to.into()).term(term)
}

impl BitvectorSubstitution<'_> {
    fn algebraic_field(
        &self,
        term: &crate::kernel::StoredAlgebraicTerm,
    ) -> crate::kernel::StoredAlgebraicTerm {
        let rewritten = AlgebraicTerm {
            algebraic_type: term.old_form().algebraic_type.clone(),
            node: match &term.old_form().node {
                AlgebraicTermNode::Variable(variable) => AlgebraicTermNode::Variable(*variable),
                AlgebraicTermNode::MemoryLoad { point, pointer } if point.is_entry_read() => {
                    AlgebraicTermNode::MemoryLoad {
                        point: point.clone(),
                        pointer: Box::new(self.pointer(pointer)),
                    }
                }
                AlgebraicTermNode::MemoryLoad {
                    point: memory,
                    pointer,
                } => self.algebraic_read(memory, pointer, &term.old_form().algebraic_type),
                AlgebraicTermNode::Constructor { variant, fields } => {
                    AlgebraicTermNode::Constructor {
                        variant: variant.clone(),
                        fields: fields
                            .iter()
                            .map(|field| walk_algebraic_value(field, self))
                            .collect(),
                    }
                }
                AlgebraicTermNode::Match { scrutinee, arms } => AlgebraicTermNode::Match {
                    scrutinee: Box::new(self.algebraic_term(scrutinee)),
                    arms: arms
                        .iter()
                        .map(|arm| AlgebraicResultMatchArm {
                            binding_names: arm.binding_names.clone(),
                            variant: arm.variant.clone(),
                            bindings: arm
                                .bindings
                                .iter()
                                .map(|binding| walk_algebraic_value(binding, self))
                                .collect(),
                            body: self.algebraic_term(&arm.body),
                        })
                        .collect(),
                },
                AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
                    AlgebraicTermNode::PureFunctionApplication {
                        name: name.clone(),
                        arguments: arguments
                            .iter()
                            .map(|argument| walk_pure_function_argument(argument, self))
                            .collect(),
                    }
                }
                AlgebraicTermNode::If {
                    condition,
                    then_term,
                    else_term,
                } => AlgebraicTermNode::If {
                    condition: self.stored_condition(condition),
                    then_term: Box::new(self.algebraic_term(then_term)),
                    else_term: Box::new(self.algebraic_term(else_term)),
                },
            },
        };
        // Keep the original term, with its shared root, when nothing in
        // it named `from`.
        if rewritten == *term.old_form() {
            term.clone()
        } else if term.root().is_some() {
            // A shared term stays shared, as lowering it would make it.
            let root = crate::kernel::KernelTermImport::default().algebraic(&rewritten);
            crate::kernel::StoredAlgebraicTerm::from_root(root).unwrap_or_else(|| rewritten.into())
        } else {
            rewritten.into()
        }
    }
}

fn substitute_bitvector_variable_in_integer<'r>(
    term: &IntegerTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> IntegerTerm {
    if BUDGETED_WALK.with(|walk| walk.get() == Some(true)) {
        return term.clone();
    }
    match substitute_bitvector_variable_in_integer_checked(term, from, to) {
        Ok(result) => result,
        Err(error) => refused_substitution(error, term.clone()),
    }
}

fn substitute_bitvector_variable_in_integer_checked<'r>(
    term: &IntegerTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    substitute_bitvector_variable_in_integer_checked_with_mode(term, from, to, false)
}

fn substitute_bitvector_variable_in_integer_checked_with_registered_loads(
    term: &IntegerTerm,
    from: Variable,
    to: &OldMachineTerm,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    substitute_bitvector_variable_in_integer_checked_with_mode(term, from, to, true)
}

fn substitute_bitvector_variable_in_integer_checked_with_mode<'r>(
    term: &IntegerTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
    resolve_registered_loads: bool,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    let source = OldMachineTerm::var(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to.into());
    if resolve_registered_loads {
        rewrite.enable_registered_load_resolution();
    }
    let result = match rewrite.term(&Term::Integer(term.clone().into())) {
        Term::Integer(result) => result,
        _ => unreachable!(),
    };
    integer_substitution_refusal(rewrite.refusal())?;
    Ok(result.into_native_compat())
}

pub(in crate::kernel) fn collect_integer_bound_variables(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    let mut seen = BTreeSet::new();
    collect_integer_bound_variables_seen(term, variables, &mut seen);
}

fn collect_integer_bound_variables_seen(
    term: &IntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut BTreeSet<u64>,
) {
    match term {
        IntegerTerm::Constant(_) | IntegerTerm::Machine(_) => {}
        IntegerTerm::PureFunctionApplication(application) => {
            for argument in application.arguments() {
                if let PureFunctionArgument::Integer(value) = argument
                    && seen.insert(value.id())
                {
                    collect_shared_integer_bound_variables_seen(value, variables, seen);
                }
            }
        }
        IntegerTerm::Variable(variable) => {
            variables.insert(*variable);
        }
        IntegerTerm::Negate(value) => {
            if seen.insert(value.id()) {
                collect_shared_integer_bound_variables_seen(value, variables, seen);
            }
        }
        crate::kernel::binary_integer_term!(left, right) => {
            if seen.insert(left.id()) {
                collect_shared_integer_bound_variables_seen(left, variables, seen);
            }
            if seen.insert(right.id()) {
                collect_shared_integer_bound_variables_seen(right, variables, seen);
            }
        }
        IntegerTerm::AlgebraicMatch { .. } => {
            // The algebraic scrutinee and arm declarations can carry C or
            // Integer expressions; use the established carrier-aware walker
            // for this shared namespace instead of dropping either side.
            crate::kernel::prelude::collect_integer_variables(term, variables);
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_view_bound_variables(condition.variable_collection_view(), variables);
            if seen.insert(then_term.id()) {
                collect_shared_integer_bound_variables_seen(then_term, variables, seen);
            }
            if seen.insert(else_term.id()) {
                collect_shared_integer_bound_variables_seen(else_term, variables, seen);
            }
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            match index {
                crate::kernel::IntegerRangeFoldIndex::Int32 { start, end }
                | crate::kernel::IntegerRangeFoldIndex::UInt64 { start, end } => {
                    collect_machine_bitvector_variables(start.machine_operand(), variables);
                    collect_machine_bitvector_variables(end.machine_operand(), variables);
                }
                crate::kernel::IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_bound_variables_seen(start, variables, seen);
                    collect_shared_integer_bound_variables_seen(end, variables, seen);
                }
            }
            collect_shared_integer_bound_variables_seen(initial, variables, seen);
            let mut body_variables = BTreeSet::new();
            collect_shared_integer_bound_variables_seen(
                body,
                &mut body_variables,
                &mut BTreeSet::new(),
            );
            body_variables.remove(accumulator);
            body_variables.remove(item);
            variables.extend(body_variables);
        }
    }
}

/// [`collect_integer_bound_variables`] of a shared Integer term, read from
/// its root nodes ([`SharedIntegerTerm::node`]) without building the native
/// term. Each node is visited once.
fn collect_shared_integer_bound_variables(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    let mut seen = BTreeSet::from([term.id()]);
    collect_shared_integer_bound_variables_seen(term, variables, &mut seen);
}

fn collect_shared_integer_bound_variables_seen(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
    seen: &mut BTreeSet<u64>,
) {
    use crate::kernel::IntegerNode as N;
    match term.node() {
        N::Constant(_) | N::Machine(_) => {}
        N::Variable(variable) => {
            variables.insert(variable);
        }
        N::Application(application) => {
            for argument in application.arguments() {
                if let PureFunctionArgument::Integer(value) = argument
                    && seen.insert(value.id())
                {
                    collect_shared_integer_bound_variables_seen(value, variables, seen);
                }
            }
        }
        N::Negate(value) => {
            if seen.insert(value.id()) {
                collect_shared_integer_bound_variables_seen(&value, variables, seen);
            }
        }
        N::Binary(_, left, right) => {
            for child in [left, right] {
                if seen.insert(child.id()) {
                    collect_shared_integer_bound_variables_seen(&child, variables, seen);
                }
            }
        }
        N::If {
            guard,
            then_term,
            else_term,
        } => {
            let condition = crate::kernel::StoredConditionTerm::from_root(guard.clone())
                .expect("Integer conditional guard");
            collect_condition_view_bound_variables(condition.variable_collection_view(), variables);
            for child in [then_term, else_term] {
                if seen.insert(child.id()) {
                    collect_shared_integer_bound_variables_seen(&child, variables, seen);
                }
            }
        }
        N::Fold(fold) => {
            let parts = fold.integer_parts().expect("Integer fold parts");
            match &parts.index {
                crate::kernel::IntegerRangeFoldIndex::Int32 { start, end }
                | crate::kernel::IntegerRangeFoldIndex::UInt64 { start, end } => {
                    collect_machine_bitvector_variables(start.machine_operand(), variables);
                    collect_machine_bitvector_variables(end.machine_operand(), variables);
                }
                crate::kernel::IntegerRangeFoldIndex::Integer { start, end } => {
                    collect_shared_integer_bound_variables_seen(start, variables, seen);
                    collect_shared_integer_bound_variables_seen(end, variables, seen);
                }
            }
            collect_shared_integer_bound_variables_seen(&parts.initial, variables, seen);
            let mut body_variables = BTreeSet::new();
            collect_shared_integer_bound_variables_seen(
                &parts.body,
                &mut body_variables,
                &mut BTreeSet::new(),
            );
            body_variables.remove(&parts.accumulator);
            body_variables.remove(&parts.item);
            variables.extend(body_variables);
        }
        N::Match(matched) => {
            // The algebraic scrutinee and arm declarations can carry C or
            // Integer expressions: the carrier-aware walker reads this one
            // node's exported parts.
            let (scrutinee, arms) = matched.integer_parts().expect("Integer match parts");
            crate::kernel::prelude::collect_integer_variables(
                &IntegerTerm::AlgebraicMatch { scrutinee, arms },
                variables,
            );
        }
    }
}

/// The proposition fragment accepted by checked mathematical-integer
/// instantiation.  Integer binders are deliberately kept separate from the
/// machine and resource proposition carriers: cloning an unsupported carrier
/// here would make a proof object appear instantiated while leaving an
/// occurrence of the old variable behind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IntegerPureSubstitutionError {
    UnsupportedCarrier,
    UnsupportedSort,
    WorkLimitExceeded,
}

impl std::fmt::Display for IntegerPureSubstitutionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::UnsupportedCarrier => {
                "the proposition mentions a value the substitution cannot carry"
            }
            Self::UnsupportedSort => {
                "the substituted value has a sort the substitution does not support"
            }
            Self::WorkLimitExceeded => "the substitution exceeded its work limit",
        })
    }
}

/// Checked singleton substitution for the pure proposition fragment. One
/// carrier-aware walker owns the entire traversal, including Integer leaves
/// and quantifier scopes. A refused or exhausted walk never returns a partial
/// proposition to either the planner or its certificate checker.
pub(crate) fn substitute_machine_constant_in_pure_proposition(
    proposition: &Proposition,
    from: Variable,
    value: i64,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    use crate::kernel::proof::term_rewrite::{TermRewrite, TypedProgramValueReplacement};

    let mut collector =
        crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::checked();
    collector.collect(proposition);
    if collector.exhausted() {
        return Err(IntegerPureSubstitutionError::WorkLimitExceeded);
    }
    let mut reserved = BTreeSet::new();
    collector.extend_into(&mut reserved);
    reserved.insert(from);
    let c = BTreeMap::from([(
        from,
        TypedProgramValueReplacement::Bitvector(signed_i64_bitvector_constant(value)),
    )]);
    let integer = BTreeMap::new();
    let algebraic = BTreeMap::new();
    let mut walker = TermRewrite::for_typed_variables(&c, &integer, &algebraic);
    walker.reserve_integer_substitution_variables(&reserved);
    walker.enable_registered_load_resolution();
    let result = substitute_pure_proposition_with_walker(proposition, from, false, &mut walker);
    integer_substitution_refusal(walker.refusal())?;
    result
}

/// Capture-avoiding substitution for the complete pure Integer proposition
/// fragment. Validation collects the source once, and replacement uses one
/// carrier-aware walker. Its scoped Integer map gives nested binders lexical
/// scope without cloning a complete suffix environment for every binder.
pub(crate) fn substitute_integer_variable_in_pure_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &IntegerTerm,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    let mut reserved = BTreeSet::new();
    let mut collector =
        crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector::checked();
    // Traverse the replacement once, then charge only the shallow root copy
    // at each occurrence. Shared descendants are not copied by substitution.
    // `validate_integer_pure_term` uses the checked carrier collector, so the
    // replacement's selected registered-load pointers are included in this
    // one setup traversal without scanning their states.
    validate_integer_pure_term(to, &mut collector)?;
    validate_integer_pure_proposition(proposition, &mut reserved, &mut collector)?;
    if collector.exhausted() {
        return Err(IntegerPureSubstitutionError::WorkLimitExceeded);
    }
    collector.extend_into(&mut reserved);
    reserved.insert(from);
    // The general proposition walker intentionally stops at binder-bearing
    // propositions.  Keep one checked walker for all atomic leaves instead
    // of rebuilding its replacement summary and fresh allocator per leaf.
    // The lexical Integer scope is pushed and popped by the recursive
    // proposition traversal below.
    let renamings = BTreeMap::new();
    let mut walker = crate::kernel::proof::term_rewrite::TermRewrite::for_integer_variables(
        from, to, false, &renamings,
    );
    // A symbolic C load is represented by a registered load variable.  The
    // selected pointer is part of the source expression for this checked
    // witness substitution, so let the shared walker remint that load at the
    // rewritten cell while retaining its original state.
    walker.enable_registered_load_resolution();
    walker.reserve_integer_substitution_variables(&reserved);
    let result = substitute_pure_proposition_with_walker(proposition, from, false, &mut walker);
    integer_substitution_refusal(walker.refusal())?;
    result
}

#[cfg(test)]
#[test]
fn checked_integer_substitution_rewrites_retained_comparison_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(87654001);
    let left = KernelTerm::variable(KernelType::Integer, variable);
    let right = KernelTerm::integer_literal(87654002.into());
    let root =
        KernelTerm::integer_comparison(IntegerComparisonOperator::LessEqual, [left, right.clone()])
            .unwrap();
    let proposition =
        Proposition::condition_is(StoredConditionTerm::from_root(root.clone()).unwrap(), false);
    let replacement = IntegerTerm::constant_i64(87654003);
    let exports = KernelTermExport::integer_export_count();
    let result =
        substitute_integer_variable_in_pure_proposition(&proposition, variable, &replacement)
            .unwrap();
    let Proposition::ConditionIs(condition, false) = result else {
        panic!("comparison and truth polarity must survive substitution");
    };
    let expected = KernelTerm::integer_comparison(
        IntegerComparisonOperator::LessEqual,
        [KernelTerm::integer_literal(87654003.into()), right],
    )
    .unwrap();
    assert_eq!(condition.root(), Some(&expected));
    assert_eq!(KernelTermExport::integer_export_count(), exports);
    assert!(!root.has_cached_native_argument());
}

#[cfg(test)]
#[test]
fn checked_integer_substitution_keeps_the_polarity_of_a_negated_comparison() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Variable(87654004);
    let replacement = IntegerTerm::Variable(Variable(87654005));
    let comparison = |value| {
        crate::kernel::IntegerComparisonOperator::LessThan
            .condition(value, IntegerTerm::constant_i64(7))
    };
    let stored = comparison(IntegerTerm::Variable(from)).negated();
    for truth in [false, true] {
        let input = Proposition::condition_is(stored.clone(), truth);
        let result =
            substitute_integer_variable_in_pure_proposition(&input, from, &replacement).unwrap();
        assert_eq!(
            result,
            Proposition::condition_is(comparison(replacement.clone()), !truth)
        );
    }
}

fn integer_substitution_refusal(
    refusal: Option<crate::kernel::proof::term_rewrite::RewriteRefusal>,
) -> Result<(), IntegerPureSubstitutionError> {
    use crate::kernel::proof::term_rewrite::RewriteRefusal;
    match refusal {
        None => Ok(()),
        Some(RewriteRefusal::WorkExhausted) => Err(IntegerPureSubstitutionError::WorkLimitExceeded),
        Some(RewriteRefusal::UnsupportedScope) => {
            Err(IntegerPureSubstitutionError::UnsupportedCarrier)
        }
    }
}

fn integer_work(units: usize) -> Result<(), IntegerPureSubstitutionError> {
    if crate::instrumentation::deadline_exceeded_with_work(units) {
        Err(IntegerPureSubstitutionError::WorkLimitExceeded)
    } else {
        Ok(())
    }
}

fn validate_integer_pure_proposition(
    proposition: &Proposition,
    variables: &mut BTreeSet<Variable>,
    collector: &mut crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector,
) -> Result<(), IntegerPureSubstitutionError> {
    integer_work(1)?;
    match proposition {
        Proposition::Equal(left, right)
            if integer_atomic_term_supported(left) && integer_atomic_term_supported(right) =>
        {
            validate_integer_atomic_proposition(proposition, collector)
        }
        Proposition::SequenceMembership { .. } | Proposition::ConditionIs(..) => {
            validate_integer_atomic_proposition(proposition, collector)
        }
        Proposition::MemoryReadDefined { .. } | Proposition::MemoryLoadable { .. } => {
            // A symbolic array read contributes this obligation to the
            // existential body.  It is a supported C carrier as long as its
            // pointer and byte-count expressions are rewritten by the same
            // checked walker; the memory state remains opaque.
            integer_work(1)?;
            collector.collect(proposition);
            if collector.exhausted() {
                return Err(IntegerPureSubstitutionError::WorkLimitExceeded);
            }
            Ok(())
        }
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            validate_integer_pure_proposition(left, variables, collector)?;
            validate_integer_pure_proposition(right, variables, collector)
        }
        Proposition::Not(body) => validate_integer_pure_proposition(body, variables, collector),
        Proposition::ForAll {
            var, sort, body, ..
        } => {
            if !matches!(
                sort,
                Sort::Integer
                    | Sort::Algebraic(_)
                    | Sort::ProgramInt32
                    | Sort::ProgramInt64
                    | Sort::ProgramInteger(_)
                    | Sort::ProgramPointer(_)
                    | Sort::ProgramObjectPointer(_, _)
            ) {
                return Err(IntegerPureSubstitutionError::UnsupportedSort);
            }
            variables.insert(**var);
            validate_integer_pure_proposition(body, variables, collector)
        }
        Proposition::Exists {
            var, sort, body, ..
        } => {
            if !matches!(
                sort,
                Sort::Integer
                    | Sort::Algebraic(_)
                    | Sort::ProgramInt32
                    | Sort::ProgramInt64
                    | Sort::ProgramInteger(_)
                    | Sort::ProgramPointer(_)
                    | Sort::ProgramObjectPointer(_, _)
            ) {
                return Err(IntegerPureSubstitutionError::UnsupportedSort);
            }
            variables.insert(**var);
            validate_integer_pure_proposition(body, variables, collector)
        }
        _ => Err(IntegerPureSubstitutionError::UnsupportedCarrier),
    }
}

fn validate_integer_pure_term(
    term: &IntegerTerm,
    collector: &mut crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector,
) -> Result<(), IntegerPureSubstitutionError> {
    validate_integer_atomic_proposition(
        &Proposition::Equal(
            Term::Integer(term.clone().into()),
            Term::Integer(IntegerTerm::constant_i64(0).into()),
        ),
        collector,
    )
}

fn validate_integer_atomic_proposition(
    proposition: &Proposition,
    collector: &mut crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector,
) -> Result<(), IntegerPureSubstitutionError> {
    rewrite_integer_atomic_proposition(
        proposition,
        Variable(0),
        &IntegerTerm::constant_i64(0),
        true,
        &BTreeMap::new(),
    )?;
    collector.collect(proposition);
    if collector.exhausted() {
        return Err(IntegerPureSubstitutionError::WorkLimitExceeded);
    }
    Ok(())
}

fn rewrite_integer_atomic_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &IntegerTerm,
    shadowed: bool,
    renamings: &BTreeMap<Variable, Variable>,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    integer_work(1)?;
    let mut walker = crate::kernel::proof::term_rewrite::TermRewrite::for_integer_variables(
        from, to, shadowed, renamings,
    );
    let result = walker.proposition(proposition);
    integer_substitution_refusal(walker.refusal())?;
    integer_work(0)?;
    Ok(result)
}

fn rewrite_integer_atomic_proposition_with_walker(
    proposition: &Proposition,
    walker: &mut crate::kernel::proof::term_rewrite::TermRewrite<'_>,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    integer_work(1)?;
    let result = walker.proposition(proposition);
    integer_substitution_refusal(walker.refusal())?;
    integer_work(0)?;
    Ok(result)
}

enum IntegerPropositionRewriteTask<'a> {
    Visit {
        proposition: &'a Proposition,
        shadowed: bool,
    },
    FinishUnary,
    FinishBinary(PropositionBinaryOperator),
    FinishQuantifier {
        exists: bool,
        name: Option<String>,
        sort: Sort,
        binder: QuantifierBinder,
        scope: IntegerPropositionScope,
    },
}

enum PropositionBinaryOperator {
    And,
    Or,
    Implies,
}

enum IntegerPropositionScope {
    Integer(crate::kernel::proof::term_rewrite::IntegerSubstitutionScope),
    Program(crate::kernel::proof::term_rewrite::ProgramValueSubstitutionScope),
    Algebraic(crate::kernel::proof::term_rewrite::AlgebraicSubstitutionScope),
}

/// Iterative proposition traversal for checked pure substitution.  The
/// caller supplies one walker for the whole proposition. In particular, the
/// replacement's carrier summary, DAG cache, fresh allocator, and work state
/// are shared across sibling atomic propositions. An explicit task stack is
/// used here because nested quantifiers can make the recursive equivalent
/// exhaust the Rust test thread's stack even at modest source depth.
fn substitute_pure_proposition_with_walker(
    proposition: &Proposition,
    from: Variable,
    shadowed: bool,
    walker: &mut crate::kernel::proof::term_rewrite::TermRewrite<'_>,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    let mut tasks = vec![IntegerPropositionRewriteTask::Visit {
        proposition,
        shadowed,
    }];
    let mut rewritten = Vec::new();

    while let Some(task) = tasks.pop() {
        match task {
            IntegerPropositionRewriteTask::Visit {
                proposition,
                shadowed,
            } => {
                integer_work(1)?;
                match proposition {
                    Proposition::Predicate { name, arguments } => {
                        let mut result = Vec::with_capacity(arguments.len());
                        for argument in arguments {
                            integer_work(1)?;
                            if !integer_atomic_term_supported(argument) {
                                return Err(IntegerPureSubstitutionError::UnsupportedCarrier);
                            }
                            let value = walker.term(argument);
                            integer_substitution_refusal(walker.refusal())?;
                            result.push(value);
                        }
                        rewritten.push(Proposition::Predicate {
                            name: name.clone(),
                            arguments: result,
                        });
                    }
                    Proposition::Equal(left, right)
                        if integer_atomic_term_supported(left)
                            && integer_atomic_term_supported(right) =>
                    {
                        rewritten.push(rewrite_integer_atomic_proposition_with_walker(
                            proposition,
                            walker,
                        )?);
                    }
                    Proposition::SequenceMembership { .. } | Proposition::ConditionIs(..) => {
                        rewritten.push(rewrite_integer_atomic_proposition_with_walker(
                            proposition,
                            walker,
                        )?);
                    }
                    Proposition::MemoryReadDefined { .. } | Proposition::MemoryLoadable { .. } => {
                        rewritten.push(rewrite_integer_memory_loadable_with_walker(
                            proposition,
                            walker,
                        )?);
                    }
                    Proposition::And(left, right) => {
                        tasks.push(IntegerPropositionRewriteTask::FinishBinary(
                            PropositionBinaryOperator::And,
                        ));
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: right,
                            shadowed,
                        });
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: left,
                            shadowed,
                        });
                    }
                    Proposition::Or(left, right) => {
                        tasks.push(IntegerPropositionRewriteTask::FinishBinary(
                            PropositionBinaryOperator::Or,
                        ));
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: right,
                            shadowed,
                        });
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: left,
                            shadowed,
                        });
                    }
                    Proposition::Implies(left, right) => {
                        tasks.push(IntegerPropositionRewriteTask::FinishBinary(
                            PropositionBinaryOperator::Implies,
                        ));
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: right,
                            shadowed,
                        });
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: left,
                            shadowed,
                        });
                    }
                    Proposition::Not(body) => {
                        tasks.push(IntegerPropositionRewriteTask::FinishUnary);
                        tasks.push(IntegerPropositionRewriteTask::Visit {
                            proposition: body,
                            shadowed,
                        });
                    }
                    Proposition::ForAll {
                        var,
                        sort,
                        body,
                        name,
                    } => {
                        queue_integer_quantifier_rewrite(
                            false,
                            name.as_str(),
                            *var,
                            sort,
                            body,
                            from,
                            shadowed,
                            walker,
                            &mut tasks,
                        )?;
                    }
                    Proposition::Exists {
                        name,
                        var,
                        sort,
                        body,
                    } => {
                        queue_integer_quantifier_rewrite(
                            true,
                            Some(name.as_str()),
                            *var,
                            sort,
                            body,
                            from,
                            shadowed,
                            walker,
                            &mut tasks,
                        )?;
                    }
                    _ => return Err(IntegerPureSubstitutionError::UnsupportedCarrier),
                }
            }
            IntegerPropositionRewriteTask::FinishUnary => {
                let body = rewritten.pop().expect("unary rewrite result");
                rewritten.push(Proposition::Not(Box::new(body)));
            }
            IntegerPropositionRewriteTask::FinishBinary(operator) => {
                let right = rewritten.pop().expect("binary right rewrite result");
                let left = rewritten.pop().expect("binary left rewrite result");
                let proposition = match operator {
                    PropositionBinaryOperator::And => Proposition::And,
                    PropositionBinaryOperator::Or => Proposition::Or,
                    PropositionBinaryOperator::Implies => Proposition::Implies,
                };
                rewritten.push(proposition(Box::new(left), Box::new(right)));
            }
            IntegerPropositionRewriteTask::FinishQuantifier {
                exists,
                name,
                sort,
                binder,
                scope,
            } => {
                match scope {
                    IntegerPropositionScope::Integer(scope) => {
                        walker.pop_integer_substitution_scope(scope);
                    }
                    IntegerPropositionScope::Program(scope) => {
                        walker.pop_program_substitution_scope(scope);
                    }
                    IntegerPropositionScope::Algebraic(scope) => {
                        walker.pop_algebraic_substitution_scope(scope);
                    }
                }
                let body = rewritten.pop().expect("quantifier rewrite result");
                if exists {
                    rewritten.push(Proposition::Exists {
                        name: name.unwrap_or_default(),
                        var: binder,
                        sort,
                        body: Box::new(body),
                    });
                } else {
                    rewritten.push(Proposition::ForAll {
                        var: binder,
                        sort,
                        body: Box::new(body),
                        name: BinderName::written(name.as_deref().unwrap_or_default()),
                    });
                }
            }
        }
    }

    Ok(rewritten.pop().expect("proposition rewrite result"))
}

#[allow(clippy::too_many_arguments)]
fn queue_integer_quantifier_rewrite<'a>(
    exists: bool,
    name: Option<&str>,
    binder: QuantifierBinder,
    sort: &Sort,
    body: &'a Proposition,
    from: Variable,
    shadowed: bool,
    walker: &mut crate::kernel::proof::term_rewrite::TermRewrite<'_>,
    tasks: &mut Vec<IntegerPropositionRewriteTask<'a>>,
) -> Result<(), IntegerPureSubstitutionError> {
    let is_integer = *sort == Sort::Integer;
    let is_algebraic = matches!(sort, Sort::Algebraic(_));
    let is_c = matches!(
        sort,
        Sort::ProgramInt32
            | Sort::ProgramInt64
            | Sort::ProgramInteger(_)
            | Sort::ProgramPointer(_)
            | Sort::ProgramObjectPointer(_, _)
    );
    if !is_integer && !is_c && !is_algebraic {
        return Err(IntegerPureSubstitutionError::UnsupportedSort);
    }

    // A quantifier's binder is a `Bound` variable, and a replacement
    // mentions only taller quantifiers' variables, so it never captures the
    // binder: the binder is kept.
    let var = *binder;
    debug_assert!(
        !(if is_integer {
            !shadowed && var != from && walker.replacement_contains_integer_variable(var)
        } else if is_algebraic {
            walker.replacement_contains_algebraic_variable(var)
        } else {
            walker.replacement_contains_program_variable(var)
        }),
        "a substituted term mentions the quantifier it is substituted under"
    );
    if walker.work_exhausted() {
        return Err(IntegerPureSubstitutionError::WorkLimitExceeded);
    }
    let new_var = var;

    let (scope, child_shadowed) = if is_integer {
        (
            IntegerPropositionScope::Integer(walker.push_integer_substitution_scope(
                var,
                new_var,
                shadowed || var == from,
            )),
            shadowed || var == from,
        )
    } else if is_algebraic {
        (
            IntegerPropositionScope::Algebraic(
                walker.push_algebraic_substitution_scope(var, new_var),
            ),
            shadowed,
        )
    } else {
        (
            IntegerPropositionScope::Program(walker.push_program_substitution_scope(var, new_var)),
            shadowed,
        )
    };
    tasks.push(IntegerPropositionRewriteTask::FinishQuantifier {
        exists,
        name: name.map(str::to_owned),
        sort: sort.clone(),
        binder,
        scope,
    });
    tasks.push(IntegerPropositionRewriteTask::Visit {
        proposition: body,
        shadowed: child_shadowed,
    });
    Ok(())
}

fn rewrite_integer_memory_loadable_with_walker(
    proposition: &Proposition,
    walker: &mut crate::kernel::proof::term_rewrite::TermRewrite<'_>,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    if let Proposition::MemoryReadDefined {
        at,
        memory,
        point,
        pointer,
        value_type,
    } = proposition
    {
        integer_work(1)?;
        let term_source_0 @ Term::ProgramValue(_) = walker.term(&Term::ProgramValue(
            ProgramValue::Pointer(Pointer::new(pointer.clone(), ProgramType::VoidPointer)).into(),
        )) else {
            unreachable!("pointer rewrite changed its carrier")
        };
        let (Some(ProgramValue::Pointer(pointer)),) = (term_source_0.program_value_native(),)
        else {
            unreachable!("pointer rewrite changed its carrier")
        };
        integer_substitution_refusal(walker.refusal())?;
        return Ok(Proposition::MemoryReadDefined {
            at: *at,
            memory: memory.clone(),
            point: point.clone(),
            pointer: pointer.address().clone(),
            value_type: *value_type,
        });
    }
    let Proposition::MemoryLoadable {
        memory,
        point,
        base,
        bytes,
        wide,
    } = proposition
    else {
        unreachable!("memory-viewable helper called for another proposition carrier")
    };
    integer_work(1)?;
    let pointer = ProgramValue::Pointer(Pointer::new(base.clone(), ProgramType::VoidPointer));
    let term_source_0 @ Term::ProgramValue(_) = walker.term(&Term::ProgramValue(pointer.into()))
    else {
        unreachable!("pointer rewrite changed its carrier")
    };
    let (Some(ProgramValue::Pointer(pointer)),) = (term_source_0.program_value_native(),) else {
        unreachable!("pointer rewrite changed its carrier")
    };
    if walker.work_exhausted() {
        return Err(IntegerPureSubstitutionError::WorkLimitExceeded);
    }
    let bytes = walker.loadable_byte_count(bytes, *wide);
    integer_substitution_refusal(walker.refusal())?;
    Ok(Proposition::MemoryLoadable {
        // SymbolicMemory states are immutable proof-state identities.  Keep the same
        // handle and rewrite only the selected address/width expressions.
        memory: memory.clone(),
        point: point.clone(),
        base: pointer.address().clone(),
        bytes,
        wide: *wide,
    })
}

fn integer_atomic_term_supported(term: &Term) -> bool {
    matches!(term, Term::Sequence(sequence) if sequence.element_type.is_none_or(crate::kernel::spec::retained_sequence_element_type))
        || matches!(
            term,
            Term::Integer(_)
                | Term::Bitvector32(_)
                | Term::ProgramValue(_)
                | Term::Algebraic(_)
                | Term::Condition(_)
                | Term::PointerOffset(_)
        )
}

fn substitute_integer_pure_term(
    term: &IntegerTerm,
    from: Variable,
    to: &IntegerTerm,
    shadowed: bool,
    renamings: &BTreeMap<Variable, Variable>,
    _replacement_work: usize,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    let Proposition::Equal(Term::Integer(result), _) = rewrite_integer_atomic_proposition(
        &Proposition::Equal(
            Term::Integer(term.clone().into()),
            Term::Integer(IntegerTerm::constant_i64(0).into()),
        ),
        from,
        to,
        shadowed,
        renamings,
    )?
    else {
        unreachable!()
    };
    Ok(result.into_native_compat())
}

/// Instantiate one Integer fold step without expanding the surrounding
/// range. The two binders are substituted through the existing
/// capture-avoiding DAG walker, so a nested fold cannot capture either step
/// value.
pub(in crate::kernel) fn instantiate_integer_range_fold_step(
    body: &IntegerTerm,
    accumulator: Variable,
    accumulator_value: &IntegerTerm,
    item: Variable,
    item_value: &IntegerTerm,
    machine_item: Option<MachineIntegerType>,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    let replacement_work = |term: &IntegerTerm| match term {
        IntegerTerm::Constant(value) => value.bits() as usize + 1,
        _ => 1,
    };
    let mut reserved = BTreeSet::new();
    collect_integer_carrier_variables(body, &mut reserved);
    collect_integer_capture_bitvector_variables(body, &mut reserved);
    collect_integer_carrier_variables(accumulator_value, &mut reserved);
    collect_integer_capture_bitvector_variables(accumulator_value, &mut reserved);
    collect_integer_carrier_variables(item_value, &mut reserved);
    collect_integer_capture_bitvector_variables(item_value, &mut reserved);
    let mut integer_binders = BTreeSet::new();
    let mut bitvector_binders = BTreeSet::new();
    collect_integer_binder_variables(body, &mut integer_binders, &mut bitvector_binders);
    collect_integer_binder_variables(
        accumulator_value,
        &mut integer_binders,
        &mut bitvector_binders,
    );
    collect_integer_binder_variables(item_value, &mut integer_binders, &mut bitvector_binders);
    reserved.extend(integer_binders);
    reserved.extend(bitvector_binders);
    reserved.insert(accumulator);
    reserved.insert(item);
    let mut generator = KernelVariableGenerator::fresh_for(0, reserved);
    let temporary = generator.next();
    let temporary_item = generator.next();
    let with_temporary = substitute_integer_pure_term(
        body,
        accumulator,
        &IntegerTerm::Variable(temporary),
        false,
        &BTreeMap::new(),
        1,
    )?;
    // Keep the two carriers separate.  An Int32 fold binds a machine
    // variable, while an Integer fold binds an Integer variable.  In
    // particular, substituting the Integer spelling of an Int32 binder would
    // leave the machine occurrence untouched (and trying both substitutions
    // would rewrite an unrelated Integer variable with the same identity).
    let with_item = if machine_item.is_some() {
        substitute_bitvector_variable_in_integer_checked_with_registered_loads(
            &with_temporary,
            item,
            &OldMachineTerm::var(temporary_item),
        )?
    } else {
        substitute_integer_pure_term(
            &with_temporary,
            item,
            &IntegerTerm::Variable(temporary_item),
            false,
            &BTreeMap::new(),
            1,
        )?
    };
    // Rewrite the item in the step body before inserting the previous fold.
    // A machine rewrite can simplify conditionals when rebuilding a term.
    // The fold law must retain the exact prefix term, even when its body
    // contains a conditional that the item rewrite could simplify.
    let with_last_item = if let Some(item_type) = machine_item {
        let Some(operand) = integer_item_operand(item_value, item_type) else {
            return Err(IntegerPureSubstitutionError::UnsupportedCarrier);
        };
        let source = OldMachineTerm::var(temporary_item);
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
            &source,
            operand.operand_view(),
        );
        rewrite.enable_registered_load_resolution();
        let result = rewrite.integer(&with_item);
        integer_substitution_refusal(rewrite.refusal())?;
        result
    } else {
        substitute_integer_pure_term(
            &with_item,
            temporary_item,
            item_value,
            false,
            &BTreeMap::new(),
            replacement_work(item_value),
        )?
    };
    substitute_integer_pure_term(
        &with_last_item,
        temporary,
        accumulator_value,
        false,
        &BTreeMap::new(),
        replacement_work(accumulator_value),
    )
}

/// The machine term of type `item_type` an item value denotes: the term a
/// machine observation observes, or a constant in the type's range.
fn integer_item_operand(
    value: &IntegerTerm,
    item_type: MachineIntegerType,
) -> Option<SharedMachineIntegerTerm> {
    match (value, item_type) {
        (IntegerTerm::Machine(machine), _) if machine.ty() == item_type => Some(machine.clone()),
        (IntegerTerm::Constant(value), MachineIntegerType::Int32) => value
            .to_i64()
            .filter(|value| (i64::from(i32::MIN)..=i64::from(i32::MAX)).contains(value))
            .map(|value| {
                SharedMachineIntegerTerm::intern(
                    item_type,
                    OldMachineTerm::constant(value as i32 as u32),
                )
            }),
        (IntegerTerm::Constant(value), MachineIntegerType::UInt64) => value.to_u64().map(|value| {
            SharedMachineIntegerTerm::intern(item_type, OldMachineTerm::uint64_constant(value))
        }),
        _ => None,
    }
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_algebraic_term<'a>(
    term: &AlgebraicTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> AlgebraicTerm {
    BitvectorSubstitution::from_operand(from, to.into()).algebraic_term(term)
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_program_expression<'r>(
    expression: &ProgramExpression,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> ProgramExpression {
    let to = to.into();
    match expression {
        ProgramExpression::StringLiteral(_) => expression.clone(),
        ProgramExpression::Value(value) => ProgramExpression::value(
            BitvectorSubstitution::from_operand(from, to).stored_program_value(value.value()),
        ),
        ProgramExpression::Variable(name) => ProgramExpression::Variable(name.clone()),
        ProgramExpression::FunctionAddress(name) => {
            ProgramExpression::FunctionAddress(name.clone())
        }
        ProgramExpression::StepResult { .. } => expression.clone(),
        ProgramExpression::Cast {
            expression,
            target_type,
            integer_mode,
            pointee_struct,
            pointee_struct_size,
            pointee_volatile,
            pointee_constant,
            explicit_qualification,
        } => ProgramExpression::Cast {
            expression: Box::new(substitute_bitvector_variable_in_program_expression(
                expression, from, to,
            )),
            target_type: *target_type,
            integer_mode: *integer_mode,
            pointee_struct: pointee_struct.clone(),
            pointee_struct_size: *pointee_struct_size,
            pointee_volatile: *pointee_volatile,
            pointee_constant: *pointee_constant,
            explicit_qualification: *explicit_qualification,
        },
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => ProgramExpression::Ternary {
            condition: Box::new(substitute_bitvector_variable_in_program_expression(
                condition, from, to,
            )),
            then_branch: Box::new(substitute_bitvector_variable_in_program_expression(
                then_branch,
                from,
                to,
            )),
            else_branch: Box::new(substitute_bitvector_variable_in_program_expression(
                else_branch,
                from,
                to,
            )),
        },
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => ProgramExpression::FloatClassification {
            expression: Box::new(substitute_bitvector_variable_in_program_expression(
                expression, from, to,
            )),
            classification: *classification,
        },
        ProgramExpression::Negate(expression) => ProgramExpression::Negate(Box::new(
            substitute_bitvector_variable_in_program_expression(expression, from, to),
        )),
        ProgramExpression::FloatNegate(expression) => ProgramExpression::FloatNegate(Box::new(
            substitute_bitvector_variable_in_program_expression(expression, from, to),
        )),
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => ProgramExpression::EnumConstruct {
            enum_type: *enum_type,
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|field| substitute_bitvector_variable_in_program_expression(field, from, to))
                .collect(),
        },
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => ProgramExpression::EnumField {
            value: Box::new(substitute_bitvector_variable_in_program_expression(
                value, from, to,
            )),
            variant: variant.clone(),
            index: *index,
        },
        ProgramExpression::EnumIs { value, variant } => ProgramExpression::EnumIs {
            value: Box::new(substitute_bitvector_variable_in_program_expression(
                value, from, to,
            )),
            variant: variant.clone(),
        },
        ProgramExpression::SliceLength(slice) => ProgramExpression::SliceLength(Box::new(
            substitute_bitvector_variable_in_program_expression(slice, from, to),
        )),
        ProgramExpression::SliceData(slice) => ProgramExpression::SliceData(Box::new(
            substitute_bitvector_variable_in_program_expression(slice, from, to),
        )),
        ProgramExpression::SliceFromRawParts { data, count } => {
            ProgramExpression::SliceFromRawParts {
                data: Box::new(substitute_bitvector_variable_in_program_expression(
                    data, from, to,
                )),
                count: Box::new(substitute_bitvector_variable_in_program_expression(
                    count, from, to,
                )),
            }
        }
        ProgramExpression::AddressOf(body) => ProgramExpression::AddressOf(Box::new(
            substitute_bitvector_variable_in_program_expression(body, from, to),
        )),
        ProgramExpression::CheckedObjectAddress(body) => {
            ProgramExpression::CheckedObjectAddress(Box::new(
                substitute_bitvector_variable_in_program_expression(body, from, to),
            ))
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(substitute_bitvector_variable_in_program_expression(
                    pointer, from, to,
                )),
                bytes: *bytes,
            }
        }
        ProgramExpression::Subobject { pointer, width } => ProgramExpression::Subobject {
            pointer: Box::new(substitute_bitvector_variable_in_program_expression(
                pointer, from, to,
            )),
            width: *width,
        },
        ProgramExpression::Not(body) => ProgramExpression::Not(Box::new(
            substitute_bitvector_variable_in_program_expression(body, from, to),
        )),
        ProgramExpression::Load(body) => ProgramExpression::Load(Box::new(
            substitute_bitvector_variable_in_program_expression(body, from, to),
        )),
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
            access_class,
            source,
        } => ProgramExpression::TypedLoad {
            pointer: Box::new(substitute_bitvector_variable_in_program_expression(
                pointer, from, to,
            )),
            value_type: *value_type,
            volatile: *volatile,
            pointee_constant: *pointee_constant,
            access_class: access_class.clone(),
            source: source.clone(),
        },
        ProgramExpression::LessThan(left, right) => ProgramExpression::LessThan(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::LessEqual(left, right) => ProgramExpression::LessEqual(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::GreaterThan(left, right) => ProgramExpression::GreaterThan(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::GreaterEqual(left, right) => ProgramExpression::GreaterEqual(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Equal(left, right) => ProgramExpression::Equal(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::NotEqual(left, right) => ProgramExpression::NotEqual(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::And(left, right) => ProgramExpression::And(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Or(left, right) => ProgramExpression::Or(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Add(left, right) => ProgramExpression::Add(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Subtract(left, right) => ProgramExpression::Subtract(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Multiply(left, right) => ProgramExpression::Multiply(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Divide(left, right) => ProgramExpression::Divide(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::Remainder(left, right) => ProgramExpression::Remainder(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::ShiftLeft(left, right) => ProgramExpression::ShiftLeft(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::RustShiftLeft(left, right) => ProgramExpression::RustShiftLeft(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::ShiftRight(left, right) => ProgramExpression::ShiftRight(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::RustShiftRight(left, right) => ProgramExpression::RustShiftRight(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::BitwiseAnd(left, right) => ProgramExpression::BitwiseAnd(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::BitwiseOr(left, right) => ProgramExpression::BitwiseOr(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::BitwiseXor(left, right) => ProgramExpression::BitwiseXor(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
        ProgramExpression::BitwiseNot(expression) => ProgramExpression::BitwiseNot(Box::new(
            substitute_bitvector_variable_in_program_expression(expression, from, to),
        )),
        ProgramExpression::Index(left, right) => ProgramExpression::Index(
            Box::new(substitute_bitvector_variable_in_program_expression(
                left, from, to,
            )),
            Box::new(substitute_bitvector_variable_in_program_expression(
                right, from, to,
            )),
        ),
    }
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_spec_expression<'a>(
    expression: &SpecExpression,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> SpecExpression {
    let source = OldMachineTerm::var(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to.into());
    rewrite
        .spec_expression(expression)
        .unwrap_or_else(|error| panic!("spec expression substitution refused: {error}"))
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_spec_proposition<'a>(
    proposition: &SpecProposition,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> SpecProposition {
    let source = OldMachineTerm::var(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to.into());
    rewrite
        .spec_proposition(proposition)
        .unwrap_or_else(|error| panic!("spec proposition substitution refused: {error}"))
}

fn substitute_bitvector_variable_in_spec_integer<'a>(
    expression: &SpecIntegerExpression,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> SpecIntegerExpression {
    let source = OldMachineTerm::var(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to.into());
    rewrite
        .spec_integer_expression(expression)
        .unwrap_or_else(|error| panic!("spec Integer substitution refused: {error}"))
}

#[cfg(test)]
mod spec_carrier_substitution_binder_tests {
    use super::*;

    fn int32_value(variable: Variable) -> SpecExpression {
        SpecExpression::value(ProgramValue::int32_variable(variable))
    }

    fn fold_body(item: Variable, source: Variable) -> SpecIntegerExpression {
        SpecIntegerExpression::Add(
            Box::new(SpecIntegerExpression::FromMachine(Box::new(int32_value(
                item,
            )))),
            Box::new(SpecIntegerExpression::Term(
                IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                    MachineIntegerType::Int32,
                    OldMachineTerm::var(source),
                ))
                .into(),
            )),
        )
    }

    fn int32_fold(item: Variable, source: Variable) -> SpecExpression {
        SpecExpression::IntegerToMachine {
            value: Box::new(SpecIntegerExpression::RangeFold {
                names: Default::default(),
                index: SpecIntegerRangeFoldIndex::Int32 {
                    start: Box::new(int32_value(source)),
                    end: Box::new(SpecExpression::value(
                        crate::kernel::test_terms::int32_literal_value(8),
                    )),
                },
                initial: Box::new(SpecIntegerExpression::Term(
                    IntegerTerm::constant_i64(0).into(),
                )),
                accumulator: Variable(330),
                item,
                body: Box::new(fold_body(item, source)),
            }),
            destination: MachineIntegerType::Int32,
        }
    }

    #[test]
    fn spec_integer_fold_alpha_renames_an_item_that_would_capture() {
        let source = Variable(310);
        let item = Variable(311);
        let rewritten = substitute_bitvector_variable_in_spec_expression(
            &int32_fold(item, source),
            source,
            &OldMachineTerm::var(item),
        );
        let SpecExpression::IntegerToMachine { value, .. } = rewritten else {
            panic!("the Integer fold was dropped")
        };
        let SpecIntegerExpression::RangeFold {
            index,
            item: renamed_item,
            body,
            ..
        } = *value
        else {
            panic!("the Integer fold was dropped")
        };
        assert_ne!(
            renamed_item, item,
            "the replacement was captured by the item"
        );
        let SpecIntegerRangeFoldIndex::Int32 { start, .. } = index else {
            panic!("the fold index changed carrier")
        };
        assert_eq!(*start, int32_value(item));
        let SpecIntegerExpression::Add(bound_item, substituted_source) = *body else {
            panic!("the fold body changed shape")
        };
        assert_eq!(
            *bound_item,
            SpecIntegerExpression::FromMachine(Box::new(int32_value(renamed_item)))
        );
        let SpecIntegerExpression::Term(substituted_source) = *substituted_source else {
            panic!("the source machine integer was silently dropped")
        };
        let IntegerTerm::Machine(substituted_source) = substituted_source.as_ref() else {
            panic!("the source machine integer was silently dropped")
        };
        assert_eq!(substituted_source.value(), &OldMachineTerm::var(item));
    }

    #[test]
    fn spec_integer_fold_does_not_substitute_through_its_own_item_binder() {
        let source = Variable(320);
        let rewritten = substitute_bitvector_variable_in_spec_expression(
            &int32_fold(source, source),
            source,
            &OldMachineTerm::constant(5),
        );
        let SpecExpression::IntegerToMachine { value, .. } = rewritten else {
            panic!("the Integer fold was dropped")
        };
        let SpecIntegerExpression::RangeFold {
            item, index, body, ..
        } = *value
        else {
            panic!("the Integer fold was dropped")
        };
        assert_eq!(item, source);
        let SpecIntegerRangeFoldIndex::Int32 { start, .. } = index else {
            panic!("the fold index changed carrier")
        };
        assert_eq!(
            *start,
            SpecExpression::value(crate::kernel::test_terms::int32_literal_value(5))
        );
        let SpecIntegerExpression::Add(bound_item, machine_source) = *body else {
            panic!("the fold body changed shape")
        };
        assert_eq!(
            *bound_item,
            SpecIntegerExpression::FromMachine(Box::new(int32_value(source)))
        );
        assert_eq!(
            *machine_source,
            SpecIntegerExpression::Term(
                IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                    MachineIntegerType::Int32,
                    OldMachineTerm::var(source),
                ),)
                .into()
            )
        );
    }

    #[test]
    fn spec_quantifier_alpha_renames_a_binder_that_would_capture() {
        let source = Variable(330);
        let binder = Variable(331);
        let proposition = SpecProposition::ForAllInt32 {
            name: "i".into(),
            variable: binder,
            body: Box::new(SpecProposition::Comparison {
                left: int32_value(source),
                operator: ComparisonOperator::Equal,
                right: int32_value(binder),
            }),
        };
        let rewritten = substitute_bitvector_variable_in_spec_proposition(
            &proposition,
            source,
            &OldMachineTerm::var(binder),
        );
        let SpecProposition::ForAllInt32 { variable, body, .. } = rewritten else {
            panic!("the quantifier was dropped")
        };
        assert_ne!(
            variable, binder,
            "the replacement was captured by the quantifier"
        );
        assert_eq!(
            *body,
            SpecProposition::Comparison {
                left: int32_value(binder),
                operator: ComparisonOperator::Equal,
                right: int32_value(variable),
            }
        );
    }

    #[test]
    fn spec_quantifier_does_not_substitute_through_its_own_binder() {
        let source = Variable(335);
        let proposition = SpecProposition::ForAllInt32 {
            name: "i".into(),
            variable: source,
            body: Box::new(SpecProposition::Comparison {
                left: int32_value(source),
                operator: ComparisonOperator::Equal,
                right: SpecExpression::value(crate::kernel::test_terms::int32_literal_value(8)),
            }),
        };
        let rewritten = substitute_bitvector_variable_in_spec_proposition(
            &proposition,
            source,
            &OldMachineTerm::constant(5),
        );
        assert_eq!(rewritten, proposition);
    }

    #[test]
    fn integer_substitution_refuses_instead_of_returning_the_unrewritten_term() {
        let limits = crate::instrumentation::TacticWorkLimits {
            simple: 0,
            smart: 0,
            control: 0,
        };
        let refused = crate::instrumentation::with_tactic_work_limits(limits, || {
            crate::instrumentation::collect(|| {
                let tactic = crate::instrumentation::TacticEvent {
                    source_tactic_path: None,
                    claim: "integer substitution regression".into(),
                    tactic_index: 0,
                    tactic_name: "integer_substitution_regression".into(),
                    class: "simple".into(),
                    statement_index: 0,
                    source_index: 0,
                };
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticStarted(tactic.clone()),
                );
                let result = std::panic::catch_unwind(|| {
                    substitute_bitvector_variable_in_integer(
                        &IntegerTerm::var(Variable(340)),
                        Variable(340),
                        &OldMachineTerm::constant(1),
                    )
                });
                crate::instrumentation::emit(
                    crate::instrumentation::VerificationEvent::TacticFailed(tactic),
                );
                result
            })
            .0
        });
        assert!(
            refused.is_err(),
            "a failed substitution must not return its input"
        );
    }
}

#[cfg(test)]
mod machine_integer_substitution_tests {
    use super::*;

    #[test]
    fn instantiating_an_exact_read_index_keeps_its_program_point() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let base = Address::symbolic(Variable(38_551));
        let index = Variable(38_552);
        let value = OldMachineTerm::var(Variable(38_553));
        let read = |pointer| {
            crate::kernel::OldMachineTerm::read_named(point.clone(), pointer, LoadKind::Int32)
        };
        let equation = |pointer| {
            Proposition::condition_is(
                StoredConditionTerm::machine_compare(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    read(pointer),
                    value.clone(),
                ),
                true,
            )
        };
        let before = base.with_offset(AddressOffset::scale_int32(OldMachineTerm::var(index), 4));
        let after = base.offset_by_bytes(28);
        let replacement = OldMachineTerm::constant(7);
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let read_root = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            &before,
            LoadKind::Int32,
        )
        .unwrap();
        let address_root = KernelTerm::numeric_address_term(
            MachineIntegerType::UInt64,
            &before,
            AddressObjectClass::new(Some(class.clone())),
        );
        let replacement_root = KernelTermImport::for_exact_field_inputs()
            .machine(MachineIntegerType::Int32, &replacement);
        for warm in [false, true] {
            if warm {
                read_root.machine_read_leaf();
                address_root.machine_conversion_leaf();
            }
            for input in [
                MachineOperandView::Old(&replacement),
                MachineOperandView::Shared(&replacement_root),
            ] {
                let rewrite = |root: &KernelTerm| {
                    let word = StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone()))
                        .unwrap();
                    substitute_bitvector_variable_in_word(&word, index, input)
                };
                let next_read = rewrite(&read_root);
                let (site, pointer, kind) = next_read.operand_view().written_read_parts().unwrap();
                assert_eq!(site.read_version_id(), point.read_version_id());
                assert_eq!(site.seen_memory(), point.seen_memory());
                assert_eq!((pointer, kind), (&after, LoadKind::Int32));
                let next_address = rewrite(&address_root);
                let (pointer, object_class) =
                    next_address.operand_view().integer_address_parts().unwrap();
                assert_eq!(pointer.written().unwrap(), &after);
                assert_eq!(object_class, Some(&class));
            }
            assert_eq!(read_root.has_cached_machine_leaf(), warm);
            assert_eq!(address_root.has_cached_machine_leaf(), warm);
        }
        assert_eq!(
            substitute_bitvector_variable(&read(before.clone()), index, &replacement),
            read(after.clone())
        );
        assert_eq!(
            substitute_bitvector_variable_in_proposition(&equation(before), index, &replacement),
            equation(after)
        );
    }

    #[test]
    fn read_and_address_binders_are_collected_without_exporting_their_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let [accumulator, item] = [38_561, 38_562].map(Variable);
        let index = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::constant(3)),
            initial: Box::new(OldMachineTerm::constant(0)),
            accumulator,
            item,
            body: Box::new(OldMachineTerm::add(
                OldMachineTerm::var(accumulator),
                OldMachineTerm::var(item),
            )),
        };
        let pointer = Address::symbolic(Variable(38_563))
            .with_offset(AddressOffset::scale_int32(index.clone(), 4));
        let read = crate::kernel::OldMachineTerm::read_named(
            point.clone(),
            pointer.clone(),
            LoadKind::Int32,
        );
        let address =
            OldMachineTerm::IntegerAddress(Box::new(pointer.clone()), AddressObjectClass::NONE);
        let read_root = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            &pointer,
            LoadKind::Int32,
        )
        .unwrap();
        let address_root = KernelTerm::numeric_address_term(
            MachineIntegerType::UInt64,
            &pointer,
            AddressObjectClass::NONE,
        );
        for (root, native) in [(&read_root, &read), (&address_root, &address)] {
            let mut expected = BTreeSet::new();
            collect_bitvector_bound_variables(native, &mut expected);
            assert!(expected.is_superset(&BTreeSet::from([accumulator, item])));
            let exports = KernelTermExport::machine_export_count();
            let mut variables = BTreeSet::new();
            collect_shared_bound_variables(root, &mut variables);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_machine_leaf());
            assert_eq!(variables, expected);
        }
    }

    #[test]
    fn float_predicate_substitution_preserves_written_evidence_and_folds_unordered_values() {
        use crate::kernel::{FloatClassification, KernelFloatType, VerificationSession};
        let _session = VerificationSession::enter();
        let variable = Variable(999706);
        for (format, nan, negative_zero) in [
            (
                KernelFloatType::Float32,
                OldMachineTerm::uint32_constant(0xffc01234),
                OldMachineTerm::uint32_constant(0x80000000),
            ),
            (
                KernelFloatType::Float64,
                OldMachineTerm::uint64_constant(0xfff8000000001234),
                OldMachineTerm::uint64_constant(0x8000000000000000),
            ),
        ] {
            let x = OldMachineTerm::var(variable);
            let compare = format.comparison(nan.clone(), x.clone(), ComparisonOperator::LessThan);
            let classify = format.classification(x, FloatClassification::Nan);
            let other = OldMachineTerm::var(Variable(999707));
            let replace = |condition: &StoredConditionTerm, replacement: &OldMachineTerm| {
                BitvectorSubstitution::new(variable, replacement).stored_condition(condition)
            };
            for warm in [false, true] {
                let round_trip = |field: &StoredConditionTerm| {
                    if warm {
                        crate::kernel::KernelTermExport::stored_condition(field.root().unwrap())
                            .unwrap()
                    } else {
                        field.clone()
                    }
                };
                let compare = round_trip(&compare);
                let classify = round_trip(&classify);
                let symbolic = replace(&compare, &other);
                let (actual_format, op, [left, right]) =
                    symbolic.operand_view().float_comparison().unwrap();
                assert_eq!((actual_format, op), (format, ComparisonOperator::LessThan));
                assert_eq!(left.written_operand(), Some(&nan));
                assert_eq!(right.written_operand(), Some(&other));
                assert_eq!(
                    replace(&compare, &negative_zero).operand_view().constant(),
                    Some(false)
                );
                assert_eq!(
                    replace(&classify, &nan).operand_view().constant(),
                    Some(true)
                );
                assert_eq!(
                    replace(&classify, &negative_zero).operand_view().constant(),
                    Some(false)
                );
            }
        }
    }

    #[test]
    fn narrow_order_substitution_retains_literal_comparisons_in_both_carriers() {
        use crate::kernel::{CompareRelation as R, MachineIntegerType as T};
        for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
            let _session = crate::kernel::VerificationSession::enter();
            let variable = Variable(999705);
            let word = |n: i64| {
                crate::kernel::machine_integer::range::constant_word(format, &n.into()).unwrap()
            };
            for relation in [R::LessThan, R::LessEqual, R::GreaterThan, R::GreaterEqual] {
                let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    relation,
                    [&OldMachineTerm::var(variable), &word(5)],
                );
                let expected = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    format,
                    relation,
                    [&word(9), &word(5)],
                );
                let substituted =
                    BitvectorSubstitution::new(variable, &word(9)).stored_condition(&condition);
                assert_eq!(
                    substituted.written_comparison_operands(),
                    expected.written_comparison_operands()
                );
                let root = crate::kernel::KernelTermImport::default().stored_condition(&condition);
                let mapped =
                    substitute_bitvector_variable_in_common_condition(&root, variable, &word(9))
                        .unwrap();
                assert_eq!(
                    crate::kernel::StoredConditionTerm::from_root(mapped)
                        .unwrap()
                        .written_comparison_operands(),
                    expected.written_comparison_operands()
                );
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/substitution/machine_integer_substitution_tests.rs"
        );
    }
}

fn map_common_substitution_offsets(
    arguments: &[crate::kernel::SharedAddressOffset; 2],
    map_machine: &mut impl FnMut(&KernelTerm, MachineIntegerType) -> Option<SharedMachineIntegerTerm>,
) -> Result<[crate::kernel::SharedAddressOffset; 2], ()> {
    use crate::kernel::{KernelAddressOffset as O, SharedAddressOffset as S};
    S::try_map_pair(arguments, |original, node| {
        let (value, width, wide) = match node {
            O::Add([a, b]) => {
                return Ok::<_, ()>(
                    if matches!(original.node(), O::Add(old) if old == &[a.clone(), b.clone()]) {
                        original.clone()
                    } else if crate::kernel::proof::term_rewrite::renaming() {
                        S::raw_add(a, b)
                    } else {
                        S::add(a, b)
                    },
                );
            }
            O::Int32Scaled { value, byte_width } => (value, byte_width, None),
            O::Int64Scaled {
                value,
                byte_width,
                unsigned,
            } => (value, byte_width, Some(unsigned)),
            _ => return Ok(original.clone()),
        };
        let index = S::exact_index(&value);
        // The native offset substitution preserves the old index
        // on an unsupported rewrite and preserves unchanged spelling.
        let mapped = map_machine(&value, index.ty()).unwrap_or_else(|| index.clone());
        if crate::kernel::memory_history::pointer_index_syntax_equal(&index, &mapped) {
            return Ok(original.clone());
        }
        if crate::kernel::proof::term_rewrite::renaming() {
            return Ok(match wide {
                None => S::int32_scaled(mapped, width),
                Some(unsigned) => S::int64_scaled(mapped, width, unsigned),
            });
        }
        Ok(
            crate::kernel::memory_history::rebuild_scaled_pointer_index(mapped, width, wide)
                .into_shared(),
        )
    })
}

fn map_bit_substitution_address(
    address: &SharedAddress,
    substitution: &BitvectorSubstitution<'_>,
    map_machine: &mut impl FnMut(&KernelTerm, MachineIntegerType) -> Option<SharedMachineIntegerTerm>,
) -> Result<SharedAddress, ()> {
    if matches!(address.atom(), AddressBase::PureFunctionApplication(_)) {
        return crate::kernel::proof::term_rewrite::substitute_application_address_bits(
            address,
            substitution.from,
            substitution.operand(),
        )
        .ok_or(());
    }
    let offset = address.offset();
    let [mapped, _] =
        map_common_substitution_offsets(&[offset.clone(), offset.clone()], map_machine)?;
    Ok(SharedAddress::new(address.block(), mapped))
}

// Renaming a binder must keep even a decidable written equality: the two
// operands can name different declarations at the same numeric address.
fn substituted_address_equality(addresses: [SharedAddress; 2]) -> KernelTerm {
    if crate::kernel::proof::term_rewrite::renaming() {
        KernelTerm::address_equal_raw(addresses)
    } else {
        KernelTerm::address_equal(addresses)
    }
}

fn substitute_written_address_equality(
    left: &Address,
    right: &Address,
    substitution: &impl VariableSubstitution,
) -> StoredConditionTerm {
    let left = substitution.pointer(left);
    let right = substitution.pointer(right);
    if crate::kernel::proof::term_rewrite::renaming() {
        StoredConditionTerm::written_address_equal(&left, &right)
    } else {
        StoredConditionTerm::address_equal(&left, &right)
    }
}

// Traverse shared Boolean calls and connectives together. Other argument sorts
// retain their existing descriptor-specific substitution rules.
pub(in crate::kernel) fn substitute_bitvector_variable_in_common_condition<'a>(
    condition: &KernelTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> Option<KernelTerm> {
    let replacement = to.into();
    let substitution = BitvectorSubstitution::from_operand(from, replacement);
    let source = OldMachineTerm::var(from);
    let mut retained_rewrite = None;
    let mut machine_results = std::collections::HashMap::new();
    let mut map_machine = |argument: &KernelTerm, format: MachineIntegerType| {
        // The selected-root traversal handles written leaves and keeps each
        // read at its original program point when rewriting the address.
        if matches!(replacement, MachineOperandView::Shared(_))
            && replacement.written_leaf().is_none()
        {
            let rewrite = retained_rewrite.get_or_insert_with(|| {
                let mut rewrite =
                    crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, replacement);
                rewrite.enable_registered_load_resolution();
                rewrite
            });
            let mapped = rewrite.shared_machine_operand(argument);
            if rewrite.refusal().is_none()
                && let Some(mapped) = mapped
            {
                return Some(MachineOperandView::Shared(&mapped).retain(format));
            }
        }
        let operand = MachineOperandView::Shared(argument).retain(format);
        crate::kernel::memory_history::map_shared_machine_substitution_with_cache(
            &operand,
            |leaf| Some(substitution.bitvector(leaf)),
            crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
            |_| true,
            |root| {
                if matches!(root.node(), KernelTermNode::Variable(_)) {
                    return Ok(shared_variable_replacement(root, from, replacement));
                }
                if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) {
                    return Ok(Some(substitute_shared_read(root, from, replacement)));
                }
                let mut rewrite =
                    crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, replacement);
                rewrite.enable_registered_load_resolution();
                let result = rewrite.shared_machine_operand(root);
                result
                    .filter(|_| rewrite.refusal().is_none())
                    .map(Some)
                    .ok_or(())
            },
            &mut machine_results,
        )
    };
    condition
        .map_boolean_and_call_arguments::<()>(|leaf| {
            if matches!(leaf.node(), crate::kernel::KernelTermNode::BoolLiteral(_)) { return Ok(leaf.clone()); }
            if leaf.ty() != &crate::kernel::KernelType::Bool {
                let argument = leaf.boolean_call_argument_descriptor().map_err(|_| ())?;
                let mapped =
                    walk_pure_function_argument(&argument, &substitution);
                return Ok(KernelTermImport::default().boolean_call_operand(mapped));
            }
            if let Some(variable) = crate::kernel::BooleanOperandView::Shared(leaf).variable() {
                return Ok(if *variable == from { KernelTermImport::default().truth_of_bool_word(substitution.written()) } else { leaf.clone() });
            }
            if let crate::kernel::KernelTermNode::BoolCompare {
                format,
                relation,
                arguments,
            } = leaf.node()
            {
                let arguments = arguments.each_ref().map(|argument| {
                    map_machine(argument, *format).and_then(|value| value.shared_operand().cloned())
                });
                let [Some(left), Some(right)] = arguments else {
                    return Err(());
                };
                let arguments = [left, right];
                let closed_order = *relation != CompareRelation::Equal
                    && matches!(
                        format,
                        MachineIntegerType::Int8
                    | MachineIntegerType::UInt8
                    | MachineIntegerType::Int16
                    | MachineIntegerType::UInt16
                    | MachineIntegerType::Int32
                            | MachineIntegerType::UInt32
                            | MachineIntegerType::Int64
                            | MachineIntegerType::UInt64
                    )
                    && arguments.iter().all(|argument| {
                        crate::kernel::MachineOperandView::Shared(argument)
                            .literal()
                            .is_some()
                    });
                if closed_order {
                    let condition = crate::kernel::machine_integer::comparison::logical_condition_for_operand_views(
                        *format,
                        *relation,
                        arguments.each_ref().map(crate::kernel::MachineOperandView::Shared),
                    );
                    return Ok(condition.kernel_operand());
                }
                return Ok(
                    if *format == MachineIntegerType::Int64 && *relation == CompareRelation::Equal {
                        KernelTerm::boolean_comparison_raw(*format, *relation, arguments)
                    } else {
                        KernelTerm::boolean_comparison(*format, *relation, arguments)
                    },
                );
            }
            if let crate::kernel::KernelTermNode::BoolOverflow {
                format,
                operation,
                arguments,
            } = leaf.node()
            {
                let a = map_machine(&arguments[0], *format).ok_or(())?;
                let b = map_machine(&arguments[1], *format).ok_or(())?;
                return Ok(KernelTerm::boolean_overflow(
                    *format,
                    *operation,
                    [
                        KernelTerm::retained_machine_operand(*format, a.operand_view()),
                        KernelTerm::retained_machine_operand(*format, b.operand_view()),
                    ],
                ));
            }
            let view = crate::kernel::BooleanOperandView::Shared(leaf);
            if let Some(offsets) = view.pointer_offsets() {
                let offsets = map_common_substitution_offsets(&offsets, &mut map_machine)?;
                return Ok(if crate::kernel::proof::term_rewrite::renaming() {
                    KernelTerm::address_offset_equal_raw(offsets)
                } else {
                    KernelTerm::address_offset_equal(offsets)
                });
            }
            if let Some([left, right]) = view.pointer_values() {
                // Check both wide counts before rewriting any address or registering a load.
                let mut map_count = |pointer: &crate::kernel::SharedPointer| {
                    pointer.len().map(|count| {
                        map_machine(count, MachineIntegerType::UInt64)
                            .and_then(|mapped| mapped.shared_operand().cloned())
                            .ok_or(())
                    }).transpose()
                };
                let [left_count, right_count] = [map_count(&left)?, map_count(&right)?];
                let mut map = |address: &SharedAddress| map_bit_substitution_address(address, &substitution, &mut map_machine);
                return Ok(KernelTerm::pointer_equal_raw([
                    left.map_condition_addresses(&mut map, left_count)?,
                    right.map_condition_addresses(&mut map, right_count)?,
                ]));
            }
            if let Some([left, right]) = view.pointer_addresses() {
                let mut map = |address: &SharedAddress| map_bit_substitution_address(address, &substitution, &mut map_machine);
                return Ok(substituted_address_equality([map(&left)?, map(&right)?]));
            }
            if let Some(rewritten) = substitute_bitvector_in_integer_comparison(view, &substitution) {
                return Ok(rewritten.kernel_operand());
            }
            if let Some(predicate) = view.float_predicate() {
                return Ok(predicate.map_evaluated(|term| substitution.bitvector(term)).kernel_operand());
            }
            if let Some([left, right]) = view.written_algebraic_equality() {
                return Ok(StoredConditionTerm::algebraic_equal(
                    &substitute_bitvector_variable_in_algebraic_term(left, from, replacement),
                    &substitute_bitvector_variable_in_algebraic_term(right, from, replacement),
                ).kernel_operand());
            }
            Err(())

        })
        .ok()
}

#[allow(dead_code)]
pub(in crate::kernel) fn substitute_pointer_variable_in_common_condition(
    condition: &KernelTerm,
    from: Variable,
    to: &Address,
) -> Option<KernelTerm> {
    let view = BooleanOperandView::Shared(condition);
    if let Some([a, b]) = view.written_algebraic_equality() {
        let [a, b] =
            [a, b].map(|value| substitute_pointer_variable_in_algebraic_term(value, from, to));
        return Some(StoredConditionTerm::algebraic_equal(&a, &b).kernel_operand());
    }
    if view.float_predicate().is_some() {
        // Pointer substitution does not rewrite scalar carriers.
        return Some(condition.clone());
    }
    if matches!(
        condition.node(),
        crate::kernel::KernelTermNode::IntegerCompare { .. }
    ) {
        let field = crate::kernel::BooleanOperandView::Shared(condition).stored_field();
        return crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to)
            .rewrite_stored_integer_comparison(&field)
            .map(|result| result.kernel_operand());
    }
    if matches!(
        condition.node(),
        crate::kernel::KernelTermNode::BoolLiteral(_)
    ) {
        return Some(condition.clone());
    }
    if crate::kernel::BooleanOperandView::Shared(condition).is_bool_value_form()
        || matches!(
            condition.node(),
            crate::kernel::KernelTermNode::PointerEqual(_)
        )
    {
        return crate::kernel::proof::term_rewrite::substitute_pointer_boolean_value(
            condition, from, to,
        );
    }
    if let KernelTermNode::AddressEqual {
        arguments: [left, right],
        ..
    } = condition.node()
    {
        let map = |address: &SharedAddress| {
            let replacement = match address.atom() {
                AddressBase::PureFunctionApplication(_) => {
                    return crate::kernel::proof::term_rewrite::substitute_application_address_pointer(address, from, to);
                }
                AddressBase::Symbolic(variable) | AddressBase::FunctionSymbolic(variable)
                    if *variable == from =>
                {
                    to.clone()
                }
                AddressBase::ExternalObject(variable) if *variable == from => to.object_identity(),
                _ => return Some(address.clone()),
            };
            Some(SharedAddress::new(
                replacement.block(),
                SharedAddressOffset::add(
                    replacement.offset.shared().clone(),
                    address.offset().clone(),
                ),
            ))
        };
        return Some(substituted_address_equality([map(left)?, map(right)?]));
    }
    if matches!(
        condition.node(),
        crate::kernel::KernelTermNode::AddressOffsetEqual { .. }
            | crate::kernel::KernelTermNode::BoolLiteral(_)
    ) {
        return Some(condition.clone());
    }
    if crate::kernel::BooleanOperandView::Shared(condition)
        .machine_arguments()
        .is_some()
    {
        return Some(condition.clone());
    }
    None
}

fn substitute_bitvector_in_integer_comparison(
    condition: crate::kernel::BooleanOperandView<'_>,
    substitution: &BitvectorSubstitution<'_>,
) -> Option<StoredConditionTerm> {
    let (operator, operands) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(condition)?;
    let [left, right] = operands.each_ref().map(|term| substitution.integer(term));
    Some(operator.condition(left, right))
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_condition<'r>(
    condition: &StoredConditionTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> StoredConditionTerm {
    let substitution = BitvectorSubstitution::from_operand(from, to.into());
    substitution
        .condition_root(&condition.kernel_operand())
        .and_then(StoredConditionTerm::from_root)
        .unwrap_or_else(|| condition.clone())
}

fn substitute_machine_predicate(
    operator: crate::kernel::BitvectorComparisonOp,
    operands: [&OldMachineTerm; 2],
    substitution: &BitvectorSubstitution<'_>,
) -> StoredConditionTerm {
    let [left, right] = operands.map(|operand| substitution.bitvector(operand));
    if crate::kernel::proof::term_rewrite::renaming() {
        operator.build_written([&left, &right].map(MachineOperandView::Old))
    } else {
        operator.build(left, right)
    }
}

fn substitute_through_load_variable(
    variable: Variable,
    from: Variable,
    to: MachineOperandView<'_>,
) -> Option<OldMachineTerm> {
    if !crate::kernel::is_load_variable(&variable) {
        return None;
    }
    let (registered, pointer) = crate::kernel::eval::registered_load_point_for_variable(&variable)?;
    let kind = crate::kernel::eval::registered_load_kind_for_variable(&variable)?;
    let substituted_pointer = pointer.with_offset(substitute_bitvector_variable_in_pointer_offset(
        &pointer.offset,
        from,
        to,
    ));
    // A read is named by its program point and address. Rewriting a
    // variable moves only the address; the read of the new address is made
    // where the registered read was made, at the version the touch index
    // names there.
    if substituted_pointer == pointer {
        return None;
    }
    let bytes = crate::kernel::registered_load_bytes_for_variable(&variable);
    let point = registered.reread_at_site(&substituted_pointer, bytes.or(Some(kind.byte_width())));
    // Instantiation preserves the original read's byte dependency: the read
    // at the rewritten address accesses what the registered read did.
    if let Some(bytes) = bytes {
        crate::kernel::eval::record_read_access_width(&point, &substituted_pointer, kind, bytes);
    }
    Some(crate::kernel::eval::canonical_term(
        &crate::kernel::KernelMemoryRead::at(point, &substituted_pointer).written_scalar(kind),
    ))
}

fn substitute_read<'r>(
    operand: MachineOperandView<'_>,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> Option<RewrittenScalarRead> {
    let parts @ (_, _, kind) = operand.written_read_parts()?;
    substitute_structural_read(parts, from, to.into(), || {
        crate::kernel::eval::scalar_read_observation(operand)
            .expect("structural read")
            .bytes
    })
    .map(|cell| RewrittenScalarRead::Cell(cell, kind))
}

/// Substitute the address of a structural read. This leaf either selects a
/// cell at the rewritten address or leaves the original descriptor in place.
fn substitute_structural_read(
    (memory, pointer, kind): (&ProgramPoint, &Address, LoadKind),
    from: Variable,
    to: MachineOperandView<'_>,
    observed_width: impl FnOnce() -> u32,
) -> Option<crate::kernel::KernelMemoryRead> {
    let exact = crate::kernel::eval::select_exact_scalar_cell;
    let rewritten_pointer = substitute_bitvector_variable_in_pointer(pointer, from, to);
    if rewritten_pointer
        .shared()
        .same_written_producer(pointer.shared())
    {
        return None;
    }
    // An exact read fixes its program point. An inferred cell version
    // names the last change for the old address, so select the version
    // for the substituted address at that same point.
    if memory.is_exact_read() && memory.has_certified_read_view() {
        let bytes = crate::kernel::eval::observed_scalar_read_width(memory, pointer, kind)
            .unwrap_or_else(|| kind.byte_width());
        let selected = if memory.is_cell_version() && rewritten_pointer != *pointer {
            if bytes == kind.byte_width() {
                memory.point_for_read(&rewritten_pointer, kind)
            } else {
                memory.unchanged_since(&rewritten_pointer, bytes)
            }
        } else {
            None
        };
        let point = selected.as_ref().unwrap_or(memory);
        return Some(exact(point, &rewritten_pointer, kind, bytes));
    }
    if let Some(entry) = memory.entry_version_after_rewrite(&rewritten_pointer, kind) {
        // The selected entry is empty, so only the address changes.
        return Some(exact(&entry, &rewritten_pointer, kind, kind.byte_width()));
    }
    // Select the rewritten cell's version at the original read site.
    let bytes = observed_width();
    let point = memory.reread_at_site(&rewritten_pointer, Some(bytes));
    Some(exact(&point, &rewritten_pointer, kind, bytes))
}

impl BitvectorSubstitution<'_> {
    fn algebraic_read(
        &self,
        point: &ProgramPoint,
        pointer: &Address,
        ty: &crate::kernel::AlgebraicType,
    ) -> AlgebraicTermNode {
        let read = AlgebraicTermNode::written_memory_read(point, pointer, ty);
        let substitution = BitvectorSubstitution::from_operand(self.from, self.operand());
        let parts @ (_, _, kind) = read.written_read_parts();
        // The old algebraic-value and program-value arms only dispatched to
        // this leaf. All observation and address work still runs here.
        let rewritten =
            substitute_structural_read(parts, substitution.from, substitution.operand(), || {
                crate::kernel::eval::written_read_observation(&read).bytes
            });
        let read = rewritten.map_or(read, |cell| cell.written_read(kind));
        let (point, pointer, _) = read.written_read_parts();
        AlgebraicTermNode::MemoryLoad {
            point: point.clone(),
            pointer: Box::new(pointer.clone()),
        }
    }
}

fn substitute_shared_read(
    root: &KernelTerm,
    from: Variable,
    to: MachineOperandView<'_>,
) -> KernelTerm {
    let KernelType::Program(ty) = root.ty() else {
        unreachable!("scalar read type");
    };
    let format = MachineIntegerType::from_program_type(*ty).expect("machine read format");
    substitute_read(MachineOperandView::Shared(root), from, to)
        .map_or_else(|| root.clone(), |read| read.operand(format))
}

#[cfg(test)]
mod read_substitution_scaling_tests {
    include!("../../scaling_tests/kernel/reasoning/substitution/read_substitution.rs");
}

pub(crate) fn substitute_bitvector_variable<'a>(
    term: &OldMachineTerm,
    from: Variable,
    to: impl Into<MachineOperandView<'a>>,
) -> OldMachineTerm {
    BitvectorSubstitution::from_operand(from, to.into()).bitvector(term)
}

// Rebuild a field that explicitly stores a written result. Only a matched
// variable needs the written replacement; its siblings use the selected view.
fn substitute_written_bits(
    term: &OldMachineTerm,
    substitution: &BitvectorSubstitution<'_>,
) -> OldMachineTerm {
    let from = substitution.from;
    let to = substitution.operand();
    match term {
        OldMachineTerm::SharedLeaf(_) => term.clone(),
        OldMachineTerm::RetainedLiteral(_) => term.clone(),
        OldMachineTerm::RetainedVariable(variable) if *variable.variable() == from => {
            substitution.written().clone()
        }
        OldMachineTerm::RetainedVariable(variable) => {
            let variable = variable.variable();
            // A load variable can represent a load whose address mentions
            // the substituted variable (a universal's body contains `p[k]`
            // with the bound `k` inside the address). Substitution reaches
            // through the variable into the load and takes the canonical
            // form of the result, so instantiating a universal yields the
            // same load variable as a direct read of that cell.
            substitute_through_load_variable(*variable, from, to)
                .unwrap_or(OldMachineTerm::var(*variable))
        }
        OldMachineTerm::BoolCast { to: format, value } => {
            OldMachineTerm::bool_cast_stored(*format, substitution.stored_condition(value))
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => OldMachineTerm::if_then_else_stored(
            substitution.stored_condition(condition),
            substitution.bitvector(then_term),
            substitution.bitvector(else_term),
        ),
        OldMachineTerm::RangeFold { .. } => {
            let fold = KernelFold::import_machine_in(
                &mut KernelTermImport::for_exact_field_inputs(),
                term,
            )
            .expect("machine fold");
            let root = substitution.machine_fold(&fold);
            KernelTermExport::machine(&root).expect("written fold substitution")
        }
        OldMachineTerm::PureFunctionApplication { name, arguments } => {
            OldMachineTerm::rebuild_pure_application(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| substitution.bitvector(argument))
                    .collect(),
            )
        }
        OldMachineTerm::ClickFunctionApplication {
            name,
            arguments,
            declared,
        } => OldMachineTerm::ClickFunctionApplication {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| walk_pure_function_argument(argument, substitution))
                .collect(),
            declared: declared.clone(),
        },
        // A slice application's count is rewritten as its application is.
        OldMachineTerm::PureApplicationCount(application) => {
            OldMachineTerm::PureApplicationCount(substitution.counted_application(application))
        }
        OldMachineTerm::AlgebraicMatch { .. } => {
            crate::kernel::proof::term_rewrite::TermRewrite::substitute_written_machine_match(
                term, from, to,
            )
        }
        OldMachineTerm::MemoryLoad(..) => substitute_read(MachineOperandView::Old(term), from, to)
            .map_or_else(|| term.clone(), RewrittenScalarRead::written),
        OldMachineTerm::IntegerAddress(..) => {
            let (pointer, class) = MachineOperandView::Old(term)
                .integer_address_parts()
                .expect("integer address");
            let address = substitute_bitvector_variable_in_pointer(
                pointer.written().expect("written integer address"),
                from,
                to,
            );
            KernelTerm::written_object_pointer_word(
                MachineIntegerType::UInt64,
                &address,
                class.cloned(),
            )
        }
        OldMachineTerm::IntegerToMachine { value, destination } => {
            OldMachineTerm::IntegerToMachine {
                value: substitute_bitvector_variable_in_integer(value.as_ref(), from, to).into(),
                destination: *destination,
            }
        }
        // A rename rebuilds a node as written: folding `0 + k` to `k` would
        // change the term a lowering produced.
        term => match (term.as_binary(), term.as_unary()) {
            (Some((op, left, right)), _) => {
                let left = substitution.bitvector(left);
                let right = substitution.bitvector(right);
                if crate::kernel::proof::term_rewrite::renaming() {
                    op.build_raw(left, right)
                } else {
                    op.build(left, right)
                }
            }
            (_, Some((op, value))) => {
                let value = substitution.bitvector(value);
                if crate::kernel::proof::term_rewrite::renaming() {
                    op.build_raw(value)
                } else {
                    op.build(value)
                }
            }
            _ => unreachable!("every other variant has its own arm"),
        },
    }
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_pointer_offset<'r>(
    offset: &AddressOffset,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> AddressOffset {
    substitute_bitvector_variable_in_pointer_offset_cow(offset, from, to.into()).into_owned()
}

/// Keep an unchanged pointer spelling intact. Rebuilding every `Add` through
/// the normalizing constructor changes an otherwise untouched memory cell's
/// key, which in turn mints a different state for a binder rename that did
/// not occur anywhere in that cell.
fn substitute_bitvector_variable_in_pointer_offset_cow<'a>(
    offset: &'a AddressOffset,
    from: Variable,
    to: MachineOperandView<'_>,
) -> std::borrow::Cow<'a, AddressOffset> {
    use std::borrow::Cow;
    match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => Cow::Borrowed(offset),
        OffsetView::Add(left, right) => {
            let left = substitute_bitvector_variable_in_pointer_offset_cow(left, from, to);
            let right = substitute_bitvector_variable_in_pointer_offset_cow(right, from, to);
            if matches!((&left, &right), (Cow::Borrowed(_), Cow::Borrowed(_))) {
                Cow::Borrowed(offset)
            } else {
                Cow::Owned(AddressOffset::add(left.into_owned(), right.into_owned()))
            }
        }
        OffsetView::Int32Scaled { index, byte_width } => {
            substitute_in_scaled_pointer_index(&index, byte_width, None, from, to)
                .map_or(Cow::Borrowed(offset), Cow::Owned)
        }
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } => substitute_in_scaled_pointer_index(&index, byte_width, Some(unsigned), from, to)
            .map_or(Cow::Borrowed(offset), Cow::Owned),
    }
}

/// The matched variable leaf takes a shared replacement's root directly, as
/// `stored_word` does for a whole stored word. Other leaves, and a written
/// replacement, keep the written-leaf path.
fn shared_variable_replacement(
    leaf: &KernelTerm,
    from: Variable,
    to: MachineOperandView<'_>,
) -> Option<KernelTerm> {
    let (KernelTermNode::Variable(variable), MachineOperandView::Shared(replacement)) =
        (leaf.node(), to)
    else {
        return None;
    };
    let crate::kernel::KernelType::Program(ty) = leaf.ty() else {
        return None;
    };
    if *variable != from {
        return None;
    }
    Some(replacement.with_machine_observation_type(MachineIntegerType::from_program_type(*ty)?))
}

fn substitute_in_scaled_pointer_index(
    value: &SharedMachineIntegerTerm,
    byte_width: i64,
    unsigned: Option<bool>,
    from: Variable,
    to: MachineOperandView<'_>,
) -> Option<AddressOffset> {
    let substitution = BitvectorSubstitution::from_operand(from, to);
    let rewritten = crate::kernel::memory_history::map_shared_pointer_index_with_selected_roots(
        value,
        |leaf| Some(substitution.bitvector(leaf)),
        crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
        |_| true,
        |root| {
            if matches!(root.node(), KernelTermNode::Variable(_)) {
                return Ok(shared_variable_replacement(root, from, to));
            }
            if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) {
                return Ok(Some(substitute_shared_read(root, from, to)));
            }
            let source = OldMachineTerm::var(from);
            let mut rewrite =
                crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, to);
            rewrite.enable_registered_load_resolution();
            let result = rewrite.shared_machine_operand(root);
            let refusal = rewrite.refusal();
            result.filter(|_| refusal.is_none()).map(Some).ok_or(())
        },
    )
    .unwrap_or_else(|| value.clone());
    (!crate::kernel::memory_history::pointer_index_syntax_equal(value, &rewritten)).then(|| {
        crate::kernel::memory_history::rebuild_scaled_pointer_index(rewritten, byte_width, unsigned)
    })
}

fn substitute_bitvector_variable_in_stored_offset<'r>(
    offset: &crate::kernel::StoredPointerOffset,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> crate::kernel::StoredPointerOffset {
    use crate::kernel::{KernelAddressOffset, SharedAddressOffset, StoredPointerOffset};

    let to = to.into();
    let root = offset.root();
    let rewritten = root
        .try_map_root(|original, node| {
            let (index, byte_width, unsigned) = match node {
                KernelAddressOffset::Add([left, right])
                    if [&left, &right]
                        .into_iter()
                        .ne(original.node().offset_children()) =>
                {
                    return Ok::<_, std::convert::Infallible>(SharedAddressOffset::add(
                        left, right,
                    ));
                }
                KernelAddressOffset::Int32Scaled { value, byte_width } => (value, byte_width, None),
                KernelAddressOffset::Int64Scaled {
                    value,
                    byte_width,
                    unsigned,
                } => (value, byte_width, Some(unsigned)),
                _ => return Ok(original.clone()),
            };
            let value = SharedAddressOffset::exact_index(&index);
            Ok(
                substitute_in_scaled_pointer_index(&value, byte_width, unsigned, from, to)
                    .map_or_else(|| original.clone(), AddressOffset::into_shared),
            )
        })
        .expect("offset substitution is infallible");
    if rewritten == *root {
        offset.clone()
    } else {
        StoredPointerOffset::from_rewritten_root(rewritten)
    }
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_pointer<'r>(
    pointer: &Address,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> Address {
    let to = to.into();
    let offset = substitute_bitvector_variable_in_pointer_offset_cow(&pointer.offset, from, to);
    if matches!(
        pointer.base,
        AddressBase::Load(_) | AddressBase::PureFunctionApplication(_)
    ) {
        // Rewrite the defining load or call independently of the displacement.
        // Substituting a literal index must fold its scale just as it does
        // for a pointer whose base is a variable.
        let source = OldMachineTerm::var(from);
        let base = pointer.with_offset(AddressOffset::constant(0));
        let rewritten = rewrite_substitution_address(
            &base,
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, to),
        );
        if rewritten != base {
            return rewritten.with_offset(offset.into_owned());
        }
    }
    match offset {
        std::borrow::Cow::Borrowed(_) => pointer.clone(),
        std::borrow::Cow::Owned(offset) => pointer.with_offset(offset),
    }
}

thread_local! {
    /// Interned states a variable was found not to occur in. A quantified
    /// fact over `m[p + j]` names its binder only in the address, never in
    /// the state, yet each instantiation used to rewrite the whole
    /// state again: the arena pipeline's order decisions instantiate its
    /// frames once per candidate term. The answer depends only on the
    /// immutable state and the variable, so it is kept across
    /// substitutions; the key names the arena, so a reset arena misses.
    static MEMORY_LACKS_VARIABLE: std::cell::RefCell<
        std::collections::HashSet<((u32, u32), Variable)>,
    > = std::cell::RefCell::new(std::collections::HashSet::new());
}

/// Entries kept before the absent-variable memo is cleared.
const MEMORY_LACKS_VARIABLE_LIMIT: usize = 1 << 20;

/// Rewrites one variable throughout a memory state.
///
/// This is the unit of work the state DAG multiplies, so it is a named
/// profiler operation charged its state's size: a rewrite that revisits one
/// shared state once per reaching path shows up as `substitution: state
/// rewrite` growing far faster than the proof, which is what `click profile`
/// could not point at before.
pub(in crate::kernel) fn substitute_bitvector_variable_in_memory<'r>(
    memory: &SymbolicMemory,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> SymbolicMemory {
    // A state carried by value (a loadability or effect proposition) is
    // interned only to consult and fill the absent-variable memo; interning
    // an already-registered state is a shallow lookup.
    let shared = crate::kernel::intern_memory(memory.clone());
    let identity = shared.arena_id();
    if memory_lacks_variable(identity, from) {
        return memory.clone();
    }
    let substituted = rewrite_memory_state(memory, from, to.into());
    if crate::kernel::intern_memory(substituted.clone()) == shared {
        record_memory_lacks_variable(identity, from);
        // Keep the original value: its shared parts let a later comparison
        // stop at their identity instead of walking equal contents.
        return memory.clone();
    }
    substituted
}

/// The slot of `run` whose own load `from` is, when `from` is a load variable
/// registered at one of the run's slot pointers. A substitution of that
/// variable rewrites that slot's value and, in a run whose slots are uniform,
/// no other slot: each other slot's value is a different load variable, and
/// what it mentions (the run's base, a constant shift, the memory it is named
/// at) is what the other slots of its shape mention too.
fn run_slot_named_by_load_variable(
    run: &crate::kernel::primitives::CellRun,
    from: Variable,
) -> Option<u32> {
    if let crate::kernel::primitives::RunValueMode::Copy { source_base } = run.value_mode() {
        let source_run = crate::kernel::primitives::CellRun::new_at(
            source_base.clone(),
            run.element_width(),
            run.element_type(),
            run.count(),
            run.reading_source().clone(),
            crate::kernel::primitives::RunValueMode::Load,
            run.holes().clone(),
        );
        return run_slot_named_by_load_variable(&source_run, from);
    }
    if !crate::kernel::is_load_variable(&from) {
        return None;
    }
    let (_, pointer) = crate::kernel::eval::registered_load_for_variable(&from)?;
    // The registered pointer may spell the slot differently from the run
    // (a folded constant shift), so the slot is found by its distance from
    // the run's base.
    if let Some(index) = run.live_slot_index(&pointer) {
        return Some(index);
    }
    let crate::kernel::reasoning::memory_resolution::RunAccess::Shift(shift) =
        crate::kernel::reasoning::memory_resolution::run_access(run, &pointer)
    else {
        return None;
    };
    let width = i64::from(run.element_width());
    if shift < 0 || width == 0 || shift % width != 0 {
        return None;
    }
    let index = u32::try_from(shift / width).ok()?;
    (index < run.count() && !run.holes().contains(index)).then_some(index)
}

fn rewrite_memory_state(
    memory: &SymbolicMemory,
    from: Variable,
    to: MachineOperandView<'_>,
) -> SymbolicMemory {
    crate::instrumentation::measure_operation(
        "kernel",
        "substitution",
        "substitution: state rewrite",
        || substitute_bitvector_variable_in_memory_contents(memory, from, to),
    )
}

/// Forgets which states lack which variables. A restored arena reuses the
/// identities of states created after its capture, so an answer about one of
/// them would describe a different state.
pub(crate) fn clear_memory_lacks_variable() {
    MEMORY_LACKS_VARIABLE.with(|absent| absent.borrow_mut().clear());
}

fn memory_lacks_variable(identity: (u32, u32), from: Variable) -> bool {
    let absent = MEMORY_LACKS_VARIABLE.with(|absent| absent.borrow().contains(&(identity, from)));
    if absent {
        crate::instrumentation::record_deterministic_work(1);
    }
    absent
}

fn record_memory_lacks_variable(identity: (u32, u32), from: Variable) {
    MEMORY_LACKS_VARIABLE.with(|absent| {
        let mut absent = absent.borrow_mut();
        if absent.len() >= MEMORY_LACKS_VARIABLE_LIMIT {
            absent.clear();
        }
        absent.insert((identity, from));
    });
}

#[cfg(test)]
#[test]
fn stored_machine_fold_substitution_freshens_both_callback_binders() {
    let _session = crate::kernel::VerificationSession::enter();
    let [source, accumulator, item, end] = [49101, 49102, 49103, 49104].map(Variable);
    let var = OldMachineTerm::var;
    let replacement = OldMachineTerm::add(var(accumulator), var(item));
    let body = OldMachineTerm::add(var(source), replacement.clone());
    let fold = KernelFold::from_machine_parts(
        &mut KernelTermImport::for_exact_field_inputs(),
        accumulator,
        item,
        [&var(source), &var(end), &var(accumulator), &body],
    );
    let word = StoredMachineTerm::from_value(ExecutionValue::Shared(fold.into_term())).unwrap();
    let exports = KernelTermExport::machine_export_count();
    let rewritten = BitvectorSubstitution::new(source, &replacement).stored_word(&word);
    let Some(KernelTermNode::Fold(fold)) = rewritten.root().map(KernelTerm::node) else {
        panic!("stored machine fold");
    };
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_ne!(fold.accumulator, accumulator);
    assert_ne!(fold.item, item);
    assert_ne!(fold.accumulator, fold.item);
    let [start, stop, seed, body] = fold
        .arguments
        .each_ref()
        .map(|root| KernelTermExport::machine(root).unwrap());
    assert_eq!(
        [start, stop, seed],
        [replacement, var(end), var(accumulator)]
    );
    let mut free = BTreeSet::new();
    collect_bitvector_variables(&body, &mut free);
    assert_eq!(
        free,
        BTreeSet::from([accumulator, item, fold.accumulator, fold.item])
    );
}

#[cfg(test)]
#[test]
fn count_argument_bound_variables_keep_both_nested_fold_binders() {
    let _session = crate::kernel::VerificationSession::enter();
    let fold = |accumulator, item| OldMachineTerm::RangeFold {
        start: Box::new(OldMachineTerm::constant(1)),
        end: Box::new(OldMachineTerm::constant(4)),
        initial: Box::new(OldMachineTerm::constant(0)),
        accumulator,
        item,
        body: Box::new(OldMachineTerm::var(accumulator)),
    };
    let variables = [
        Variable(84008),
        Variable(84009),
        Variable(84010),
        Variable(84011),
    ];
    let first = fold(variables[0], variables[1]);
    let second = fold(variables[2], variables[3]);
    let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &second);
    let call = SharedPureApplication::intern_fixture(
        "rows".into(),
        vec![
            PureFunctionArgument::Value(crate::kernel::int32(first)),
            PureFunctionArgument::SharedMachine(
                crate::kernel::SharedMachineIntegerTerm::from_shared(
                    MachineIntegerType::Int32,
                    root,
                )
                .unwrap(),
            ),
        ],
    );
    let typed = KernelTerm::application_count(&call);
    let native = OldMachineTerm::PureApplicationCount(call);
    let before = KernelTermExport::machine_export_count();
    for operand in [
        MachineOperandView::Old(&native),
        MachineOperandView::Shared(&typed),
    ] {
        let mut reserved = BTreeSet::new();
        collect_machine_bound_variables(operand, &mut reserved);
        assert_eq!(reserved, variables.into());
    }
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

#[cfg(test)]
#[test]
fn allocation_size_substitution_keeps_the_typed_slice_application_count() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Variable(84003);
    let argument = |term| PureFunctionArgument::Value(crate::kernel::int32(term));
    let call = SharedPureApplication::intern_fixture(
        "bytes_of".into(),
        vec![argument(OldMachineTerm::var(from))],
    );
    let size = AllocationSize::new(
        OldMachineTerm::PureApplicationCount(call.clone()),
        AllocationSizeKind::UInt64,
    );
    let replacement = OldMachineTerm::constant(7);
    let before = KernelTermExport::machine_export_count();
    let untouched =
        BitvectorSubstitution::new(Variable(84004), &replacement).allocation_size(&size);
    let MachineOperandView::Shared(root) = untouched.byte_operand() else {
        panic!("typed allocation count")
    };
    let KernelTermNode::ApplicationCount(count) = root.node() else {
        panic!("slice application count")
    };
    assert_eq!(count.application.payload_id(), call.payload_id());
    let rewritten = BitvectorSubstitution::new(from, &replacement).allocation_size(&size);
    let MachineOperandView::Shared(root) = rewritten.byte_operand() else {
        panic!("typed allocation byte count")
    };
    let KernelTermNode::ApplicationCount(count) = root.node() else {
        panic!("slice application count")
    };
    assert_eq!(count.application.name(), "bytes_of");
    assert_eq!(count.application.arguments(), &[argument(replacement)]);
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

#[cfg(test)]
#[test]
fn state_size_substitution_preserves_declared_types_and_write_protection() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Variable(84001);
    let mut memory = SymbolicMemory::new().with_declared_scalar_block(
        "local:word".into(),
        4,
        ProgramType::UInt32,
    );
    let mut read_only = MemoryBlock::read_only(4);
    read_only.size = AllocationSize::int32(OldMachineTerm::var(from));
    std::sync::Arc::make_mut(&mut memory.blocks).insert("global:protected".into(), read_only);
    let pending = Address::symbolic(Variable(84002));
    let wide = KernelTermImport::default().machine(
        MachineIntegerType::UInt64,
        &OldMachineTerm::uint64_constant(1 << 40),
    );
    memory = memory.with_pending_heap_allocation(
        pending.clone(),
        AllocationSize::from_value(ExecutionValue::Shared(wide.clone())).unwrap(),
        false,
    );
    let rewritten = substitute_bitvector_variable_in_memory_contents(
        &memory,
        from,
        &OldMachineTerm::constant(16),
    );
    assert_eq!(
        rewritten.blocks.get(&AddressBase::from("local:word")),
        memory.blocks.get(&AddressBase::from("local:word"))
    );
    let protected = rewritten
        .blocks
        .get(&AddressBase::from("global:protected"))
        .unwrap();
    let pending_size = rewritten.heap.pending_allocations.get(&pending).unwrap();
    assert_eq!(pending_size.kind(), AllocationSizeKind::UInt64);
    assert!(
        matches!(pending_size.byte_operand(), MachineOperandView::Shared(root) if root == &wide)
    );
    assert!(protected.read_only);
    assert_eq!(protected.size, AllocationSize::int32(16));
}

fn substitute_bitvector_variable_in_memory_contents<'r>(
    memory: &SymbolicMemory,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> SymbolicMemory {
    crate::instrumentation::record_deterministic_work(
        memory.cells.representation_len() + memory.union_cells.len() + memory.blocks.len(),
    );
    let substitution = BitvectorSubstitution::from_operand(from, to.into());
    let cells = std::sync::Arc::new(memory.cells.map_cells(
        |pointer, value| {
            (
                substitution.pointer(pointer),
                substitution.program_value(value),
            )
        },
        |pointer, cell| {
            (
                substitution.pointer(pointer),
                substitution.stored_cell(cell),
            )
        },
        |run| run_slot_named_by_load_variable(run, from),
    ));
    let mut result = SymbolicMemory {
        construction: None,
        pending_steps: None,
        retains_written_cells: memory.retains_written_cells,
        blocks: std::sync::Arc::new(
            memory
                .blocks
                .iter()
                .map(|(block, contents)| {
                    // Substitution changes the size term, not the storage
                    // declaration or its write protection. Rebuilding a bare
                    // block erased these properties, even for a constant size.
                    let mut rewritten = contents.clone();
                    rewritten.size = substitution.allocation_size(contents.allocation_size());
                    (block.clone(), rewritten)
                })
                .collect(),
        ),
        cells,
        union_cells: std::sync::Arc::new(
            memory
                .union_cells
                .iter()
                .map(|((pointer, program_type), value)| {
                    (
                        (substitution.pointer(pointer), *program_type),
                        substitution.stored_cell(value),
                    )
                })
                .collect(),
        ),
        // Carried unrewritten. The mark inside is an identity, not an
        // address or a value, and a rewritten state that dropped it could
        // re-intern as a state that forgot nothing.
        forgotten: memory.forgotten.clone(),
        heap: std::sync::Arc::new(HeapMemory {
            live_allocations: memory
                .heap
                .live_allocations
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitution.pointer(base),
                        substitution.allocation_size(bytes),
                    )
                })
                .collect(),
            deallocated_allocations: memory
                .heap
                .deallocated_allocations
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitution.pointer(base),
                        substitution.allocation_size(bytes),
                    )
                })
                .collect(),
            pending_object_classes: memory
                .heap
                .pending_object_classes
                .iter()
                .map(|(base, class)| (substitution.pointer(base), class.clone()))
                .collect(),
            pending_allocations: memory
                .heap
                .pending_allocations
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitution.pointer(base),
                        substitution.allocation_size(bytes),
                    )
                })
                .collect(),
            uninitialized_objects: memory
                .heap
                .uninitialized_objects
                .iter()
                .map(|(base, bytes)| (substitution.pointer(base), *bytes))
                .collect(),
            uninitialized_allocations: memory
                .heap
                .uninitialized_allocations
                .iter()
                .map(|base| substitution.pointer(base))
                .collect(),
            initialized: memory.heap.initialized.map_pointers(
                |pointer| substitution.pointer(pointer),
                |value| substitution.program_value(value),
            ),
            zeroed_allocations: memory
                .heap
                .zeroed_allocations
                .iter()
                .map(|base| substitution.pointer(base))
                .collect(),
            zeroed_prefix_allocations: memory
                .heap
                .zeroed_prefix_allocations
                .iter()
                .map(|(base, &prefix)| (substitution.pointer(base), prefix))
                .collect(),
            zeroed_pending_allocations: memory
                .heap
                .zeroed_pending_allocations
                .iter()
                .map(|base| substitution.pointer(base))
                .collect(),
            pending_reallocations: memory
                .heap
                .pending_reallocations
                .iter()
                .map(|(base, pending)| {
                    (
                        substitution.pointer(base),
                        PendingReallocation {
                            old_pointer: substitution.pointer(&pending.old_pointer),
                            old_bytes: substitution.allocation_size(&pending.old_bytes),
                            zeroed_prefix: pending.zeroed_prefix,
                            retirement_separation: pending.retirement_separation.as_ref().map(
                                |goal| {
                                    std::sync::Arc::new(
                                        substitute_bitvector_variable_in_proposition(
                                            goal,
                                            from,
                                            substitution.operand(),
                                        ),
                                    )
                                },
                            ),
                            initialized_prefix: pending.initialized_prefix.clone(),
                            copied_cells: pending
                                .copied_cells
                                .iter()
                                .map(|(offset, value)| {
                                    (
                                        substitute_bitvector_variable_in_pointer_offset(
                                            offset,
                                            from,
                                            substitution.operand(),
                                        ),
                                        substitution.stored_program_value(value.value()).into(),
                                    )
                                })
                                .collect(),
                        },
                    )
                })
                .collect(),
            effective_types: memory.heap.effective_types.map_entries(
                |pointer| substitution.pointer(pointer),
                |value| substitution.program_value(value),
            ),
        }),
    };
    result.record_diagnostic_transform_values(
        "substitute scalar variable",
        vec![memory.clone()],
        vec![
            MachineIntegerType::Int32.symbolic_value(from).into(),
            match substitution.operand() {
                MachineOperandView::Old(bits) => int32(bits.clone()).into(),
                MachineOperandView::Shared(root) => root.clone().into(),
            },
        ],
    );
    result
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_program_value<'r>(
    value: &ProgramValue,
    from: Variable,
    to: impl Into<MachineOperandView<'r>>,
) -> ProgramValue {
    let substitution = BitvectorSubstitution::from_operand(from, to.into());
    match value {
        ProgramValue::PointerInteger(record) => ProgramValue::PointerInteger(PointerIntegerValue {
            kind: record.kind.clone(),
            numeric: Box::new(substitution.program_value(&record.numeric)),
            pointer: Box::new(substitution.pointer_value(&record.pointer)),
        }),
        ProgramValue::Parameter(term) => ProgramValue::Parameter(Box::new(
            substitute_bitvector_variable_in_algebraic_term(term, from, substitution.operand()),
        )),
        ProgramValue::Void => ProgramValue::Void,
        ProgramValue::Bool(bits) => {
            ProgramValue::from_written_bool(substitution.bitvector(bits.old_form()))
        }
        value @ (ProgramValue::Int8(_)
        | ProgramValue::UInt8(_)
        | ProgramValue::Int16(_)
        | ProgramValue::UInt16(_)
        | ProgramValue::Int32(_)
        | ProgramValue::UInt32(_)
        | ProgramValue::Int64(_)
        | ProgramValue::UInt64(_)
        | ProgramValue::Int128(_)
        | ProgramValue::UInt128(_)) => {
            let (format, MachineOperandView::Shared(root)) = value
                .written_integer_operand()
                .expect("wide integer operand")
            else {
                unreachable!("retained wide integer")
            };
            if matches!(
                format,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            ) && let Some((_, _, kind)) = MachineOperandView::Shared(root).written_read_parts()
                && LoadKind::of_type(format.program_type()) == Some(kind)
            {
                // A registered variable that names the read is not a written
                // variable occurrence. Substitute only through its address.
                if let Some(RewrittenScalarRead::Cell(cell, kind)) = substitute_read(
                    MachineOperandView::Shared(root),
                    from,
                    substitution.operand(),
                ) {
                    return ProgramValue::from_word32_read(cell.written_read(kind))
                        .expect("registered word32 substitution read");
                }
                return value.clone();
            }
            let stored = StoredMachineTerm::from_root(root.clone()).expect("retained integer");
            let rewritten = substitution.stored_word(&stored);
            rewritten
                .producer_root()
                .filter(|rewritten| rewritten != root)
                .and_then(|rewritten| match format {
                    MachineIntegerType::Int64 => RetainedInt64::from_operator_result(rewritten)
                        .ok()
                        .map(ProgramValue::Int64),
                    MachineIntegerType::UInt64 => RetainedUInt64::from_operator_result(rewritten)
                        .ok()
                        .map(ProgramValue::UInt64),
                    MachineIntegerType::Int8
                    | MachineIntegerType::UInt8
                    | MachineIntegerType::Int16
                    | MachineIntegerType::UInt16 => ProgramValue::from_narrow_root(&rewritten),
                    MachineIntegerType::UInt32
                        if let Some((MachineIntegerType::Int32, bits)) =
                            MachineOperandView::Shared(&rewritten).written_literal_bits() =>
                    {
                        Some(ProgramValue::UInt32(
                            crate::kernel::RetainedUInt32::literal(u128::from(
                                crate::kernel::constant_u32(bits),
                            )),
                        ))
                    }
                    MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                        ProgramValue::from_word32_root(&rewritten)
                    }
                    _ => ProgramValue::from_wide_root(&rewritten),
                })
                .unwrap_or_else(|| value.clone())
        }
        ProgramValue::Float32(bits) => {
            crate::kernel::float32(substitution.bitvector(bits.old_form()))
        }
        ProgramValue::Float64(bits) => {
            crate::kernel::float64(substitution.bitvector(bits.old_form()))
        }
        ProgramValue::Pointer(pointer) => {
            ProgramValue::Pointer(substitution.pointer_value(pointer))
        }
    }
}

fn substitute_pointer_variable_in_term(term: &Term, from: Variable, to: &Address) -> Term {
    match term {
        Term::Condition(condition) => {
            Term::Condition(PointerSubstitution { from, to }.stored_condition(condition))
        }
        Term::Integer(_) => {
            crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to)
                .term(term)
        }
        Term::Bitvector32(_) | Term::PointerOffset(_) => term.clone(),
        Term::ProgramValue(value) => Term::ProgramValue(
            PointerSubstitution { from, to }
                .stored_program_value(value.value())
                .into(),
        ),
        Term::Sequence(sequence) => {
            Term::Sequence(substitute_pointer_variable_in_sequence(sequence, from, to))
        }
        Term::Algebraic(term) => Term::Algebraic(
            AlgebraicTerm {
                algebraic_type: term.old_form().algebraic_type.clone(),
                node: substitute_pointer_variable_in_algebraic_term_node(term.old_form(), from, to),
            }
            .into(),
        ),
        // A point names a place, not a term: substitution keeps it.
        Term::ArrayReadPoint(point) => Term::ArrayReadPoint(point.clone()),
        Term::ExecutionState(state) => Term::ExecutionState(Box::new(
            substitute_pointer_variable_in_execution_state(state, from, to),
        )),
    }
}

fn substitute_pointer_variable_in_algebraic_term_node(
    term: &AlgebraicTerm,
    from: Variable,
    to: &Address,
) -> AlgebraicTermNode {
    match &term.node {
        AlgebraicTermNode::Variable(variable) => AlgebraicTermNode::Variable(*variable),
        AlgebraicTermNode::MemoryLoad { point, pointer } if point.is_entry_read() => {
            AlgebraicTermNode::MemoryLoad {
                point: point.clone(),
                pointer: Box::new(substitute_pointer_variable_in_pointer(pointer, from, to)),
            }
        }
        AlgebraicTermNode::MemoryLoad {
            point: memory,
            pointer,
        } => {
            let read =
                AlgebraicTermNode::written_memory_read(memory, pointer, &term.algebraic_type);
            let mut rewrite =
                crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to);
            let rewritten = rewrite.rewrite_algebraic_read(&read);
            if rewrite.refusal().is_some() {
                return term.node.clone();
            }
            rewritten
                .and_then(|read| {
                    AlgebraicTermNode::from_written_memory_read(&read, &term.algebraic_type)
                })
                .unwrap_or_else(|| term.node.clone())
        }
        AlgebraicTermNode::Constructor { variant, fields } => AlgebraicTermNode::Constructor {
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|field| substitute_pointer_variable_in_algebraic_value(field, from, to))
                .collect(),
        },
        AlgebraicTermNode::Match { scrutinee, arms } => AlgebraicTermNode::Match {
            scrutinee: Box::new(substitute_pointer_variable_in_algebraic_term(
                scrutinee, from, to,
            )),
            arms: arms
                .iter()
                .map(|arm| AlgebraicResultMatchArm {
                    binding_names: arm.binding_names.clone(),
                    variant: arm.variant.clone(),
                    bindings: arm
                        .bindings
                        .iter()
                        .map(|binding| {
                            substitute_pointer_variable_in_algebraic_value(binding, from, to)
                        })
                        .collect(),
                    body: substitute_pointer_variable_in_algebraic_term(&arm.body, from, to),
                })
                .collect(),
        },
        AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
            AlgebraicTermNode::PureFunctionApplication {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        substitute_pointer_variable_in_pure_function_argument(argument, from, to)
                    })
                    .collect(),
            }
        }
        AlgebraicTermNode::If {
            condition,
            then_term,
            else_term,
        } => AlgebraicTermNode::If {
            condition: PointerSubstitution { from, to }.stored_condition(condition),
            then_term: Box::new(substitute_pointer_variable_in_algebraic_term(
                then_term, from, to,
            )),
            else_term: Box::new(substitute_pointer_variable_in_algebraic_term(
                else_term, from, to,
            )),
        },
    }
}

fn substitute_pointer_variable_in_algebraic_term(
    term: &AlgebraicTerm,
    from: Variable,
    to: &Address,
) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: term.algebraic_type.clone(),
        node: substitute_pointer_variable_in_algebraic_term_node(term, from, to),
    }
}

fn substitute_pointer_variable_in_condition(
    condition: &StoredConditionTerm,
    from: Variable,
    to: &Address,
) -> StoredConditionTerm {
    if let Some(answer) = condition.with_written_pointer_equality(|pair| {
        let substitution = PointerSubstitution { from, to };
        if let WrittenPointerEquality::Pointer(_) = pair {
            // Native inputs reserve the complete pair, including count carriers.
            return crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to)
                .condition(condition);
        }
        substitution.written_pointer_equality(pair)
    }) {
        return answer;
    }
    condition.clone()
}

fn substitute_pointer_variable_in_program_value(
    value: &ProgramValue,
    from: Variable,
    to: &Address,
) -> ProgramValue {
    let Term::ProgramValue(value) =
        crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to)
            .term(&Term::ProgramValue(value.clone().into()))
    else {
        unreachable!("C value rewriting preserves its carrier")
    };
    value.into()
}

fn rewrite_substitution_address(
    pointer: &Address,
    mut rewrite: crate::kernel::proof::term_rewrite::TermRewrite<'_>,
) -> Address {
    let rewritten = rewrite.address(pointer);
    if rewrite.refusal().is_some() {
        pointer.clone()
    } else {
        rewritten
    }
}

fn substitute_pointer_variable_in_pointer(
    pointer: &Address,
    from: Variable,
    to: &Address,
) -> Address {
    if matches!(&pointer.base, AddressBase::PureFunctionApplication(_)) {
        return rewrite_substitution_address(
            pointer,
            crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to),
        );
    }
    if matches!(pointer.base, AddressBase::ExternalObject(variable) if variable == from) {
        let identity = to.object_identity();
        return identity.with_offset(AddressOffset::add(
            identity.offset.clone(),
            pointer.offset.clone(),
        ));
    }
    let replaces_block = matches!(
        (&pointer.base, &to.base),
        (AddressBase::Symbolic(variable), _) | (AddressBase::FunctionSymbolic(variable), _)
            if *variable == from
    );
    let offset = pointer.offset.clone();
    if replaces_block {
        to.with_offset(AddressOffset::add(to.offset.clone(), offset))
    } else {
        pointer.clone()
    }
}

fn substitute_pointer_variable_in_program_expression(
    expression: &ProgramExpression,
    from: Variable,
    to: &Address,
) -> ProgramExpression {
    match expression {
        ProgramExpression::Value(value) => ProgramExpression::value(
            PointerSubstitution { from, to }.stored_program_value(value.value()),
        ),
        ProgramExpression::Variable(_)
        | ProgramExpression::StringLiteral(_)
        | ProgramExpression::FunctionAddress(_)
        | ProgramExpression::StepResult { .. } => expression.clone(),
        ProgramExpression::Cast {
            expression,
            target_type,
            integer_mode,
            pointee_struct,
            pointee_struct_size,
            pointee_volatile,
            pointee_constant,
            explicit_qualification,
        } => ProgramExpression::Cast {
            expression: Box::new(substitute_pointer_variable_in_program_expression(
                expression, from, to,
            )),
            target_type: *target_type,
            integer_mode: *integer_mode,
            pointee_struct: pointee_struct.clone(),
            pointee_struct_size: *pointee_struct_size,
            pointee_volatile: *pointee_volatile,
            pointee_constant: *pointee_constant,
            explicit_qualification: *explicit_qualification,
        },
        ProgramExpression::Ternary {
            condition,
            then_branch,
            else_branch,
        } => ProgramExpression::Ternary {
            condition: Box::new(substitute_pointer_variable_in_program_expression(
                condition, from, to,
            )),
            then_branch: Box::new(substitute_pointer_variable_in_program_expression(
                then_branch,
                from,
                to,
            )),
            else_branch: Box::new(substitute_pointer_variable_in_program_expression(
                else_branch,
                from,
                to,
            )),
        },
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => ProgramExpression::FloatClassification {
            expression: Box::new(substitute_pointer_variable_in_program_expression(
                expression, from, to,
            )),
            classification: *classification,
        },
        ProgramExpression::Negate(expression) => ProgramExpression::Negate(Box::new(
            substitute_pointer_variable_in_program_expression(expression, from, to),
        )),
        ProgramExpression::FloatNegate(expression) => ProgramExpression::FloatNegate(Box::new(
            substitute_pointer_variable_in_program_expression(expression, from, to),
        )),
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => ProgramExpression::EnumConstruct {
            enum_type: *enum_type,
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|field| substitute_pointer_variable_in_program_expression(field, from, to))
                .collect(),
        },
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => ProgramExpression::EnumField {
            value: Box::new(substitute_pointer_variable_in_program_expression(
                value, from, to,
            )),
            variant: variant.clone(),
            index: *index,
        },
        ProgramExpression::EnumIs { value, variant } => ProgramExpression::EnumIs {
            value: Box::new(substitute_pointer_variable_in_program_expression(
                value, from, to,
            )),
            variant: variant.clone(),
        },
        ProgramExpression::SliceLength(slice) => ProgramExpression::SliceLength(Box::new(
            substitute_pointer_variable_in_program_expression(slice, from, to),
        )),
        ProgramExpression::SliceData(slice) => ProgramExpression::SliceData(Box::new(
            substitute_pointer_variable_in_program_expression(slice, from, to),
        )),
        ProgramExpression::SliceFromRawParts { data, count } => {
            ProgramExpression::SliceFromRawParts {
                data: Box::new(substitute_pointer_variable_in_program_expression(
                    data, from, to,
                )),
                count: Box::new(substitute_pointer_variable_in_program_expression(
                    count, from, to,
                )),
            }
        }
        ProgramExpression::AddressOf(body) => ProgramExpression::AddressOf(Box::new(
            substitute_pointer_variable_in_program_expression(body, from, to),
        )),
        ProgramExpression::CheckedObjectAddress(body) => {
            ProgramExpression::CheckedObjectAddress(Box::new(
                substitute_pointer_variable_in_program_expression(body, from, to),
            ))
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(substitute_pointer_variable_in_program_expression(
                    pointer, from, to,
                )),
                bytes: *bytes,
            }
        }
        ProgramExpression::Subobject { pointer, width } => ProgramExpression::Subobject {
            pointer: Box::new(substitute_pointer_variable_in_program_expression(
                pointer, from, to,
            )),
            width: *width,
        },
        ProgramExpression::Load(body) => ProgramExpression::Load(Box::new(
            substitute_pointer_variable_in_program_expression(body, from, to),
        )),
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
            access_class,
            source,
        } => ProgramExpression::TypedLoad {
            pointer: Box::new(substitute_pointer_variable_in_program_expression(
                pointer, from, to,
            )),
            value_type: *value_type,
            volatile: *volatile,
            pointee_constant: *pointee_constant,
            access_class: access_class.clone(),
            source: source.clone(),
        },
        ProgramExpression::Not(body) | ProgramExpression::BitwiseNot(body) => {
            let body = Box::new(substitute_pointer_variable_in_program_expression(
                body, from, to,
            ));
            match expression {
                ProgramExpression::Not(_) => ProgramExpression::Not(body),
                ProgramExpression::BitwiseNot(_) => ProgramExpression::BitwiseNot(body),
                _ => unreachable!("the combined unary expression arm is exhaustive"),
            }
        }
        crate::kernel::binary_c_expression!(left, right) => {
            let left = Box::new(substitute_pointer_variable_in_program_expression(
                left, from, to,
            ));
            let right = Box::new(substitute_pointer_variable_in_program_expression(
                right, from, to,
            ));
            match expression {
                ProgramExpression::LessThan(_, _) => ProgramExpression::LessThan(left, right),
                ProgramExpression::LessEqual(_, _) => ProgramExpression::LessEqual(left, right),
                ProgramExpression::GreaterThan(_, _) => ProgramExpression::GreaterThan(left, right),
                ProgramExpression::GreaterEqual(_, _) => {
                    ProgramExpression::GreaterEqual(left, right)
                }
                ProgramExpression::Equal(_, _) => ProgramExpression::Equal(left, right),
                ProgramExpression::NotEqual(_, _) => ProgramExpression::NotEqual(left, right),
                ProgramExpression::And(_, _) => ProgramExpression::And(left, right),
                ProgramExpression::Or(_, _) => ProgramExpression::Or(left, right),
                ProgramExpression::Add(_, _) => ProgramExpression::Add(left, right),
                ProgramExpression::Subtract(_, _) => ProgramExpression::Subtract(left, right),
                ProgramExpression::Multiply(_, _) => ProgramExpression::Multiply(left, right),
                ProgramExpression::Divide(_, _) => ProgramExpression::Divide(left, right),
                ProgramExpression::Remainder(_, _) => ProgramExpression::Remainder(left, right),
                ProgramExpression::ShiftLeft(_, _) => ProgramExpression::ShiftLeft(left, right),
                ProgramExpression::RustShiftLeft(_, _) => {
                    ProgramExpression::RustShiftLeft(left, right)
                }
                ProgramExpression::ShiftRight(_, _) => ProgramExpression::ShiftRight(left, right),
                ProgramExpression::RustShiftRight(_, _) => {
                    ProgramExpression::RustShiftRight(left, right)
                }
                ProgramExpression::BitwiseAnd(_, _) => ProgramExpression::BitwiseAnd(left, right),
                ProgramExpression::BitwiseOr(_, _) => ProgramExpression::BitwiseOr(left, right),
                ProgramExpression::BitwiseXor(_, _) => ProgramExpression::BitwiseXor(left, right),
                ProgramExpression::Index(_, _) => ProgramExpression::Index(left, right),
                _ => unreachable!("the combined binary expression arm is exhaustive"),
            }
        }
    }
}

pub(crate) fn substitute_pointer_variable_in_memory(
    memory: &SymbolicMemory,
    from: Variable,
    to: &Address,
) -> SymbolicMemory {
    let substitution = PointerSubstitution { from, to };
    let mut result = SymbolicMemory {
        construction: None,
        pending_steps: None,
        retains_written_cells: memory.retains_written_cells,
        blocks: std::sync::Arc::new(
            memory
                .blocks
                .iter()
                .map(|(block, contents)| {
                    (
                        substitute_pointer_variable_in_block(block, from, to),
                        contents.clone(),
                    )
                })
                .collect(),
        ),
        cells: std::sync::Arc::new(memory.cells.map_cells(
            |pointer, value| {
                (
                    substitute_pointer_variable_in_pointer(pointer, from, to),
                    substitute_pointer_variable_in_program_value(value, from, to),
                )
            },
            |pointer, cell| {
                (
                    substitution.pointer(pointer),
                    substitution.stored_cell(cell),
                )
            },
            |_| None,
        )),
        union_cells: std::sync::Arc::new(
            memory
                .union_cells
                .iter()
                .map(|((pointer, program_type), value)| {
                    (
                        (
                            substitute_pointer_variable_in_pointer(pointer, from, to),
                            *program_type,
                        ),
                        substitution.stored_cell(value),
                    )
                })
                .collect(),
        ),
        forgotten: std::sync::Arc::new(ForgottenKnowledge {
            ended_local_blocks: memory
                .forgotten
                .ended_local_blocks
                .iter()
                .map(|block| substitute_pointer_variable_in_block(block, from, to))
                .collect(),
            ended_addressable_local_blocks: memory
                .forgotten
                .ended_addressable_local_blocks
                .iter()
                .map(|block| substitute_pointer_variable_in_block(block, from, to))
                .collect(),
            // Carried unrewritten, for the reason given in
            // `substitute_bitvector_variable_in_memory_contents`.
            forgotten_from: memory.forgotten.forgotten_from,
            join_inputs: memory.forgotten.join_inputs.clone(),
        }),
        heap: std::sync::Arc::new(HeapMemory {
            live_allocations: memory
                .heap
                .live_allocations
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        bytes.clone(),
                    )
                })
                .collect(),
            deallocated_allocations: memory
                .heap
                .deallocated_allocations
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        bytes.clone(),
                    )
                })
                .collect(),
            pending_object_classes: memory
                .heap
                .pending_object_classes
                .iter()
                .map(|(base, class)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        class.clone(),
                    )
                })
                .collect(),
            pending_allocations: memory
                .heap
                .pending_allocations
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        bytes.clone(),
                    )
                })
                .collect(),
            uninitialized_objects: memory
                .heap
                .uninitialized_objects
                .iter()
                .map(|(base, bytes)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        *bytes,
                    )
                })
                .collect(),
            uninitialized_allocations: memory
                .heap
                .uninitialized_allocations
                .iter()
                .map(|base| substitute_pointer_variable_in_pointer(base, from, to))
                .collect(),
            initialized: memory.heap.initialized.map_pointers(
                |pointer| substitute_pointer_variable_in_pointer(pointer, from, to),
                |value| substitute_pointer_variable_in_program_value(value, from, to),
            ),
            zeroed_allocations: memory
                .heap
                .zeroed_allocations
                .iter()
                .map(|base| substitute_pointer_variable_in_pointer(base, from, to))
                .collect(),
            zeroed_prefix_allocations: memory
                .heap
                .zeroed_prefix_allocations
                .iter()
                .map(|(base, prefix)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        *prefix,
                    )
                })
                .collect(),
            zeroed_pending_allocations: memory
                .heap
                .zeroed_pending_allocations
                .iter()
                .map(|base| substitute_pointer_variable_in_pointer(base, from, to))
                .collect(),
            pending_reallocations: memory
                .heap
                .pending_reallocations
                .iter()
                .map(|(base, pending)| {
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        PendingReallocation {
                            old_pointer: substitute_pointer_variable_in_pointer(
                                &pending.old_pointer,
                                from,
                                to,
                            ),
                            old_bytes: pending.old_bytes.clone(),
                            zeroed_prefix: pending.zeroed_prefix,
                            retirement_separation: pending.retirement_separation.as_ref().map(
                                |goal| {
                                    std::sync::Arc::new(substitute_pointer_variable_in_proposition(
                                        goal, from, to,
                                    ))
                                },
                            ),
                            initialized_prefix: pending.initialized_prefix.clone(),
                            copied_cells: pending
                                .copied_cells
                                .iter()
                                .map(|(offset, value)| {
                                    (
                                        offset.clone(),
                                        value.with_native_value(
                                            substitute_pointer_variable_in_program_value(
                                                value.native(),
                                                from,
                                                to,
                                            ),
                                        ),
                                    )
                                })
                                .collect(),
                        },
                    )
                })
                .collect(),
            effective_types: memory.heap.effective_types.map_entries(
                |pointer| substitute_pointer_variable_in_pointer(pointer, from, to),
                |value| substitute_pointer_variable_in_program_value(value, from, to),
            ),
        }),
    };
    result.record_diagnostic_transform(
        "substitute pointer variable",
        vec![memory.clone()],
        vec![
            ProgramValue::pointer(Address::symbolic(from)),
            ProgramValue::pointer(to.clone()),
        ],
    );
    result
}

fn substitute_pointer_variable_in_block(
    block: &AddressBase,
    from: Variable,
    to: &Address,
) -> AddressBase {
    match block {
        AddressBase::PureFunctionApplication(_) => substitute_pointer_variable_in_pointer(
            &Address::new(block.clone(), AddressOffset::constant(0)),
            from,
            to,
        )
        .base
        .clone(),
        AddressBase::ExternalObject(variable) if *variable == from => {
            to.object_identity().base.clone()
        }
        AddressBase::Symbolic(variable) | AddressBase::FunctionSymbolic(variable)
            if *variable == from =>
        {
            to.base.clone()
        }
        block => block.clone(),
    }
}

fn substitute_pointer_variable_in_spec_point(
    spec_point: &SpecPoint,
    from: Variable,
    to: &Address,
) -> SpecPoint {
    match spec_point {
        SpecPoint::Current => SpecPoint::Current,
        SpecPoint::FunctionEntry => SpecPoint::FunctionEntry,
        SpecPoint::LoopEntry => SpecPoint::LoopEntry,
        SpecPoint::At(point) => {
            SpecPoint::At(point.with_renamed_memory(crate::kernel::intern_memory(
                substitute_pointer_variable_in_memory(point.seen_memory().memory(), from, to),
            )))
        }
    }
}

fn substitute_pointer_variable_in_spec_algebraic_expression(
    expression: &SpecAlgebraicExpression,
    from: Variable,
    to: &Address,
) -> SpecAlgebraicExpression {
    let node = match &expression.node {
        SpecAlgebraicExpressionNode::ResourceField(projection) => {
            SpecAlgebraicExpressionNode::ResourceField(projection.clone())
        }
        SpecAlgebraicExpressionNode::Variable(variable) => {
            SpecAlgebraicExpressionNode::Variable(*variable)
        }
        SpecAlgebraicExpressionNode::Binding(name) => {
            SpecAlgebraicExpressionNode::Binding(name.clone())
        }
        SpecAlgebraicExpressionNode::ProgramValue(value) => {
            SpecAlgebraicExpressionNode::ProgramValue(Box::new(
                substitute_pointer_variable_in_spec_expression(value, from, to),
            ))
        }
        SpecAlgebraicExpressionNode::Constructor { variant, fields } => {
            SpecAlgebraicExpressionNode::Constructor {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|field| match field {
                        SpecAlgebraicValue::Program(field) => SpecAlgebraicValue::Program(
                            substitute_pointer_variable_in_spec_expression(field, from, to),
                        ),
                        SpecAlgebraicValue::Integer(field) => {
                            SpecAlgebraicValue::Integer(field.clone())
                        }
                        SpecAlgebraicValue::Algebraic(field) => SpecAlgebraicValue::Algebraic(
                            substitute_pointer_variable_in_spec_algebraic_expression(
                                field, from, to,
                            ),
                        ),
                    })
                    .collect(),
            }
        }
        SpecAlgebraicExpressionNode::Match { scrutinee, arms } => {
            SpecAlgebraicExpressionNode::Match {
                scrutinee: Box::new(substitute_pointer_variable_in_spec_algebraic_expression(
                    scrutinee, from, to,
                )),
                arms: arms
                    .iter()
                    .map(|arm| SpecAlgebraicResultMatchArm {
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        binding_types: arm.binding_types.clone(),
                        binding_variables: arm.binding_variables.clone(),
                        body: Box::new(substitute_pointer_variable_in_spec_algebraic_expression(
                            &arm.body, from, to,
                        )),
                    })
                    .collect(),
            }
        }
        SpecAlgebraicExpressionNode::PureFunctionApplication { name, arguments } => {
            SpecAlgebraicExpressionNode::PureFunctionApplication {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        substitute_pointer_variable_in_spec_function_argument(argument, from, to)
                    })
                    .collect(),
            }
        }
        SpecAlgebraicExpressionNode::If {
            condition,
            then_branch,
            else_branch,
        } => SpecAlgebraicExpressionNode::If {
            condition: Box::new(substitute_pointer_variable_in_spec_proposition(
                condition, from, to,
            )),
            then_branch: Box::new(substitute_pointer_variable_in_spec_algebraic_expression(
                then_branch,
                from,
                to,
            )),
            else_branch: Box::new(substitute_pointer_variable_in_spec_algebraic_expression(
                else_branch,
                from,
                to,
            )),
        },
    };
    SpecAlgebraicExpression {
        algebraic_type: expression.algebraic_type.clone(),
        node,
    }
}

fn substitute_pointer_variable_in_spec_expression(
    expression: &SpecExpression,
    from: Variable,
    to: &Address,
) -> SpecExpression {
    match expression {
        SpecExpression::ObjectAddress(address) => {
            SpecExpression::ObjectAddress(Box::new(address.with_base(
                substitute_pointer_variable_in_spec_expression(&address.base, from, to),
            )))
        }
        SpecExpression::ResourceField { .. } => expression.clone(),
        SpecExpression::IntegerToMachine { value, destination } => {
            SpecExpression::IntegerToMachine {
                value: Box::new(substitute_pointer_variable_in_spec_integer(value, from, to)),
                destination: *destination,
            }
        }
        SpecExpression::Value(value) => SpecExpression::value(
            PointerSubstitution { from, to }.stored_program_value(value.value()),
        ),
        SpecExpression::AlgebraicMatch { scrutinee, arms } => SpecExpression::AlgebraicMatch {
            scrutinee: Box::new(substitute_pointer_variable_in_spec_algebraic_expression(
                scrutinee, from, to,
            )),
            arms: arms
                .iter()
                .map(|arm| SpecAlgebraicMatchArm {
                    variant: arm.variant.clone(),
                    bindings: arm.bindings.clone(),
                    binding_types: arm.binding_types.clone(),
                    body: substitute_pointer_variable_in_spec_expression(&arm.body, from, to),
                })
                .collect(),
        },
        SpecExpression::ProgramExpression(expression) => SpecExpression::ProgramExpression(
            substitute_pointer_variable_in_program_expression(expression, from, to),
        ),
        SpecExpression::CountedResourceCount { name, arguments } => {
            SpecExpression::CountedResourceCount {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        argument.as_ref().map(|argument| {
                            substitute_pointer_variable_in_spec_expression(argument, from, to)
                        })
                    })
                    .collect(),
            }
        }
        crate::kernel::binary_spec_expression!(left, right) => {
            let left = Box::new(substitute_pointer_variable_in_spec_expression(
                left, from, to,
            ));
            let right = Box::new(substitute_pointer_variable_in_spec_expression(
                right, from, to,
            ));
            match expression {
                SpecExpression::Add(_, _) => SpecExpression::Add(left, right),
                SpecExpression::Subtract(_, _) => SpecExpression::Subtract(left, right),
                SpecExpression::Multiply(_, _) => SpecExpression::Multiply(left, right),
                SpecExpression::Divide(_, _) => SpecExpression::Divide(left, right),
                SpecExpression::Remainder(_, _) => SpecExpression::Remainder(left, right),
                SpecExpression::ShiftLeft(_, _) => SpecExpression::ShiftLeft(left, right),
                SpecExpression::RustShiftLeft(_, _) => SpecExpression::RustShiftLeft(left, right),
                SpecExpression::ShiftRight(_, _) => SpecExpression::ShiftRight(left, right),
                SpecExpression::RustShiftRight(_, _) => SpecExpression::RustShiftRight(left, right),
                SpecExpression::BitwiseAnd(_, _) => SpecExpression::BitwiseAnd(left, right),
                SpecExpression::BitwiseOr(_, _) => SpecExpression::BitwiseOr(left, right),
                SpecExpression::BitwiseXor(_, _) => SpecExpression::BitwiseXor(left, right),
                _ => unreachable!("the combined spec binary arm is exhaustive"),
            }
        }
        SpecExpression::Negate(expression) => SpecExpression::Negate(Box::new(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        )),
        SpecExpression::BitwiseNot(expression) => SpecExpression::BitwiseNot(Box::new(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        )),
        SpecExpression::Cast(expression, target_type) => SpecExpression::Cast(
            Box::new(substitute_pointer_variable_in_spec_expression(
                expression, from, to,
            )),
            *target_type,
        ),
        SpecExpression::NarrowArithmetic(expression, format) => SpecExpression::NarrowArithmetic(
            Box::new(substitute_pointer_variable_in_spec_expression(
                expression, from, to,
            )),
            *format,
        ),
        SpecExpression::PointerCoercion(expression, target_type) => {
            SpecExpression::PointerCoercion(
                Box::new(substitute_pointer_variable_in_spec_expression(
                    expression, from, to,
                )),
                *target_type,
            )
        }
        SpecExpression::SliceLength(slice) => SpecExpression::SliceLength(Box::new(
            substitute_pointer_variable_in_spec_expression(slice, from, to),
        )),
        SpecExpression::SliceData(slice) => SpecExpression::SliceData(Box::new(
            substitute_pointer_variable_in_spec_expression(slice, from, to),
        )),
        SpecExpression::SliceFromRawParts { data, count } => SpecExpression::SliceFromRawParts {
            data: Box::new(substitute_pointer_variable_in_spec_expression(
                data, from, to,
            )),
            count: Box::new(substitute_pointer_variable_in_spec_expression(
                count, from, to,
            )),
        },
        SpecExpression::PointerWithAddress { pointer, address } => {
            SpecExpression::PointerWithAddress {
                pointer: Box::new(substitute_pointer_variable_in_spec_expression(
                    pointer, from, to,
                )),
                address: Box::new(substitute_pointer_variable_in_spec_expression(
                    address, from, to,
                )),
            }
        }
        SpecExpression::If {
            condition,
            then_branch,
            else_branch,
        } => SpecExpression::If {
            condition: Box::new(substitute_pointer_variable_in_spec_proposition(
                condition, from, to,
            )),
            then_branch: Box::new(substitute_pointer_variable_in_spec_expression(
                then_branch,
                from,
                to,
            )),
            else_branch: Box::new(substitute_pointer_variable_in_spec_expression(
                else_branch,
                from,
                to,
            )),
        },
        SpecExpression::Requires { requirement, value } => SpecExpression::Requires {
            requirement: Box::new(substitute_pointer_variable_in_spec_proposition(
                requirement,
                from,
                to,
            )),
            value: Box::new(substitute_pointer_variable_in_spec_expression(
                value, from, to,
            )),
        },
        SpecExpression::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => SpecExpression::RangeFold {
            start: Box::new(substitute_pointer_variable_in_spec_expression(
                start, from, to,
            )),
            end: Box::new(substitute_pointer_variable_in_spec_expression(
                end, from, to,
            )),
            initial: Box::new(substitute_pointer_variable_in_spec_expression(
                initial, from, to,
            )),
            accumulator: accumulator.clone(),
            item: item.clone(),
            body: Box::new(substitute_pointer_variable_in_spec_expression(
                body, from, to,
            )),
        },
        SpecExpression::Let { name, value, body } => SpecExpression::Let {
            name: name.clone(),
            value: Box::new(substitute_pointer_variable_in_spec_expression(
                value, from, to,
            )),
            body: Box::new(substitute_pointer_variable_in_spec_expression(
                body, from, to,
            )),
        },
        SpecExpression::PureFunctionApplication {
            name,
            arguments,
            result_type,
            pointer_result,
            result_object_class,
        } => SpecExpression::PureFunctionApplication {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| {
                    substitute_pointer_variable_in_spec_function_argument(argument, from, to)
                })
                .collect(),
            result_type: *result_type,
            pointer_result: pointer_result.clone(),
            result_object_class: result_object_class.clone(),
        },
        SpecExpression::LoopEntryState(expression) => SpecExpression::LoopEntryState(Box::new(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        )),
        SpecExpression::Subobject { pointer, width } => SpecExpression::Subobject {
            pointer: Box::new(substitute_pointer_variable_in_spec_expression(
                pointer, from, to,
            )),
            width: *width,
        },
        SpecExpression::PointerOffset {
            pointer,
            elements,
            byte_width,
        } => SpecExpression::PointerOffset {
            pointer: Box::new(substitute_pointer_variable_in_spec_expression(
                pointer, from, to,
            )),
            elements: Box::new(substitute_pointer_variable_in_spec_expression(
                elements, from, to,
            )),
            byte_width: *byte_width,
        },
        SpecExpression::AggregateFieldValue {
            parameter,
            pointer,
            value_type,
        } => SpecExpression::AggregateFieldValue {
            parameter: parameter.clone(),
            pointer: Box::new(substitute_pointer_variable_in_spec_expression(
                pointer, from, to,
            )),
            value_type: *value_type,
        },
        SpecExpression::MemoryLoad {
            point: memory,
            pointer,
            value_type,
            exact,
        } => SpecExpression::MemoryLoad {
            point: substitute_pointer_variable_in_spec_point(memory, from, to),
            pointer: Box::new(substitute_pointer_variable_in_spec_expression(
                pointer, from, to,
            )),
            value_type: *value_type,
            exact: *exact,
        },
    }
}

fn substitute_pointer_variable_in_spec_function_argument(
    argument: &SpecPureFunctionArgument,
    from: Variable,
    to: &Address,
) -> SpecPureFunctionArgument {
    match argument {
        SpecPureFunctionArgument::ObjectPointer {
            argument,
            object_class,
        } => SpecPureFunctionArgument::ObjectPointer {
            argument: Box::new(substitute_pointer_variable_in_spec_function_argument(
                argument, from, to,
            )),
            object_class: object_class.clone(),
        },
        SpecPureFunctionArgument::Integer(value) => SpecPureFunctionArgument::Integer(
            substitute_pointer_variable_in_spec_integer(value, from, to),
        ),
        SpecPureFunctionArgument::Value(expression) => SpecPureFunctionArgument::Value(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        ),
        SpecPureFunctionArgument::Algebraic(expression) => SpecPureFunctionArgument::Algebraic(
            substitute_pointer_variable_in_spec_algebraic_expression(expression, from, to),
        ),
        SpecPureFunctionArgument::ArrayRef {
            point: memory,
            pointer,
            element_type,
        } => SpecPureFunctionArgument::ArrayRef {
            point: memory
                .as_ref()
                .map(|memory| substitute_pointer_variable_in_spec_point(memory, from, to)),
            pointer: substitute_pointer_variable_in_spec_expression(pointer, from, to),
            element_type: *element_type,
        },
    }
}

fn substitute_pointer_variable_in_spec_integer(
    expression: &SpecIntegerExpression,
    from: Variable,
    to: &Address,
) -> SpecIntegerExpression {
    match expression {
        SpecIntegerExpression::ResourceField(_) => expression.clone(),
        SpecIntegerExpression::AlgebraicMatch { scrutinee, arms } => {
            SpecIntegerExpression::AlgebraicMatch {
                scrutinee: Box::new(substitute_pointer_variable_in_spec_algebraic_expression(
                    scrutinee, from, to,
                )),
                arms: arms
                    .iter()
                    .map(|arm| SpecIntegerMatchArm {
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        binding_types: arm.binding_types.clone(),
                        binding_variables: arm.binding_variables.clone(),
                        body: Box::new(substitute_pointer_variable_in_spec_integer(
                            &arm.body, from, to,
                        )),
                    })
                    .collect(),
            }
        }
        SpecIntegerExpression::PureFunctionApplication { name, arguments } => {
            SpecIntegerExpression::PureFunctionApplication {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        substitute_pointer_variable_in_spec_function_argument(argument, from, to)
                    })
                    .collect(),
            }
        }
        SpecIntegerExpression::Term(term) => {
            let Term::Integer(term) =
                crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to)
                    .term(&Term::Integer(term.to_stored()))
            else {
                unreachable!()
            };
            SpecIntegerExpression::Term(term.into_shared().into())
        }
        SpecIntegerExpression::If {
            condition,
            then_branch,
            else_branch,
        } => SpecIntegerExpression::If {
            condition: Box::new(substitute_pointer_variable_in_spec_proposition(
                condition, from, to,
            )),
            then_branch: Box::new(substitute_pointer_variable_in_spec_integer(
                then_branch,
                from,
                to,
            )),
            else_branch: Box::new(substitute_pointer_variable_in_spec_integer(
                else_branch,
                from,
                to,
            )),
        },
        SpecIntegerExpression::FromMachine(value) => SpecIntegerExpression::FromMachine(Box::new(
            substitute_pointer_variable_in_spec_expression(value, from, to),
        )),
        SpecIntegerExpression::Negate(value) => SpecIntegerExpression::Negate(Box::new(
            substitute_pointer_variable_in_spec_integer(value, from, to),
        )),
        SpecIntegerExpression::Add(left, right) => SpecIntegerExpression::Add(
            Box::new(substitute_pointer_variable_in_spec_integer(left, from, to)),
            Box::new(substitute_pointer_variable_in_spec_integer(right, from, to)),
        ),
        SpecIntegerExpression::Subtract(left, right) => SpecIntegerExpression::Subtract(
            Box::new(substitute_pointer_variable_in_spec_integer(left, from, to)),
            Box::new(substitute_pointer_variable_in_spec_integer(right, from, to)),
        ),
        SpecIntegerExpression::TruncatingQuotient(left, right) => {
            SpecIntegerExpression::TruncatingQuotient(
                Box::new(substitute_pointer_variable_in_spec_integer(left, from, to)),
                Box::new(substitute_pointer_variable_in_spec_integer(right, from, to)),
            )
        }
        SpecIntegerExpression::TruncatingRemainder(left, right) => {
            SpecIntegerExpression::TruncatingRemainder(
                Box::new(substitute_pointer_variable_in_spec_integer(left, from, to)),
                Box::new(substitute_pointer_variable_in_spec_integer(right, from, to)),
            )
        }
        SpecIntegerExpression::Multiply(left, right) => SpecIntegerExpression::Multiply(
            Box::new(substitute_pointer_variable_in_spec_integer(left, from, to)),
            Box::new(substitute_pointer_variable_in_spec_integer(right, from, to)),
        ),
        SpecIntegerExpression::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
            names,
        } => {
            let index = match index {
                SpecIntegerRangeFoldIndex::Int32 { start, end } => {
                    SpecIntegerRangeFoldIndex::Int32 {
                        start: Box::new(substitute_pointer_variable_in_spec_expression(
                            start, from, to,
                        )),
                        end: Box::new(substitute_pointer_variable_in_spec_expression(
                            end, from, to,
                        )),
                    }
                }
                SpecIntegerRangeFoldIndex::UInt64 { start, end } => {
                    SpecIntegerRangeFoldIndex::UInt64 {
                        start: Box::new(substitute_pointer_variable_in_spec_expression(
                            start, from, to,
                        )),
                        end: Box::new(substitute_pointer_variable_in_spec_expression(
                            end, from, to,
                        )),
                    }
                }
                SpecIntegerRangeFoldIndex::Integer { start, end } => {
                    SpecIntegerRangeFoldIndex::Integer {
                        start: Box::new(substitute_pointer_variable_in_spec_integer(
                            start, from, to,
                        )),
                        end: Box::new(substitute_pointer_variable_in_spec_integer(end, from, to)),
                    }
                }
            };
            SpecIntegerExpression::RangeFold {
                index,
                initial: Box::new(substitute_pointer_variable_in_spec_integer(
                    initial, from, to,
                )),
                accumulator: *accumulator,
                item: *item,
                body: Box::new(substitute_pointer_variable_in_spec_integer(body, from, to)),
                names: names.clone(),
            }
        }
    }
}

fn substitute_pointer_variable_in_spec_proposition(
    proposition: &SpecProposition,
    from: Variable,
    to: &Address,
) -> SpecProposition {
    match proposition {
        SpecProposition::Truth(value) => SpecProposition::Truth(*value),
        SpecProposition::ForAllInteger {
            name,
            variable,
            body,
        } => SpecProposition::ForAllInteger {
            name: name.clone(),
            variable: *variable,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ForAllAlgebraic {
            name,
            variable,
            algebraic_type,
            body,
        } => SpecProposition::ForAllAlgebraic {
            name: name.clone(),
            variable: *variable,
            algebraic_type: algebraic_type.clone(),
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::IntegerComparison {
            left,
            operator,
            right,
        } => SpecProposition::IntegerComparison {
            left: substitute_pointer_variable_in_spec_integer(left, from, to),
            operator: *operator,
            right: substitute_pointer_variable_in_spec_integer(right, from, to),
        },
        SpecProposition::AlgebraicComparison { left, equal, right } => {
            SpecProposition::AlgebraicComparison {
                left: substitute_pointer_variable_in_spec_algebraic_expression(left, from, to),
                equal: *equal,
                right: substitute_pointer_variable_in_spec_algebraic_expression(right, from, to),
            }
        }
        SpecProposition::SequenceMembership { element, sequence } => {
            SpecProposition::SequenceMembership {
                element: substitute_pointer_variable_in_spec_expression(element, from, to),
                sequence: substitute_pointer_variable_in_spec_sequence(sequence, from, to),
            }
        }
        SpecProposition::SequenceComparison { left, equal, right } => {
            SpecProposition::SequenceComparison {
                left: substitute_pointer_variable_in_spec_sequence(left, from, to),
                equal: *equal,
                right: substitute_pointer_variable_in_spec_sequence(right, from, to),
            }
        }
        SpecProposition::Comparison {
            left,
            operator,
            right,
        } => SpecProposition::Comparison {
            left: substitute_pointer_variable_in_spec_expression(left, from, to),
            operator: *operator,
            right: substitute_pointer_variable_in_spec_expression(right, from, to),
        },
        SpecProposition::FloatClassification {
            expression,
            classification,
        } => SpecProposition::FloatClassification {
            expression: substitute_pointer_variable_in_spec_expression(expression, from, to),
            classification: *classification,
        },
        SpecProposition::And(left, right) => SpecProposition::And(
            Box::new(substitute_pointer_variable_in_spec_proposition(
                left, from, to,
            )),
            Box::new(substitute_pointer_variable_in_spec_proposition(
                right, from, to,
            )),
        ),
        SpecProposition::Or(left, right) => SpecProposition::Or(
            Box::new(substitute_pointer_variable_in_spec_proposition(
                left, from, to,
            )),
            Box::new(substitute_pointer_variable_in_spec_proposition(
                right, from, to,
            )),
        ),
        SpecProposition::Not(body) => SpecProposition::Not(Box::new(
            substitute_pointer_variable_in_spec_proposition(body, from, to),
        )),
        SpecProposition::Implies(left, right) => SpecProposition::Implies(
            Box::new(substitute_pointer_variable_in_spec_proposition(
                left, from, to,
            )),
            Box::new(substitute_pointer_variable_in_spec_proposition(
                right, from, to,
            )),
        ),
        SpecProposition::ForAllMachineInteger {
            name,
            variable,
            integer_type,
            body,
        } => SpecProposition::ForAllMachineInteger {
            name: name.clone(),
            variable: *variable,
            integer_type: *integer_type,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ForAllInt32 {
            name,
            variable,
            body,
        } => SpecProposition::ForAllInt32 {
            name: name.clone(),
            variable: *variable,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ForAllPointer {
            name,
            variable,
            program_type,
            body,
        } => SpecProposition::ForAllPointer {
            name: name.clone(),
            variable: *variable,
            program_type: *program_type,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ExistsInteger {
            name,
            variable,
            body,
        } => SpecProposition::ExistsInteger {
            name: name.clone(),
            variable: *variable,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ExistsAlgebraic {
            name,
            variable,
            algebraic_type,
            body,
        } => SpecProposition::ExistsAlgebraic {
            name: name.clone(),
            variable: *variable,
            algebraic_type: algebraic_type.clone(),
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ExistsMachineInteger {
            name,
            variable,
            integer_type,
            body,
        } => SpecProposition::ExistsMachineInteger {
            name: name.clone(),
            variable: *variable,
            integer_type: *integer_type,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ExistsInt32 {
            name,
            variable,
            body,
        } => SpecProposition::ExistsInt32 {
            name: name.clone(),
            variable: *variable,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::ExistsPointer {
            name,
            variable,
            program_type,
            body,
        } => SpecProposition::ExistsPointer {
            name: name.clone(),
            variable: *variable,
            program_type: *program_type,
            body: Box::new(substitute_pointer_variable_in_spec_proposition(
                body, from, to,
            )),
        },
        SpecProposition::Predicate {
            name,
            arguments,
            resource_state_dependent,
            resource_snapshot,
        } => SpecProposition::Predicate {
            resource_state_dependent: *resource_state_dependent,
            resource_snapshot: resource_snapshot.clone(),
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| match argument {
                    SpecPredicateArgument::Algebraic(value) => SpecPredicateArgument::Algebraic(
                        substitute_pointer_variable_in_spec_algebraic_expression(value, from, to),
                    ),
                    SpecPredicateArgument::Value(expression) => SpecPredicateArgument::Value(
                        substitute_pointer_variable_in_spec_expression(expression, from, to),
                    ),
                    SpecPredicateArgument::ArrayRef {
                        point: memory,
                        pointer,
                    } => SpecPredicateArgument::ArrayRef {
                        point: substitute_pointer_variable_in_spec_point(memory, from, to),
                        pointer: substitute_pointer_variable_in_spec_expression(pointer, from, to),
                    },
                })
                .collect(),
        },
        SpecProposition::ResourceSeparate { left, right } => SpecProposition::ResourceSeparate {
            left: substitute_pointer_variable_in_spec_resource(left, from, to),
            right: substitute_pointer_variable_in_spec_resource(right, from, to),
        },
        SpecProposition::ResourceViewable {
            point: memory,
            resource,
        } => SpecProposition::ResourceViewable {
            point: substitute_pointer_variable_in_spec_point(memory, from, to),
            resource: substitute_pointer_variable_in_spec_resource(resource, from, to),
        },
        SpecProposition::ResourceContains { parent, child } => SpecProposition::ResourceContains {
            parent: substitute_pointer_variable_in_spec_resource(parent, from, to),
            child: substitute_pointer_variable_in_spec_resource(child, from, to),
        },
        SpecProposition::MemoryLoadable {
            point: memory,
            base,
            start,
            end,
            element_width,
        } => SpecProposition::MemoryLoadable {
            point: substitute_pointer_variable_in_spec_point(memory, from, to),
            base: substitute_pointer_variable_in_spec_expression(base, from, to),
            start: substitute_pointer_variable_in_spec_expression(start, from, to),
            end: substitute_pointer_variable_in_spec_expression(end, from, to),
            element_width: *element_width,
        },
        SpecProposition::MutexHeld(expression) => SpecProposition::MutexHeld(Box::new(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        )),
        SpecProposition::Defined(expression) => SpecProposition::Defined(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        ),
        SpecProposition::OperationDefined(expression) => SpecProposition::OperationDefined(
            substitute_pointer_variable_in_spec_expression(expression, from, to),
        ),
    }
}

fn substitute_pointer_variable_in_spec_sequence(
    sequence: &SpecSequenceExpression,
    from: Variable,
    to: &Address,
) -> SpecSequenceExpression {
    match sequence {
        SpecSequenceExpression::Literal(elements) => SpecSequenceExpression::Literal(
            elements
                .iter()
                .map(|element| substitute_pointer_variable_in_spec_expression(element, from, to))
                .collect(),
        ),
        SpecSequenceExpression::Concat(left, right) => SpecSequenceExpression::Concat(
            Box::new(substitute_pointer_variable_in_spec_sequence(left, from, to)),
            Box::new(substitute_pointer_variable_in_spec_sequence(
                right, from, to,
            )),
        ),
    }
}

fn substitute_pointer_variable_in_spec_resource(
    resource: &SpecResource,
    from: Variable,
    to: &Address,
) -> SpecResource {
    match resource {
        SpecResource::Star(a, b) => SpecResource::Star(
            Box::new(substitute_pointer_variable_in_spec_resource(a, from, to)),
            Box::new(substitute_pointer_variable_in_spec_resource(b, from, to)),
        ),
        SpecResource::Instance { .. } | SpecResource::Value(_) => resource.clone(),
        SpecResource::Memory {
            base,
            start,
            end,
            element_width,
        } => SpecResource::Memory {
            base: substitute_pointer_variable_in_spec_expression(base, from, to),
            start: substitute_pointer_variable_in_spec_expression(start, from, to),
            end: substitute_pointer_variable_in_spec_expression(end, from, to),
            element_width: *element_width,
        },
        SpecResource::Composite { name, arguments } => SpecResource::Composite {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_pointer_variable_in_spec_expression(argument, from, to))
                .collect(),
        },
        SpecResource::Token { name, arguments } => SpecResource::Token {
            name: name.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_pointer_variable_in_spec_expression(argument, from, to))
                .collect(),
        },
        SpecResource::Iterated {
            projection,
            arguments,
            point,
        } => SpecResource::Iterated {
            projection: projection.clone(),
            arguments: arguments
                .iter()
                .map(|argument| substitute_pointer_variable_in_spec_expression(argument, from, to))
                .collect(),
            point: point.clone(),
        },
        SpecResource::MutexGuard { mutex, at_entry } => SpecResource::MutexGuard {
            mutex: Box::new(substitute_pointer_variable_in_spec_expression(
                mutex, from, to,
            )),
            at_entry: *at_entry,
        },
        SpecResource::MutexLive { mutex, at_entry } => SpecResource::MutexLive {
            mutex: Box::new(substitute_pointer_variable_in_spec_expression(
                mutex, from, to,
            )),
            at_entry: *at_entry,
        },
        SpecResource::PopulationAuthority {
            family,
            anchor,
            schema,
            population_arity,
        } => SpecResource::PopulationAuthority {
            family: family.clone(),
            anchor: Box::new(substitute_pointer_variable_in_spec_expression(
                anchor, from, to,
            )),
            schema: schema.clone(),
            population_arity: *population_arity,
        },
    }
}

#[cfg(test)]
mod pointee_const_return_tests {
    use super::*;

    #[test]
    fn pointee_const_return_value_substitution_preserves_qualifiers_and_identity() {
        let value = ProgramValue::typed_pointer(
            Address::symbolic(Variable(918)),
            ProgramType::Int32Pointer,
        );
        assert_eq!(
            substitute_bitvector_variable_in_program_value(
                &value,
                Variable(919),
                &OldMachineTerm::constant(0)
            ),
            value
        );
        assert_eq!(
            substitute_pointer_variable_in_program_value(&value, Variable(919), &Address::null()),
            value
        );
        let replaced =
            substitute_pointer_variable_in_program_value(&value, Variable(918), &Address::null());
        assert!(matches!(replaced, ProgramValue::Pointer(pointer)
            if pointer.is_null()));
    }

    #[test]
    fn pointee_const_return_survives_both_substitutions() {
        let function = ProgramFunction::new(
            ProgramType::UInt8Pointer,
            "text",
            Vec::new(),
            program_return(crate::kernel::program_expression::int32_literal(0)),
        )
        .with_return_pointee_constant(true);
        assert!(
            substitute_bitvector_variable_in_program_function(
                &function,
                Variable(914),
                &OldMachineTerm::constant(0),
            )
            .return_pointee_is_constant()
        );
        assert!(
            substitute_pointer_variable_in_program_function(
                &function,
                Variable(914),
                &Address::symbolic(Variable(915)),
            )
            .return_pointee_is_constant()
        );
    }
}

#[cfg(test)]
mod integer_to_machine_substitution_tests {
    use super::*;

    #[test]
    fn stored_conversion_substitution_preserves_destination_and_observation_widths() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(709);
        let destination = MachineIntegerType::UInt8;
        let observation = MachineIntegerType::Int64;
        let integer = OldMachineTerm::IntegerToMachine {
            value: IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int32,
                OldMachineTerm::var(from),
            ))
            .into(),
            destination,
        };
        let boolean = OldMachineTerm::bool_cast_stored(
            destination,
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&OldMachineTerm::var(from), &OldMachineTerm::constant(7)],
            ),
        );
        for native in [integer, boolean] {
            let root = KernelTermImport::default().machine(observation, &native);
            let term = Term::Bitvector32(
                StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).unwrap(),
            );
            for to in [
                OldMachineTerm::var(Variable(710)),
                OldMachineTerm::constant(7),
            ] {
                let expected = substitute_bitvector_variable(&native, from, &to);
                let Term::Bitvector32(result) =
                    substitute_bitvector_variable_in_term(&term, from, &to)
                else {
                    unreachable!()
                };
                let shared = result.root().expect("retained result");
                assert_eq!(shared.ty(), root.ty());
                assert_eq!(
                    crate::kernel::KernelTermExport::machine(shared).unwrap(),
                    expected
                );
                assert!(!root.has_cached_native_argument());
            }
        }
    }

    #[test]
    fn integer_to_machine_substitution_descends_math_payload_and_keeps_destination() {
        let payload = crate::kernel::SharedIntegerTerm::from(IntegerTerm::Machine(
            crate::kernel::SharedMachineIntegerTerm::intern(
                crate::kernel::MachineIntegerType::Int32,
                OldMachineTerm::var(Variable(701)),
            ),
        ));
        let term = OldMachineTerm::IntegerToMachine {
            value: payload.clone(),
            destination: crate::kernel::MachineIntegerType::UInt32,
        };
        let replaced = substitute_bitvector_variable(
            &term,
            Variable(701),
            &OldMachineTerm::var(Variable(702)),
        );
        let OldMachineTerm::IntegerToMachine { value, destination } = replaced else {
            panic!("substitution changed the carrier shape")
        };
        assert_eq!(destination, crate::kernel::MachineIntegerType::UInt32);
        assert!(matches!(value.as_ref(), IntegerTerm::Machine(machine)
            if machine.ty() == crate::kernel::MachineIntegerType::Int32
                && machine.value() == &OldMachineTerm::var(Variable(702))));
    }

    #[test]
    fn integer_to_machine_substitution_reuses_unchanged_shared_payload() {
        let payload = crate::kernel::SharedIntegerTerm::from(IntegerTerm::Variable(Variable(703)));
        let term = OldMachineTerm::IntegerToMachine {
            value: payload.clone(),
            destination: crate::kernel::MachineIntegerType::Int32,
        };
        let replaced =
            substitute_bitvector_variable(&term, Variable(704), &OldMachineTerm::constant(0));
        let OldMachineTerm::IntegerToMachine { value, .. } = replaced else {
            panic!("substitution changed the carrier shape")
        };
        assert_eq!(value.id(), payload.id());
    }
}

#[cfg(test)]
mod machine_integer_pointer_substitution_tests {
    use super::*;

    #[test]
    fn pointer_substitution_reaches_integer_observations_and_composes_offsets() {
        let binder = Variable(610);
        let source = Address::new(AddressBase::Symbolic(binder), AddressOffset::constant(8));
        let replacement = Address::new(
            AddressBase::Symbolic(Variable(611)),
            AddressOffset::constant(4),
        );
        let expected = replacement.with_offset(AddressOffset::constant(12));
        let bits = OldMachineTerm::IntegerAddress(
            Box::new(source.clone()),
            crate::kernel::AddressObjectClass::NONE,
        );
        let term =
            IntegerTerm::from_machine(crate::kernel::MachineIntegerType::UInt64, bits.clone())
                .unwrap();
        let proposition = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal
                .condition(term, IntegerTerm::constant_i64(0)),
            true,
        );
        let rewritten =
            substitute_pointer_variable_in_proposition(&proposition, binder, &replacement);
        let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) =
            &rewritten.written_integer_comparison()
        else {
            panic!("unexpected proposition")
        };
        let IntegerTerm::Machine(observation) = left.as_ref() else {
            panic!("missing observation")
        };
        assert_eq!(
            observation.value(),
            &OldMachineTerm::IntegerAddress(
                Box::new(expected.clone()),
                crate::kernel::AddressObjectClass::NONE
            )
        );

        let spec = SpecProposition::IntegerComparison {
            left: SpecIntegerExpression::FromMachine(Box::new(SpecExpression::value(
                ProgramValue::UInt64(
                    RetainedUInt64::from_operator_result(KernelTerm::rewritten_integer_address(
                        MachineIntegerType::UInt64,
                        &source,
                        None,
                    ))
                    .expect("written UInt64 address"),
                ),
            ))),
            operator: IntegerComparisonOperator::Equal,
            right: SpecIntegerExpression::Term(IntegerTerm::constant_i64(0).into()),
        };
        let rewritten =
            substitute_pointer_variable_in_spec_proposition(&spec, binder, &replacement);
        let SpecProposition::IntegerComparison {
            left: SpecIntegerExpression::FromMachine(value),
            ..
        } = rewritten
        else {
            panic!("unexpected spec proposition")
        };
        assert_eq!(
            *value,
            SpecExpression::value(ProgramValue::UInt64(
                RetainedUInt64::from_operator_result(KernelTerm::rewritten_integer_address(
                    MachineIntegerType::UInt64,
                    &expected,
                    None,
                ))
                .expect("written UInt64 address"),
            ))
        );
    }
}

#[cfg(test)]
mod integer_function_traversal_tests {
    use super::*;

    #[test]
    fn integer_applications_rewrite_program_and_nested_integer_arguments() {
        let from = Variable(817);
        let machine = OldMachineTerm::var(from);
        let make = |machine: OldMachineTerm| {
            IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
                "observed".into(),
                vec![
                    PureFunctionArgument::Value(crate::kernel::int32(machine.clone())),
                    PureFunctionArgument::Integer(
                        IntegerTerm::from_machine(MachineIntegerType::Int32, machine)
                            .unwrap()
                            .into(),
                    ),
                ],
            ))
        };
        let original = make(machine);
        let expected = make(OldMachineTerm::var(Variable(818)));
        assert_eq!(
            substitute_bitvector_variable_in_integer(
                &original,
                from,
                &OldMachineTerm::var(Variable(818))
            ),
            expected
        );
        assert_eq!(
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits(
                &OldMachineTerm::var(from),
                &OldMachineTerm::var(Variable(818))
            )
            .term(&Term::Integer(original.into())),
            Term::Integer(expected.into())
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/substitution/integer_function_traversal_tests.rs"
        );
    }
}

#[cfg(test)]
mod integer_match_substitution_scope_tests {
    use super::*;

    #[test]
    fn shared_integer_operands_collect_bound_variables_from_their_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = IntegerTerm::Variable(Variable(996_491));
        let y = IntegerTerm::Variable(Variable(996_492));
        let fold = IntegerTerm::RangeFold {
            index: crate::kernel::IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::Constant(0.into()).into(),
                end: y.clone().into(),
            },
            initial: x.clone().into(),
            accumulator: Variable(996_493),
            item: Variable(996_494),
            body: IntegerTerm::Add(
                IntegerTerm::Variable(Variable(996_493)).into(),
                IntegerTerm::Variable(Variable(996_495)).into(),
            )
            .into(),
        };
        let native = IntegerTerm::Add(
            IntegerTerm::Negate(x.into()).into(),
            IntegerTerm::Multiply(fold.into(), y.into()).into(),
        );
        let mut expected = BTreeSet::new();
        collect_integer_bound_variables(&native, &mut expected);
        assert_eq!(
            expected,
            BTreeSet::from([Variable(996_491), Variable(996_492), Variable(996_495)])
        );
        let shared = SharedIntegerTerm::from(native);
        let mut actual = BTreeSet::new();
        collect_shared_integer_bound_variables(&shared, &mut actual);
        assert_eq!(actual, expected);
    }

    #[test]
    fn algebraic_call_arguments_collect_bound_variables_without_algebraic_export() {
        use crate::kernel::{KernelMatch, KernelTermExport};

        let _session = crate::kernel::VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(vec![]).algebraic_type;
        let variable = |id| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(id)),
        };
        let inner = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "bound_inner".into(),
                arguments: vec![
                    PureFunctionArgument::algebraic(variable(996_481)),
                    PureFunctionArgument::Value(crate::kernel::int32(OldMachineTerm::var(
                        Variable(996_482),
                    ))),
                ],
            },
        };
        let source = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "bound_outer".into(),
                arguments: vec![
                    PureFunctionArgument::algebraic(inner),
                    PureFunctionArgument::algebraic(variable(996_483)),
                ],
            },
        };
        let root = KernelTermImport::default().algebraic(&source);
        assert!(matches!(root.node(), KernelTermNode::AlgebraicCall(_)));
        let mut expected = BTreeSet::new();
        collect_algebraic_bound_variables(&source, &mut expected);
        assert!(expected.contains(&Variable(996_481)) && expected.contains(&Variable(996_483)));
        let exports = KernelTermExport::algebraic_export_count();
        let mut actual = BTreeSet::new();
        collect_shared_bound_variables(&root, &mut actual);
        assert_eq!(actual, expected);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }

    #[test]
    fn match_binder_lookup_borrows_the_scrutinee_fields_and_declarations() {
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, AlgebraicValueType, KernelMatch, KernelTermExport,
        };

        let _session = crate::kernel::VerificationSession::enter();
        for carrier in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let mut inner = KernelMatch::test_scrutinee(vec![]);
            inner.node = AlgebraicTermNode::Variable(Variable(996_471));
            let nested = OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(inner),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                    body: OldMachineTerm::var(Variable(996_472)),
                }],
            };
            let mut scrutinee = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(carrier.program_type()),
                AlgebraicValueType::Integer,
            ]);
            scrutinee.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![
                    AlgebraicValue::Program(
                        carrier
                            .value_from_term(nested)
                            .expect("written 128-bit match"),
                    ),
                    AlgebraicValue::Integer(IntegerTerm::Variable(Variable(996_473))),
                ],
            };
            let native = OldMachineTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee),
                arms: vec![AlgebraicBitvectorMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![
                        AlgebraicValue::Program(carrier.symbolic_value(Variable(996_474))),
                        AlgebraicValue::Integer(IntegerTerm::Variable(Variable(996_475))),
                    ],
                    binding_names: Default::default(),
                    body: OldMachineTerm::constant(7),
                }],
            };
            let retained = KernelTermImport::for_exact_field_inputs()
                .machine(MachineIntegerType::Int32, &native);
            let mut expected = BTreeSet::new();
            collect_bitvector_bound_variables(&native, &mut expected);
            assert_eq!(
                expected,
                BTreeSet::from([Variable(996_471), Variable(996_473), Variable(996_475)])
            );
            let outputs = || {
                (
                    KernelTermExport::algebraic_export_count(),
                    KernelTermExport::machine_export_count(),
                    KernelMatch::scalar_output_count(),
                )
            };
            let before = outputs();
            let mut actual = BTreeSet::new();
            collect_shared_bound_variables(&retained, &mut actual);
            assert_eq!(actual, expected);
            assert_eq!(outputs(), before);
        }
    }

    #[test]
    fn unsized_match_arguments_keep_wide_declarations_retained_during_scope_walks() {
        use crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector;
        use crate::kernel::{
            AlgebraicBitvectorMatchArm, AlgebraicValueType, KernelMatch, KernelTermExport,
            VerificationSession,
        };

        let _session = VerificationSession::enter();
        let formats = [MachineIntegerType::Int128, MachineIntegerType::UInt128];
        let scrutinee = KernelMatch::test_scrutinee(
            formats
                .map(|format| AlgebraicValueType::Program(format.program_type()))
                .to_vec(),
        );
        let AlgebraicTermNode::Variable(selector) = scrutinee.node else {
            panic!("symbolic scrutinee");
        };
        let signed = Variable(996_478);
        let unsigned = Variable(996_479);
        let bindings = formats
            .into_iter()
            .zip([signed, unsigned])
            .map(|(format, variable)| AlgebraicValue::Program(format.symbolic_value(variable)))
            .collect();
        let matched = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings,
                body: OldMachineTerm::var(unsigned),
                binding_names: BindingNames::written(&["signed".into(), "unsigned".into()]),
            }],
        };
        let format = MachineIntegerType::Int32;
        let root =
            KernelTerm::written_word_call(format, "selected".into(), [matched.clone().into()]);
        let literal = KernelTerm::int32_literal(0);
        let comparison = StoredConditionTerm::written_machine_comparison_with_raw_reads(
            format,
            CompareRelation::Equal,
            [&root, &literal].map(MachineOperandView::Shared),
        );
        let exports = KernelTermExport::machine_export_count();
        let mut binders = BTreeSet::new();
        collect_shared_bound_variables(&root, &mut binders);
        assert_eq!(binders, BTreeSet::from([selector]));
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect(&Proposition::condition_is(comparison, true));
        let mut carriers = BTreeSet::new();
        collector.extend_into(&mut carriers);
        assert_eq!(carriers, BTreeSet::from([selector, signed, unsigned]));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.node().written_call_has_native_output());
        let written = KernelTermExport::machine(&root).unwrap();
        let OldMachineTerm::PureFunctionApplication { arguments, .. } = &written else {
            panic!("written outer call");
        };
        let [OldMachineTerm::AlgebraicMatch { arms, .. }] = arguments.as_slice() else {
            panic!("written match argument");
        };
        assert_eq!(arms[0].binding_names.get(0), Some("signed"));
        assert_eq!(arms[0].binding_names.get(1), Some("unsigned"));
        assert_eq!(
            written,
            OldMachineTerm::PureFunctionApplication {
                name: "selected".into(),
                arguments: vec![matched],
            }
        );
    }

    #[test]
    fn call_binder_lookup_keeps_nested_match_arguments_unexported() {
        use crate::kernel::{KernelMatch, KernelTermExport, SharedMachineIntegerTerm};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let accumulator = Variable(996_475);
        let item = Variable(996_476);
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let AlgebraicTermNode::Variable(selector) = scrutinee.node else {
            unreachable!();
        };
        let matched = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![crate::kernel::AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::RangeFold {
                    start: Box::new(OldMachineTerm::constant(0)),
                    end: Box::new(OldMachineTerm::constant(1)),
                    initial: Box::new(OldMachineTerm::constant(2)),
                    accumulator,
                    item,
                    body: Box::new(OldMachineTerm::var(accumulator)),
                },
            }],
        };
        let typed = KernelTerm::fixture_call(
            KernelType::Program(format.program_type()),
            "inner".into(),
            vec![
                KernelTermImport::for_exact_field_inputs().machine(format, &matched),
                KernelTerm::variable(KernelType::Integer, Variable(996_477)),
            ],
        );
        let expected = BTreeSet::from([selector, accumulator, item]);
        let exports = KernelTermExport::machine_export_count();
        let arm_outputs = KernelMatch::scalar_output_count();
        let mut actual = BTreeSet::new();
        collect_shared_bound_variables(&typed, &mut actual);
        assert_eq!(actual, expected);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);

        let mixed = |word| OldMachineTerm::ClickFunctionApplication {
            name: "inner".into(),
            arguments: vec![
                PureFunctionArgument::Value(crate::kernel::int32(word)),
                PureFunctionArgument::Integer(IntegerTerm::constant_i64(13).into()),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let wrap = |word| OldMachineTerm::PureFunctionApplication {
            name: "outer".into(),
            arguments: vec![word],
        };
        let boxed = OldMachineTerm::PureFunctionApplication {
            name: "boxed_word".into(),
            arguments: vec![matched.clone()],
        };
        for written in [
            mixed(matched.clone()),
            wrap(mixed(matched)),
            mixed(boxed.clone()),
            wrap(mixed(boxed)),
        ] {
            let mut written_binders = BTreeSet::new();
            collect_bitvector_bound_variables(&written, &mut written_binders);
            assert_eq!(written_binders, expected);
            let observation = SharedMachineIntegerTerm::intern(format, written);
            let application = observation.captured_machine_application().cloned();
            let root = KernelTerm::machine_observation_leaf(format, observation);
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let mut actual = BTreeSet::new();
            collect_shared_bound_variables(&root, &mut actual);
            assert_eq!(actual, expected);
            assert!(!root.node().written_call_has_native_output());
            if let Some(application) = application {
                assert!(!application.has_native_call_output());
                assert!(!application.has_written_scalar_argument_output(0));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        }
    }

    fn symbolic_match(body: IntegerTerm, binding: Variable) -> IntegerTerm {
        symbolic_match_with_binding(
            body,
            AlgebraicValue::Program(ProgramValue::int32_variable(binding)),
        )
    }

    fn symbolic_match_with_binding(body: IntegerTerm, binding: AlgebraicValue) -> IntegerTerm {
        let scrutinee = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("MatchInput".into()),
            node: AlgebraicTermNode::Variable(Variable(9000)),
        };
        IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicIntegerMatchArm {
                binding_names: Default::default(),
                variant: "Arm".into(),
                bindings: vec![binding],
                body: body.into(),
            }],
        }
    }

    fn shared_symbolic_match(body: IntegerTerm, binding: Variable) -> IntegerTerm {
        let scrutinee = AlgebraicTerm {
            algebraic_type: AlgebraicType::parameter("SharedMatchInput".into()),
            node: AlgebraicTermNode::Variable(Variable(9060)),
        };
        IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![
                AlgebraicIntegerMatchArm {
                    binding_names: Default::default(),
                    variant: "Left".into(),
                    bindings: vec![AlgebraicValue::Program(ProgramValue::int32_variable(
                        binding,
                    ))],
                    body: body.clone().into(),
                },
                AlgebraicIntegerMatchArm {
                    binding_names: Default::default(),
                    variant: "Right".into(),
                    bindings: vec![AlgebraicValue::Program(ProgramValue::int32_variable(
                        binding,
                    ))],
                    body: body.into(),
                },
            ],
        }
    }

    #[test]
    fn machine_match_variable_substitution_shadows_and_freshens_each_arm() {
        let x = Variable(31);
        let y = Variable(32);
        let free = Variable(33);
        let matched = |variable| OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32),
            ])),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                binding_names: BindingNames::written(&["payload".into()]),
                bindings: vec![AlgebraicValue::Program(ProgramValue::int32_variable(
                    variable,
                ))],
                body: OldMachineTerm::add(
                    OldMachineTerm::add(OldMachineTerm::var(x), OldMachineTerm::var(y)),
                    OldMachineTerm::var(free),
                ),
            }],
        };
        let replace =
            |term: &OldMachineTerm| substitute_bitvector_variable(term, x, &OldMachineTerm::var(y));
        assert_eq!(replace(&matched(x)), matched(x));
        let OldMachineTerm::AlgebraicMatch { arms, .. } = replace(&matched(y)) else {
            panic!("symbolic match");
        };
        let arm = &arms[0];
        let [AlgebraicValue::Program(ProgramValue::Int32(word))] = arm.bindings.as_slice() else {
            panic!("machine declaration");
        };
        let fresh = word.operand_view().variable().expect("machine binder");
        assert!(![x, y, free].contains(fresh));
        assert_eq!(
            arm.body,
            OldMachineTerm::add(
                OldMachineTerm::add(OldMachineTerm::var(y), OldMachineTerm::var(*fresh)),
                OldMachineTerm::var(free)
            )
        );
        assert_eq!(arm.binding_names.get(0), Some("payload"));
    }

    #[test]
    fn substitution_freshens_match_binder_while_preserving_free_replacement() {
        let x = Variable(9001);
        let y = Variable(9002);
        let body = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
            "observe".into(),
            vec![
                PureFunctionArgument::Value(ProgramValue::int32_variable(y)),
                PureFunctionArgument::Value(ProgramValue::int32_variable(x)),
                PureFunctionArgument::Value(crate::kernel::test_terms::int32_variable_value(9003)),
            ],
        ));
        let rewritten = substitute_bitvector_variable_in_integer(
            &symbolic_match(body, y),
            x,
            &OldMachineTerm::var(y),
        );
        let IntegerTerm::AlgebraicMatch { arms, .. } = rewritten else {
            panic!("expected algebraic match")
        };
        let AlgebraicValue::Program(ProgramValue::Int32(word)) = &arms[0].bindings[0] else {
            panic!("expected C binder")
        };
        let fresh = *word.operand_view().variable().expect("machine binder");
        assert_ne!(fresh, y);
        let IntegerTerm::PureFunctionApplication(application) = arms[0].body.as_ref() else {
            panic!("expected application body")
        };
        let [
            PureFunctionArgument::Value(ProgramValue::Int32(first)),
            PureFunctionArgument::Value(ProgramValue::Int32(second)),
            PureFunctionArgument::Value(ProgramValue::Int32(free)),
        ] = application.arguments()
        else {
            panic!("expected two C arguments")
        };
        assert_eq!(first.operand_view().variable(), Some(&fresh));
        assert_eq!(second.operand_view().variable(), Some(&y));
        assert_eq!(free.operand_view().variable(), Some(&Variable(9003)));
        assert_ne!(fresh, Variable(9003));
    }

    #[test]
    fn substitution_reserves_match_binders_on_the_rhs_before_rewriting_lhs() {
        let source = Variable(9030);
        let replacement = Variable(9031);
        let free = Variable(9032);
        let rhs = IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(AlgebraicTerm {
                algebraic_type: AlgebraicType::parameter("RhsMatchInput".into()),
                node: AlgebraicTermNode::Variable(free),
            }),
            arms: vec![AlgebraicIntegerMatchArm {
                binding_names: Default::default(),
                variant: "Arm".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::var(replacement))],
                body: IntegerTerm::Add(
                    IntegerTerm::var(replacement).into(),
                    IntegerTerm::var(free).into(),
                )
                .into(),
            }],
        };
        let proposition = Proposition::Equal(
            Term::Integer(IntegerTerm::var(source).into()),
            Term::Integer(rhs.into()),
        );
        let rewritten = substitute_integer_variable_in_pure_proposition(
            &proposition,
            source,
            &IntegerTerm::var(replacement),
        )
        .expect("Integer substitution should preserve the RHS match");
        let Proposition::Equal(Term::Integer(left), Term::Integer(right)) = rewritten else {
            panic!("expected Integer equality")
        };
        assert_eq!(left, IntegerTerm::var(replacement).into());
        let IntegerTerm::AlgebraicMatch { arms, .. } = right.old_form() else {
            panic!("expected RHS algebraic match")
        };
        let AlgebraicValue::Integer(IntegerTerm::Variable(fresh)) = arms[0].bindings[0] else {
            panic!("expected Integer match binder")
        };
        assert_ne!(fresh, replacement);
        assert_ne!(fresh, free);
        assert_eq!(
            arms[0].body.as_ref(),
            &IntegerTerm::Add(
                IntegerTerm::var(fresh).into(),
                IntegerTerm::var(free).into()
            )
        );
    }

    #[test]
    fn substitution_does_not_rewrite_a_match_binder_or_its_bound_body() {
        let y = Variable(9010);
        let z = Variable(9011);
        let body = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
            "observe".into(),
            vec![PureFunctionArgument::Value(ProgramValue::int32_variable(y))],
        ));
        let rewritten = substitute_bitvector_variable_in_integer(
            &symbolic_match(body, y),
            y,
            &OldMachineTerm::var(z),
        );
        let IntegerTerm::AlgebraicMatch { arms, .. } = rewritten else {
            panic!("expected algebraic match")
        };
        assert_eq!(
            arms[0].bindings[0],
            AlgebraicValue::Program(ProgramValue::int32_variable(y))
        );
        let IntegerTerm::PureFunctionApplication(application) = arms[0].body.as_ref() else {
            panic!("expected application body")
        };
        assert_eq!(
            application.arguments(),
            &[PureFunctionArgument::Value(ProgramValue::int32_variable(y))]
        );
    }

    #[test]
    fn substitution_freshens_each_integral_match_carrier() {
        let source = Variable(9040);
        let replacement = Variable(9041);
        let carriers = [
            ProgramValue::from_written_bool(OldMachineTerm::var(replacement)),
            ProgramValue::Int8(crate::kernel::RetainedInt8::from_written_word(
                OldMachineTerm::var(replacement),
            )),
            ProgramValue::Int16(crate::kernel::RetainedInt16::from_written_word(
                OldMachineTerm::var(replacement),
            )),
            ProgramValue::int32_variable(replacement),
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(
                OldMachineTerm::var(replacement),
            )),
            ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(
                OldMachineTerm::var(replacement),
            )),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                OldMachineTerm::var(replacement),
            )),
            ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(
                OldMachineTerm::var(replacement),
            )),
            crate::kernel::wrap_exact_machine_value(
                MachineIntegerType::UInt64,
                OldMachineTerm::var(replacement),
            )
            .expect("written UInt64 binder"),
        ];
        for carrier in carriers {
            let body = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
                "observe".into(),
                vec![PureFunctionArgument::Value(ProgramValue::int32_variable(
                    source,
                ))],
            ));
            let rewritten = substitute_bitvector_variable_in_integer(
                &symbolic_match_with_binding(body, AlgebraicValue::Program(carrier.clone())),
                source,
                &OldMachineTerm::var(replacement),
            );
            let IntegerTerm::AlgebraicMatch { arms, .. } = rewritten else {
                panic!("expected algebraic match")
            };
            assert_ne!(arms[0].bindings[0], AlgebraicValue::Program(carrier));
        }
    }

    #[test]
    fn nested_match_construction_and_diagnostics_preserve_sharing() {
        for depth in [8usize, 16, 32, 64] {
            let mut body = IntegerTerm::constant_i64(1);
            for _ in 0..depth {
                body = shared_symbolic_match(body, Variable(9070));
                let IntegerTerm::AlgebraicMatch { arms, .. } = &body else {
                    unreachable!()
                };
                assert_eq!(arms[0].body.id(), arms[1].body.id());
            }
            let copy = body.clone();
            assert_eq!(copy, body);
            let diagnostic = format!("{copy:?}");
            assert!(
                diagnostic.len() < depth * 500,
                "diagnostic expanded a shared match graph"
            );
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/substitution/integer_match_substitution_scope_tests.rs"
        );
    }
}

#[cfg(test)]
mod integer_mixed_quantifier_tests {
    use super::*;

    fn application(integer: IntegerTerm, machine: OldMachineTerm) -> IntegerTerm {
        IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
            "opaque".into(),
            vec![
                PureFunctionArgument::Integer(integer.into()),
                PureFunctionArgument::Value(crate::kernel::int32(machine)),
            ],
        ))
    }

    #[test]
    fn integer_substitution_descends_function_and_reverse_conversion_arguments() {
        let from = Variable(87);
        let converted = OldMachineTerm::IntegerToMachine {
            value: IntegerTerm::var(from).into(),
            destination: MachineIntegerType::Int32,
        };
        let source = Proposition::Equal(
            Term::Integer(application(IntegerTerm::var(from), converted).into()),
            Term::Integer(IntegerTerm::var(from).into()),
        );
        let result = substitute_integer_variable_in_pure_proposition(
            &source,
            from,
            &IntegerTerm::constant_i64(9),
        )
        .unwrap();
        assert_eq!(
            result,
            Proposition::Equal(
                Term::Integer(
                    application(
                        IntegerTerm::constant_i64(9),
                        OldMachineTerm::IntegerToMachine {
                            value: IntegerTerm::constant_i64(9).into(),
                            destination: MachineIntegerType::Int32,
                        }
                    )
                    .into()
                ),
                Term::Integer(IntegerTerm::constant_i64(9).into()),
            )
        );
    }

    #[test]
    fn integer_atom_capture_avoidance_preserves_program_variable_carrier() {
        let from = Variable(88);
        let bound = Variable(89);
        let source = crate::kernel::quantifiers::test_forall(
            Default::default(),
            bound,
            Sort::Integer,
            Proposition::Equal(
                Term::Integer(
                    application(IntegerTerm::var(from), OldMachineTerm::var(bound)).into(),
                ),
                Term::Integer(IntegerTerm::var(bound).into()),
            ),
        );
        let result = substitute_integer_variable_in_pure_proposition(
            &source,
            from,
            &IntegerTerm::var(bound),
        )
        .unwrap();
        let Proposition::ForAll {
            var: fresh, body, ..
        } = result
        else {
            panic!("quantifier lost")
        };
        assert_ne!(*fresh, bound);
        assert_eq!(
            *body,
            Proposition::Equal(
                Term::Integer(
                    application(IntegerTerm::var(bound), OldMachineTerm::var(bound)).into()
                ),
                Term::Integer(IntegerTerm::var(*fresh).into()),
            )
        );
    }

    #[test]
    fn integer_witness_replacement_reserves_registered_pointer_integer() {
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("integer-witness-capture", 64),
        );
        let source = Variable(9_100);
        // This ID is intentionally shared by the replacement's registered
        // pointer and the nested Integer binder. The pointer occurrence is
        // free in the replacement even though the load itself is opaque.
        let free_index = Variable(9_101);
        let load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &Address::new(
                AddressBase::Concrete("integer-witness-capture".into()),
                AddressOffset::scaled_int32_node(
                    OldMachineTerm::IntegerToMachine {
                        value: IntegerTerm::var(free_index).into(),
                        destination: MachineIntegerType::Int32,
                    },
                    4,
                ),
            ),
            crate::kernel::LoadKind::Int32,
            4,
        );
        let replacement = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(load),
        ));
        let proposition = crate::kernel::quantifiers::test_exists(
            "nested".into(),
            free_index,
            Sort::Integer,
            Proposition::Equal(
                Term::Integer(IntegerTerm::var(source).into()),
                Term::Integer(IntegerTerm::var(free_index).into()),
            ),
        );

        let rewritten =
            substitute_integer_variable_in_pure_proposition(&proposition, source, &replacement)
                .expect("registered-load replacement should remain a valid Integer term");
        let Proposition::Exists {
            var: fresh, body, ..
        } = rewritten
        else {
            panic!("existential binder was dropped")
        };
        assert_ne!(
            *fresh, free_index,
            "replacement pointer variable was not reserved"
        );
        let Proposition::Equal(Term::Integer(left), Term::Integer(right)) = *body else {
            panic!("witness body changed carrier")
        };
        assert_eq!(right, IntegerTerm::var(*fresh).into());
        let IntegerTerm::Machine(machine) = left.into_native_compat() else {
            panic!("witness replacement changed Integer carrier")
        };
        let Some(rewritten_load) = (machine.value()).written_variable() else {
            panic!("registered load was expanded into the memory state")
        };
        let (rewritten_memory, rewritten_pointer) =
            crate::kernel::eval::registered_load_for_variable(rewritten_load)
                .expect("replacement load must retain its defining pointer");
        assert_eq!(rewritten_memory, memory);
        assert!(matches!(rewritten_pointer.offset.clone().view(),
            crate::kernel::OffsetView::Int32Scaled { index: value, .. }
                if matches!(value.structural_value(), OldMachineTerm::IntegerToMachine { value, .. }
                    if matches!(value.as_ref(), IntegerTerm::Variable(variable)
                if *variable == free_index))
        ));
    }

    fn program_int_equality(left: Variable, right: Variable) -> Proposition {
        Proposition::Equal(
            Term::Bitvector32(OldMachineTerm::var(left).into()),
            Term::Bitvector32(OldMachineTerm::var(right).into()),
        )
    }

    #[test]
    fn integer_substitution_freshens_nested_program_binder_by_carrier() {
        let source = Variable(9_200);
        let c_binder = Variable(9_201);
        let replacement = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(c_binder),
        ));
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            c_binder,
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::Equal(
                    Term::Integer(IntegerTerm::var(source).into()),
                    Term::Integer(IntegerTerm::constant_i64(0).into()),
                )),
                Box::new(program_int_equality(c_binder, c_binder)),
            ),
        );

        let Proposition::ForAll {
            var: fresh, body, ..
        } = substitute_integer_variable_in_pure_proposition(&proposition, source, &replacement)
            .expect("nested C quantifiers should be rewritten")
        else {
            panic!("C quantifier was lost")
        };
        assert_ne!(*fresh, c_binder);
        let Proposition::And(integer_goal, c_goal) = *body else {
            panic!("nested C proposition shape changed")
        };
        assert!(matches!(&(
            *integer_goal), Proposition::Equal(
                term_source_0 @ Term::Integer(_),
                term_source_1 @ Term::Integer(_)
            ) if matches!((term_source_0.integer_native(), term_source_1.integer_native()), (Some(IntegerTerm::Machine(_)), Some(IntegerTerm::Constant(_))))));
        assert_eq!(*c_goal, program_int_equality(*fresh, *fresh));
    }

    #[test]
    fn integer_source_is_not_shadowed_by_same_id_program_binder() {
        let source = Variable(9_210);
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            source,
            Sort::ProgramInt32,
            Proposition::And(
                Box::new(Proposition::Equal(
                    Term::Integer(IntegerTerm::var(source).into()),
                    Term::Integer(IntegerTerm::constant_i64(0).into()),
                )),
                Box::new(program_int_equality(source, source)),
            ),
        );
        let Proposition::ForAll { var, body, .. } =
            substitute_integer_variable_in_pure_proposition(
                &proposition,
                source,
                &IntegerTerm::constant_i64(7),
            )
            .expect("same-ID C binder must not block Integer substitution")
        else {
            panic!("C quantifier was lost")
        };
        // The C binder is its own bound variable; only the Integer `source`
        // was substituted.
        assert!(var.is_bound());
        let Proposition::And(integer_goal, c_goal) = *body else {
            panic!("nested C proposition shape changed")
        };
        assert_eq!(
            *integer_goal,
            Proposition::Equal(
                Term::Integer(IntegerTerm::constant_i64(7).into()),
                Term::Integer(IntegerTerm::constant_i64(0).into()),
            )
        );
        assert_eq!(*c_goal, program_int_equality(*var, *var));
    }

    #[test]
    fn integer_substitution_preserves_nested_program_integer_pointer_scopes() {
        let source = Variable(9_220);
        let outer_c = Variable(9_221);
        let inner_integer = outer_c;
        let inner_pointer = Variable(9_222);
        let replacement = IntegerTerm::from_machine(
            MachineIntegerType::UInt64,
            OldMachineTerm::IntegerAddress(
                Box::new(Address::symbolic(inner_pointer)),
                crate::kernel::AddressObjectClass::NONE,
            ),
        )
        .expect("pointer observations are Integer-valued");
        let pointer_value = |variable| {
            Term::ProgramValue(
                ProgramValue::Pointer(Pointer::new(
                    Address::symbolic(variable),
                    ProgramType::Int32Pointer,
                ))
                .into(),
            )
        };
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            outer_c,
            Sort::ProgramInt32,
            crate::kernel::quantifiers::test_exists(
                "inner".into(),
                inner_integer,
                Sort::Integer,
                crate::kernel::quantifiers::test_forall(
                    Default::default(),
                    inner_pointer,
                    Sort::ProgramPointer(ProgramType::Int32Pointer),
                    Proposition::And(
                        Box::new(Proposition::Equal(
                            Term::Integer(IntegerTerm::var(source).into()),
                            Term::Integer(IntegerTerm::var(inner_integer).into()),
                        )),
                        Box::new(Proposition::Equal(
                            pointer_value(outer_c),
                            pointer_value(inner_pointer),
                        )),
                    ),
                ),
            ),
        );
        let Proposition::ForAll {
            var: outer_after,
            body,
            ..
        } = substitute_integer_variable_in_pure_proposition(&proposition, source, &replacement)
            .expect("nested C/Integer/pointer scopes should be rewritten")
        else {
            panic!("outer C quantifier was lost")
        };
        // Each quantifier keeps its own bound variable: distinct heights, so
        // the C, Integer and pointer scopes stay apart without renaming.
        assert!(outer_after.is_bound());
        let Proposition::Exists {
            var: integer_after,
            body,
            ..
        } = *body
        else {
            panic!("Integer quantifier was lost")
        };
        assert!(integer_after.is_bound());
        assert_ne!(*integer_after, *outer_after);
        let Proposition::ForAll {
            var: pointer_after,
            body,
            ..
        } = *body
        else {
            panic!("pointer quantifier was lost")
        };
        assert!(pointer_after.is_bound());
        assert_ne!(*pointer_after, *integer_after);
        let Proposition::And(integer_goal, pointer_goal) = *body else {
            panic!("nested scope proposition shape changed")
        };
        assert!(matches!(&(
            *integer_goal), Proposition::Equal(term_source_0 @ Term::Integer(_), Term::Integer(_)) if matches!((term_source_0.integer_native(),), (Some(IntegerTerm::Machine(_)),))));
        assert_eq!(
            *pointer_goal,
            Proposition::Equal(pointer_value(*outer_after), pointer_value(*pointer_after))
        );
    }

    fn algebraic_variable(algebraic_type: &AlgebraicType, variable: Variable) -> AlgebraicTerm {
        AlgebraicTerm {
            algebraic_type: algebraic_type.clone(),
            node: AlgebraicTermNode::Variable(variable),
        }
    }

    fn algebraic_projection(algebraic_type: &AlgebraicType, variable: Variable) -> IntegerTerm {
        IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
            "projection".into(),
            vec![PureFunctionArgument::algebraic(algebraic_variable(
                algebraic_type,
                variable,
            ))],
        ))
    }

    #[test]
    fn integer_substitution_keeps_algebraic_and_integer_binders_separate() {
        let from = Variable(9_232);
        let algebraic_type = AlgebraicType::parameter("Flag".into());
        let algebraic_type_bound = algebraic_type.clone();
        let algebraic_free = algebraic_variable(&algebraic_type, from);
        let source = crate::kernel::quantifiers::test_exists(
            "flag".into(),
            from,
            Sort::Algebraic(algebraic_type.clone()),
            Proposition::And(
                Box::new(Proposition::Equal(
                    Term::Integer(IntegerTerm::var(from).into()),
                    Term::Integer(IntegerTerm::constant_i64(3).into()),
                )),
                Box::new(Proposition::Equal(
                    Term::Algebraic(algebraic_free.clone().into()),
                    Term::Algebraic(algebraic_free.into()),
                )),
            ),
        );
        let Proposition::Exists { var, body, .. } =
            substitute_integer_variable_in_pure_proposition(
                &source,
                from,
                &IntegerTerm::constant_i64(3),
            )
            .unwrap()
        else {
            panic!("the algebraic existential was lost");
        };
        // The existential binds its algebraic variable as its own bound
        // variable; the Integer `from` with the same number stays free.
        assert!(var.is_bound());
        let algebraic = algebraic_variable(&algebraic_type_bound, *var);
        assert_eq!(
            *body,
            Proposition::And(
                Box::new(Proposition::Equal(
                    Term::Integer(IntegerTerm::constant_i64(3).into()),
                    Term::Integer(IntegerTerm::constant_i64(3).into())
                )),
                Box::new(Proposition::Equal(
                    Term::Algebraic((algebraic.clone()).into()),
                    Term::Algebraic((algebraic).into())
                )),
            )
        );
    }

    #[test]
    fn integer_substitution_avoids_algebraic_capture_and_restores_sibling_scope() {
        let from = Variable(9_233);
        let bound = Variable(9_234);
        let algebraic_type = AlgebraicType::parameter("Flag".into());
        let replacement = algebraic_projection(&algebraic_type, bound);
        let leaf = Proposition::Equal(
            Term::Integer(IntegerTerm::var(from).into()),
            Term::Integer(replacement.clone().into()),
        );
        let source = Proposition::And(
            Box::new(crate::kernel::quantifiers::test_forall(
                Default::default(),
                bound,
                Sort::Algebraic(algebraic_type.clone()),
                leaf.clone(),
            )),
            Box::new(leaf),
        );
        let Proposition::And(quantifier, sibling) =
            substitute_integer_variable_in_pure_proposition(&source, from, &replacement).unwrap()
        else {
            panic!("the sibling propositions were lost");
        };
        let Proposition::ForAll { var, body, .. } = *quantifier else {
            panic!("the algebraic universal was lost");
        };
        assert_ne!(*var, bound);
        assert_eq!(
            *body,
            Proposition::Equal(
                Term::Integer(replacement.clone().into()),
                Term::Integer(algebraic_projection(&algebraic_type, *var).into())
            )
        );
        assert_eq!(
            *sibling,
            Proposition::Equal(
                Term::Integer(replacement.clone().into()),
                Term::Integer(replacement.into())
            )
        );
    }

    #[test]
    fn integer_substitution_rejects_non_term_nested_sort() {
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            Variable(9_230),
            Sort::Condition,
            Proposition::Equal(
                Term::Integer(IntegerTerm::var(Variable(9_231)).into()),
                Term::Integer(IntegerTerm::constant_i64(0).into()),
            ),
        );
        assert_eq!(
            substitute_integer_variable_in_pure_proposition(
                &proposition,
                Variable(9_231),
                &IntegerTerm::constant_i64(1),
            ),
            Err(IntegerPureSubstitutionError::UnsupportedSort)
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/substitution/integer_mixed_quantifier_tests.rs"
        );
    }
}

#[cfg(test)]
mod integer_range_fold_substitution_tests {
    use super::*;

    mod scaling_tests {
        use super::*;
        include!(
            "../../scaling_tests/kernel/reasoning/substitution/integer_range_fold_substitution_tests.rs"
        );
    }

    #[test]
    fn retained_machine_replacement_freshens_a_capturing_fold_binder() {
        use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};
        let _session = crate::kernel::VerificationSession::enter();
        let source = Variable(1004100);
        let item = Variable(1004101);
        let accumulator = Variable(1004102);
        let format = MachineIntegerType::Int32;
        let leaf = KernelTerm::variable(KernelType::Program(ProgramType::Int32), item);
        let root =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [leaf.clone(), leaf]);
        let replacement = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
        let fold = IntegerTerm::range_fold(
            int32_index(OldMachineTerm::constant(0), OldMachineTerm::constant(1)),
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            program_item(source),
        );
        let from = OldMachineTerm::var(source);
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
            &from,
            replacement.operand_view(),
        );
        let result = rewrite.integer(&fold);
        assert!(rewrite.refusal().is_none());
        let IntegerTerm::RangeFold {
            item: fresh, body, ..
        } = result
        else {
            panic!("fold scope")
        };
        assert_ne!(fresh, item);
        let IntegerTerm::Machine(value) = body.as_ref() else {
            panic!("machine body")
        };
        assert_eq!(value.shared_operand(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    fn int32_index(start: OldMachineTerm, end: OldMachineTerm) -> IntegerRangeFoldIndex {
        IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::intern(start),
            end: SharedIntegerRangeEndpoint::intern(end),
        }
    }

    fn program_item(value: Variable) -> IntegerTerm {
        IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(value),
        ))
    }

    fn program_item_value(value: OldMachineTerm) -> IntegerTerm {
        IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            value,
        ))
    }

    #[test]
    fn int32_fold_substitution_freshens_item_and_preserves_free_replacement_and_y_plus_one() {
        let source = Variable(70_000);
        let item = Variable(70_001);
        let free_y_plus_one = Variable(70_002);
        let free_zero = Variable(0);
        let accumulator = Variable(70_003);
        let body = IntegerTerm::add(
            IntegerTerm::add(
                IntegerTerm::add(program_item(source), program_item(item)),
                program_item(free_y_plus_one),
            ),
            program_item(free_zero),
        );
        let fold = IntegerTerm::range_fold(
            int32_index(OldMachineTerm::constant(0), OldMachineTerm::constant(1)),
            IntegerTerm::var(accumulator),
            accumulator,
            item,
            body,
        );

        let replaced =
            substitute_bitvector_variable_in_integer(&fold, source, &OldMachineTerm::var(item));
        let IntegerTerm::RangeFold {
            item: fresh_item,
            body,
            ..
        } = replaced
        else {
            panic!("substitution changed the fold shape")
        };
        assert_ne!(fresh_item, item);
        assert_ne!(fresh_item, free_y_plus_one);
        assert_ne!(fresh_item, free_zero);
        let IntegerTerm::Add(left, free_zero_term) = body.as_ref() else {
            panic!("missing fold body additions")
        };
        assert!(
            matches!(free_zero_term.as_ref(), IntegerTerm::Machine(machine)
            if machine.value() == &OldMachineTerm::var(free_zero))
        );
        let IntegerTerm::Add(prefix, free_item) = left.as_ref() else {
            panic!("missing free y+1 term")
        };
        assert!(matches!(free_item.as_ref(), IntegerTerm::Machine(machine)
            if machine.value() == &OldMachineTerm::var(free_y_plus_one)));
        let IntegerTerm::Add(replaced_source, bound_item) = prefix.as_ref() else {
            panic!("missing source and item terms")
        };
        assert!(
            matches!(replaced_source.as_ref(), IntegerTerm::Machine(machine)
            if machine.value() == &OldMachineTerm::var(item))
        );
        assert!(matches!(bound_item.as_ref(), IntegerTerm::Machine(machine)
            if machine.value() == &OldMachineTerm::var(fresh_item)));
    }

    #[test]
    fn int32_fold_substitution_keeps_bound_item_but_rewrites_endpoints_and_initial() {
        let source = Variable(70_010);
        let accumulator = Variable(70_011);
        let body = program_item(source);
        let fold = IntegerTerm::range_fold(
            int32_index(OldMachineTerm::var(source), OldMachineTerm::var(source)),
            program_item(source),
            accumulator,
            source,
            body,
        );

        let replaced =
            substitute_bitvector_variable_in_integer(&fold, source, &OldMachineTerm::constant(9));
        let IntegerTerm::RangeFold {
            index,
            initial,
            item,
            body,
            ..
        } = replaced
        else {
            panic!("substitution changed the fold shape")
        };
        assert_eq!(item, source);
        let IntegerRangeFoldIndex::Int32 { start, end } = index else {
            panic!("substitution changed the index carrier")
        };
        assert_eq!(start.value(), &OldMachineTerm::constant(9));
        assert_eq!(end.value(), &OldMachineTerm::constant(9));
        // The initial value was `to_integer(source)`, so substituting a literal
        // decides that observation: it is the mathematical 9, the same Integer
        // an evaluation of `to_integer(9)` produces. The body's observation is
        // of the bound item and stays an observation.
        assert_eq!(initial.as_ref(), &IntegerTerm::constant_i64(9));
        assert!(matches!(body.as_ref(), IntegerTerm::Machine(machine)
            if machine.value() == &OldMachineTerm::var(source)));
    }

    #[test]
    fn unchanged_nested_fold_body_reuses_shared_dag_nodes() {
        let accumulator = Variable(70_020);
        let item = Variable(70_021);
        let nested_body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let nested = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(1).into(),
            },
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            nested_body,
        );
        let outer = IntegerTerm::add(nested.clone(), nested);
        let replaced = substitute_bitvector_variable_in_integer(
            &outer,
            Variable(70_022),
            &OldMachineTerm::constant(9),
        );
        let IntegerTerm::Add(left, right) = replaced else {
            panic!("substitution changed the shared outer shape")
        };
        assert_eq!(left.id(), right.id());
    }

    #[test]
    fn integer_substitution_shared_nested_folds_scales_with_dag_size() {
        let from = Variable(70_040);
        let accumulator = Variable(70_041);
        let item = Variable(70_042);
        for depth in [8, 16, 32, 64] {
            let mut value = IntegerTerm::var(from);
            for _ in 0..depth {
                let body = IntegerTerm::add(value.clone(), value.clone());
                value = IntegerTerm::range_fold(
                    IntegerRangeFoldIndex::Integer {
                        start: IntegerTerm::constant_i64(0).into(),
                        end: IntegerTerm::constant_i64(1).into(),
                    },
                    IntegerTerm::constant_i64(0),
                    accumulator,
                    item,
                    body,
                );
            }
            let proposition = Proposition::Equal(
                Term::Integer(value.into()),
                Term::Integer(IntegerTerm::constant_i64(0).into()),
            );
            let replaced = substitute_integer_variable_in_pure_proposition(
                &proposition,
                from,
                &IntegerTerm::constant_i64(2),
            )
            .expect("fold substitution should preserve the supported Integer carrier");
            let Proposition::Equal(Term::Integer(value), _) = replaced else {
                panic!("equality carrier changed")
            };
            let mut value = value.into_native_compat();
            for _ in 0..depth {
                let IntegerTerm::RangeFold { body, .. } = value else {
                    panic!("nested fold shape changed")
                };
                let IntegerTerm::Add(left, right) = body.as_ref() else {
                    panic!("shared fold body shape changed")
                };
                assert_eq!(left.id(), right.id());
                value = left.as_ref().clone();
            }
            assert_eq!(value, IntegerTerm::Constant(2.into()));
        }
    }

    #[test]
    fn int32_fold_substitution_rejects_non_machine_item_value() {
        let item = Variable(70_050);
        let body = program_item(item);
        let result = instantiate_integer_range_fold_step(
            &body,
            Variable(70_051),
            &IntegerTerm::constant_i64(0),
            item,
            &IntegerTerm::var(Variable(70_052)),
            Some(MachineIntegerType::Int32),
        );
        assert_eq!(
            result,
            Err(IntegerPureSubstitutionError::UnsupportedCarrier)
        );
    }

    #[test]
    fn int32_fold_substitution_rejects_wrong_width_machine_item_value() {
        let item = Variable(70_053);
        let body = program_item(item);
        let malformed = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::UInt32,
            OldMachineTerm::var(Variable(70_054)),
        ));
        let result = instantiate_integer_range_fold_step(
            &body,
            Variable(70_055),
            &IntegerTerm::constant_i64(0),
            item,
            &malformed,
            Some(MachineIntegerType::Int32),
        );
        assert_eq!(
            result,
            Err(IntegerPureSubstitutionError::UnsupportedCarrier)
        );
    }

    #[test]
    fn quantified_load_substitution_preserves_access_width() {
        let _session = crate::kernel::VerificationSession::enter();
        for bytes in [4, 8] {
            let memory = crate::kernel::intern_memory(SymbolicMemory::new());
            let binder = Variable(70_156 + u64::from(bytes));
            let pointer = Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::scale_int32(OldMachineTerm::var(binder), 4),
            );
            let original = crate::kernel::eval::scalar_read_for_exact_cell(
                &memory,
                &pointer,
                crate::kernel::LoadKind::Int32,
                bytes,
            );
            let substituted = substitute_bitvector_variable(
                &original,
                binder,
                &OldMachineTerm::var(Variable(70_170 + u64::from(bytes))),
            );
            assert!(matches!(substituted, OldMachineTerm::MemoryLoad(..)));
            let observed = crate::kernel::eval::scalar_read_observation(
                crate::kernel::MachineOperandView::Old(&substituted),
            )
            .unwrap();
            assert_eq!(observed.bytes, bytes);
            let renamed_pointer = observed.pointer;
            assert_eq!(
                renamed_pointer,
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::scale_int32(
                        OldMachineTerm::var(Variable(70_170 + u64::from(bytes))),
                        4
                    )
                )
            );
        }
    }

    #[test]
    fn int32_fold_substitution_rewrites_registered_load_address_only() {
        let item = Variable(70_056);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("array", 16));
        let pointer = Address::new(
            AddressBase::Concrete("array".into()),
            AddressOffset::scaled_int32_node(OldMachineTerm::var(item), 4),
        );
        let load_variable = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
        );
        let body = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(load_variable),
        ));
        let result = instantiate_integer_range_fold_step(
            &body,
            Variable(70_057),
            &IntegerTerm::constant_i64(0),
            item,
            &program_item_value(OldMachineTerm::constant(0)),
            Some(MachineIntegerType::Int32),
        )
        .expect("the checked fold step should preserve the registered load");
        let IntegerTerm::Machine(machine) = result else {
            panic!("the machine load carrier was lost");
        };
        let (retained_state, pointer, kind) =
            machine.operand_view().read().expect("structural read");
        assert_eq!(kind, crate::kernel::LoadKind::Int32);
        assert_ne!(
            pointer,
            &crate::kernel::eval::registered_load_for_variable(&load_variable)
                .unwrap()
                .1
        );
        // A new address retains the producer's live memory, rather than
        // reusing the original address's empty version point.
        assert_eq!(&retained_state, &memory);
        assert_eq!(pointer.offset, AddressOffset::constant(0));
    }

    #[test]
    fn int32_fold_substitution_canonicalizes_nonzero_load_base() {
        let item = Variable(70_058);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("array", 16));
        let pointer = Address::new(
            AddressBase::Concrete("array".into()),
            AddressOffset::raw_add(
                AddressOffset::constant(4),
                AddressOffset::scaled_int32_node(OldMachineTerm::var(item), 4),
            ),
        );
        let load_variable = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
        );
        let body = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(load_variable),
        ));
        let result = instantiate_integer_range_fold_step(
            &body,
            Variable(70_059),
            &IntegerTerm::constant_i64(0),
            item,
            &program_item_value(OldMachineTerm::constant(0)),
            Some(MachineIntegerType::Int32),
        )
        .expect("the checked fold step should preserve the registered load");
        let IntegerTerm::Machine(machine) = result else {
            panic!("the machine load carrier was lost");
        };
        let (retained_state, pointer, kind) =
            machine.operand_view().read().expect("structural read");
        assert_eq!(kind, crate::kernel::LoadKind::Int32);
        assert_ne!(
            pointer,
            &crate::kernel::eval::registered_load_for_variable(&load_variable)
                .unwrap()
                .1
        );
        // A new address retains the producer's live memory, rather than
        // reusing the original address's empty version point.
        assert_eq!(&retained_state, &memory);
        assert_eq!(pointer.offset, AddressOffset::constant(4));
    }

    #[test]
    fn checked_machine_fold_substitution_rejects_work_exhaustion() {
        use crate::instrumentation::{self, TacticEvent, TacticWorkLimits, VerificationEvent};

        let source = Variable(70_060);
        let mut payload = OldMachineTerm::var(source);
        for _ in 0..64 {
            payload = binary_node!(Int32, Add, payload, OldMachineTerm::constant(1));
        }
        let term = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            payload,
        ));
        let (result, _events) = instrumentation::with_tactic_work_limits(
            TacticWorkLimits {
                simple: 4,
                smart: 4,
                control: 4,
            },
            || {
                instrumentation::collect(|| {
                    let tactic = TacticEvent {
                        source_tactic_path: None,
                        claim: "integer fold checked substitution".into(),
                        tactic_index: 0,
                        tactic_name: "integer_fold_checked_substitution".into(),
                        class: "simple".into(),
                        statement_index: 0,
                        source_index: 0,
                    };
                    instrumentation::emit(VerificationEvent::TacticStarted(tactic.clone()));
                    let result = substitute_bitvector_variable_in_integer_checked(
                        &term,
                        source,
                        &OldMachineTerm::constant(7),
                    );
                    instrumentation::emit(VerificationEvent::TacticFailed(tactic));
                    result
                })
            },
        );
        assert_eq!(result, Err(IntegerPureSubstitutionError::WorkLimitExceeded));
    }
}

#[cfg(test)]
mod resource_reference_substitution_tests {
    use super::*;
    use crate::kernel::{ResourceFieldSchema, ResourceFieldType, ResourceReference};

    mod scaling_tests {
        include!("../../scaling_tests/kernel/reasoning/substitution/resource_fields.rs");
    }

    fn reference_resource() -> Resource {
        let schema = ResourceFieldSchema::new(vec![(
            "value".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        let leaf = ResourceInstance::new(
            InstanceId::from_variable(Variable(200)),
            "cell".into(),
            vec![
                AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(100)),
                AlgebraicValue::Program(ProgramValue::pointer(Address::symbolic(Variable(101)))),
            ]
            .into(),
            schema.clone(),
            vec![AlgebraicValue::Program(
                crate::kernel::test_terms::int32_variable_value(102),
            )]
            .into(),
        )
        .unwrap();
        let middle = ResourceInstance::new(
            InstanceId::from_variable(Variable(201)),
            "middle".into(),
            vec![].into(),
            schema.clone(),
            vec![AlgebraicValue::Program(int32(0))].into(),
        )
        .unwrap()
        .with_resource_arguments(vec![ResourceReference::from_instance(&leaf)]);
        Resource::Instance(
            ResourceInstance::new(
                InstanceId::from_variable(Variable(202)),
                "wrapper".into(),
                vec![].into(),
                schema,
                vec![AlgebraicValue::Program(int32(0))].into(),
            )
            .unwrap()
            .with_resource_arguments(vec![ResourceReference::from_instance(&middle)]),
        )
    }

    #[test]
    fn substitutions_reach_nested_reference_values_without_changing_occurrences() {
        let source = reference_resource();
        let replaced = substitute_bitvector_variable_in_resource(
            &source,
            Variable(100),
            &OldMachineTerm::constant(7),
        );
        let pointer = Address::symbolic(Variable(103));
        let replaced = substitute_pointer_variable_in_resource(&replaced, Variable(101), &pointer);
        let Resource::Instance(instance) = replaced else {
            unreachable!()
        };
        assert_eq!(
            instance.identity(),
            InstanceId::from_variable(Variable(202))
        );
        let middle = &instance.resource_arguments()[0];
        assert_eq!(middle.identity(), InstanceId::from_variable(Variable(201)));
        let leaf = &middle.description().resource_arguments()[0];
        assert_eq!(leaf.identity(), InstanceId::from_variable(Variable(200)));
        assert_eq!(
            leaf.description().arguments(),
            &[
                AlgebraicValue::Program(int32(7)),
                AlgebraicValue::Program(ProgramValue::pointer(pointer))
            ]
        );
        let mut variables = BTreeSet::new();
        collect_resource_bound_variables(&Resource::Instance(instance), &mut variables);
        assert!(!variables.contains(&Variable(100)));
        assert!(!variables.contains(&Variable(101)));
        assert!(!variables.contains(&Variable(102)));
        assert!(variables.contains(&Variable(103)));
    }

    #[test]
    fn both_collectors_visit_captured_values_but_not_observed_fields_or_identities() {
        let resource = reference_resource();
        let mut bound = BTreeSet::new();
        collect_resource_bound_variables(&resource, &mut bound);
        let mut bitvectors = BTreeSet::new();
        crate::kernel::reasoning::collect_resource_bitvector_variables(&resource, &mut bitvectors);
        // Free scalar variables belong to the bitvector collector; the
        // bound-variable collector includes symbolic pointer identities.
        assert!(!bound.contains(&Variable(100)));
        assert!(bound.contains(&Variable(101)));
        assert!(bitvectors.contains(&Variable(100)));
        assert!(!bound.contains(&Variable(102)));
        assert!(!bitvectors.contains(&Variable(102)));
        assert!(!bound.contains(&Variable(200)));
    }
}

#[cfg(test)]
mod checked_singleton_substitution_tests {
    use super::*;
    use crate::instrumentation::{self, TacticEvent, TacticWorkLimits, VerificationEvent};

    fn pointer_value(variable: Variable) -> Pointer {
        Pointer::new(Address::symbolic(variable), ProgramType::Int32Pointer)
    }

    fn pointer_term(variable: Variable) -> Term {
        Term::ProgramValue(ProgramValue::Pointer(pointer_value(variable)).into())
    }

    #[test]
    fn pointer_witness_substitution_preserves_connectives_and_binder_scopes() {
        let from = Variable(70_110);
        let captured = Variable(70_111);
        let leaf = Proposition::Equal(pointer_term(from), pointer_term(captured));
        let atom = Proposition::Equal(
            Term::Integer(IntegerTerm::var(from).into()),
            Term::Integer(IntegerTerm::var(from).into()),
        );
        let compound = Proposition::And(Box::new(atom.clone()), Box::new(leaf.clone()));
        assert_eq!(
            substitute_pointer_value_in_proposition(&compound, from, &pointer_value(captured))
                .unwrap(),
            Proposition::And(
                Box::new(atom),
                Box::new(Proposition::Equal(
                    pointer_term(captured),
                    pointer_term(captured)
                ))
            )
        );

        let source = crate::kernel::quantifiers::test_forall(
            Default::default(),
            captured,
            Sort::ProgramPointer(ProgramType::Int32Pointer),
            leaf.clone(),
        );
        let Proposition::ForAll { var, body, .. } =
            substitute_pointer_value_in_proposition(&source, from, &pointer_value(captured))
                .unwrap()
        else {
            panic!("the quantifier must survive");
        };
        assert_ne!(*var, captured);
        assert_eq!(
            *body,
            Proposition::Equal(pointer_term(captured), pointer_term(*var))
        );

        let shadowed = crate::kernel::quantifiers::test_exists(
            "shadowed".into(),
            from,
            Sort::ProgramPointer(ProgramType::Int32Pointer),
            leaf,
        );
        assert_eq!(
            substitute_pointer_value_in_proposition(&shadowed, from, &pointer_value(captured))
                .unwrap(),
            shadowed
        );
    }

    fn observed(variable: Variable) -> IntegerTerm {
        IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(variable),
        ))
    }

    fn proposition(variable: Variable) -> Proposition {
        Proposition::Equal(
            Term::Integer(observed(variable).into()),
            Term::Integer(IntegerTerm::var(variable).into()),
        )
    }

    #[test]
    fn checked_singleton_substitution_preserves_quantifier_carriers() {
        let variable = Variable(70_100);
        let leaf = proposition(variable);
        let replaced = substitute_machine_constant_in_pure_proposition(&leaf, variable, 7)
            .expect("the free machine variable is supported");
        assert_eq!(
            replaced,
            Proposition::Equal(
                Term::Integer(IntegerTerm::constant_i64(7).into()),
                Term::Integer(IntegerTerm::var(variable).into()),
            )
        );
        for sort in [Sort::ProgramInt32, Sort::Integer] {
            for exists in [false, true] {
                let wrap = |body| {
                    if exists {
                        crate::kernel::quantifiers::test_exists(
                            "bound".into(),
                            variable,
                            sort.clone(),
                            body,
                        )
                    } else {
                        crate::kernel::quantifiers::test_forall(
                            Default::default(),
                            variable,
                            sort.clone(),
                            body,
                        )
                    }
                };
                let expected = if sort == Sort::ProgramInt32 {
                    leaf.clone()
                } else {
                    replaced.clone()
                };
                assert_eq!(
                    substitute_machine_constant_in_pure_proposition(
                        &wrap(leaf.clone()),
                        variable,
                        7
                    ),
                    Ok(wrap(expected)),
                );
            }
        }
    }

    #[test]
    fn checked_singleton_substitution_returns_budget_refusal_without_a_partial_result() {
        let variable = Variable(70_101);
        let mut value = observed(variable);
        for _ in 0..64 {
            value = IntegerTerm::add(value.clone(), value.clone());
        }
        let source = Proposition::Equal(
            Term::Integer(value.into()),
            Term::Integer(observed(variable).into()),
        );
        assert!(substitute_machine_constant_in_pure_proposition(&source, variable, 7).is_ok());
        // These limits are below the 64 binary nodes plus their leaf. Avoid
        // a one-below-observed-work threshold: interning setup may already
        // be warm on the next invocation, independently of the traversal.
        for limit in [0, 4, 64] {
            let (result, _) = instrumentation::with_tactic_work_limits(
                TacticWorkLimits {
                    simple: limit,
                    smart: limit,
                    control: limit,
                },
                || {
                    instrumentation::collect(|| {
                        let tactic = TacticEvent {
                            source_tactic_path: None,
                            claim: "checked singleton substitution".into(),
                            tactic_index: 0,
                            tactic_name: "checked_singleton_substitution".into(),
                            class: "simple".into(),
                            statement_index: 0,
                            source_index: 0,
                        };
                        instrumentation::emit(VerificationEvent::TacticStarted(tactic.clone()));
                        let result =
                            substitute_machine_constant_in_pure_proposition(&source, variable, 7);
                        assert!(
                            instrumentation::exceeded_verification_limit_context().is_some(),
                            "limit {limit} must exhaust the selected traversal"
                        );
                        instrumentation::emit(VerificationEvent::TacticFailed(tactic));
                        result
                    })
                },
            );
            assert_eq!(result, Err(IntegerPureSubstitutionError::WorkLimitExceeded));
        }
    }

    /// Proof search instantiates quantified facts with this walk. When the
    /// tactic's budget runs out inside it, the instance is dropped (`None`)
    /// and the tactic reports an unsuccessful search; the walk must not
    /// panic or return a partly rewritten proposition.
    #[test]
    fn budgeted_search_substitution_drops_an_instance_when_the_budget_runs_out() {
        let variable = Variable(70_131);
        let mut value = observed(variable);
        for _ in 0..64 {
            value = IntegerTerm::add(value.clone(), value.clone());
        }
        let source = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual
                .condition(value, IntegerTerm::constant_i64(7)),
            true,
        );
        let witness = OldMachineTerm::var(Variable(70_132));
        assert!(
            try_substitute_bitvector_variable_in_proposition(&source, variable, &witness).is_some()
        );
        for limit in [0, 4, 64] {
            let (result, _) = instrumentation::with_tactic_work_limits(
                TacticWorkLimits {
                    simple: limit,
                    smart: limit,
                    control: limit,
                },
                || {
                    instrumentation::collect(|| {
                        let tactic = TacticEvent {
                            source_tactic_path: None,
                            claim: "budgeted search substitution".into(),
                            tactic_index: 0,
                            tactic_name: "close".into(),
                            class: "smart".into(),
                            statement_index: 0,
                            source_index: 0,
                        };
                        instrumentation::emit(VerificationEvent::TacticStarted(tactic.clone()));
                        let result = try_substitute_bitvector_variable_in_proposition(
                            &source, variable, &witness,
                        );
                        assert!(
                            instrumentation::exceeded_verification_limit_context().is_some(),
                            "limit {limit} must exhaust the walk"
                        );
                        instrumentation::emit(VerificationEvent::TacticFailed(tactic));
                        result
                    })
                },
            );
            assert_eq!(result, None, "limit {limit}");
        }
        // The scope is restored: an unbudgeted walk afterwards is unaffected.
        assert!(BUDGETED_WALK.with(|walk| walk.get().is_none()));
    }

    #[test]
    fn checked_singleton_substitution_refuses_unsupported_carriers() {
        let source = Proposition::Predicate {
            name: "opaque".into(),
            arguments: vec![Term::ArrayReadPoint(ProgramPoint::of_memory(
                &SymbolicMemory::new(),
            ))],
        };
        assert_eq!(
            substitute_machine_constant_in_pure_proposition(&source, Variable(70_103), 7),
            Err(IntegerPureSubstitutionError::UnsupportedCarrier),
        );
    }

    #[test]
    fn checked_singleton_substitution_preserves_predicate_arguments() {
        let variable = Variable(70_104);
        let source = Proposition::Predicate {
            name: "opaque".into(),
            arguments: vec![
                Term::Integer(observed(variable).into()),
                Term::Bitvector32(OldMachineTerm::var(variable).into()),
                Term::Integer(IntegerTerm::var(variable).into()),
            ],
        };
        assert_eq!(
            substitute_machine_constant_in_pure_proposition(&source, variable, 7),
            Ok(Proposition::Predicate {
                name: "opaque".into(),
                arguments: vec![
                    Term::Integer(IntegerTerm::constant_i64(7).into()),
                    Term::Bitvector32(OldMachineTerm::constant(7).into()),
                    Term::Integer(IntegerTerm::var(variable).into()),
                ],
            }),
        );
    }

    #[test]
    fn checked_singleton_substitution_bounds_deep_quantifier_setup() {
        let variable = Variable(70_105);
        let mut source = proposition(variable);
        // The body mentions none of these binders, so each quantifier is
        // built over its bound variable directly: closing 2048 of them one at
        // a time would rename through the growing chain each time.
        for index in 0..2048 {
            source = Proposition::ForAll {
                var: QuantifierBinder::of_height(index),
                sort: Sort::ProgramInt32,
                body: Box::new(source),
                name: Default::default(),
            };
        }
        // Borrow the source so its recursive drop occurs on the parent stack.
        // Setup must stop at its first checkpoint, before descending the chain.
        std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(192 * 1024)
                .spawn_scoped(scope, || {
                    let (result, _) = instrumentation::with_tactic_work_limits(
                        TacticWorkLimits {
                            simple: 0,
                            smart: 0,
                            control: 0,
                        },
                        || {
                            instrumentation::collect(|| {
                                let tactic = TacticEvent {
                                    source_tactic_path: None,
                                    claim: "deep singleton setup".into(),
                                    tactic_index: 0,
                                    tactic_name: "deep_singleton_setup".into(),
                                    class: "simple".into(),
                                    statement_index: 0,
                                    source_index: 0,
                                };
                                instrumentation::emit(VerificationEvent::TacticStarted(
                                    tactic.clone(),
                                ));
                                let result = substitute_machine_constant_in_pure_proposition(
                                    &source, variable, 7,
                                );
                                instrumentation::emit(VerificationEvent::TacticFailed(tactic));
                                result
                            })
                        },
                    );
                    assert_eq!(result, Err(IntegerPureSubstitutionError::WorkLimitExceeded));
                })
                .unwrap()
                .join()
                .unwrap();
        });
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/reasoning/substitution/checked_singleton_substitution_tests.rs"
        );
    }
}

#[cfg(test)]
#[test]
fn float_conversion_substitution_matches_direct_constant_cast() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(999950);
    let evaluate_cast_value = |value: ProgramValue, target_type: ProgramType| {
        let state = ExecutionState::new();
        let expression = SpecExpression::ProgramExpression(ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::value(value)),
            target_type,
            integer_mode: crate::kernel::IntegerCastMode::CConversion,
            pointee_struct: None,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        });
        crate::kernel::evaluate_checked_resource_value(
            &state,
            &expression,
            Some(&state),
            &PureFactContext::new(),
        )
        .unwrap()
        .0
    };
    let evaluate_cast = |value, target| evaluate_cast_value(value, target).into_native();
    let sources = [
        crate::kernel::int8(u32::MAX),
        crate::kernel::uint8(0xff),
        crate::kernel::int16(u32::MAX),
        crate::kernel::uint16(0xffff),
        crate::kernel::test_terms::int32_literal_value(16_777_217),
        crate::kernel::test_terms::int32_literal_value(i32::MIN as u32),
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
            OldMachineTerm::uint32_constant(u32::MAX),
        )),
        ProgramValue::int64_literal(i64::MIN),
        ProgramValue::uint64_literal(u64::MAX),
        crate::kernel::float32(OldMachineTerm::constant(0x80000000)),
        crate::kernel::float32(OldMachineTerm::constant(1)),
        crate::kernel::float32(OldMachineTerm::constant(0x7f800000)),
        crate::kernel::float32(OldMachineTerm::constant(0x7f800123)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x8000000000000000)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x3ff0000010000000)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x7ff0000000000000)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0xfff8000000000123)),
    ];
    for value in sources {
        for target in [ProgramType::Float32, ProgramType::Float64] {
            let (symbolic_value, literal) = match &value {
                ProgramValue::Float32(term) => (
                    crate::kernel::float32(OldMachineTerm::var(variable)),
                    MachineOperandView::Old(term.old_form()),
                ),
                ProgramValue::Float64(term) => (
                    crate::kernel::float64(OldMachineTerm::var(variable)),
                    MachineOperandView::Old(term.old_form()),
                ),
                _ => {
                    let (format, operand) = value
                        .written_integer_operand()
                        .expect("integer cast source");
                    (
                        format
                            .value_from_term(OldMachineTerm::var(variable))
                            .expect("written symbolic cast input"),
                        operand,
                    )
                }
            };
            let symbolic = evaluate_cast(symbolic_value, target);
            let term = match &symbolic {
                ProgramValue::Float32(term) => term.old_form(),
                ProgramValue::Float64(term) => term.old_form(),
                _ => unreachable!(),
            };
            let instantiated = substitute_bitvector_variable(term, variable, literal);
            let actual = if target == ProgramType::Float32 {
                crate::kernel::float32(instantiated)
            } else {
                crate::kernel::float64(instantiated)
            };
            assert_eq!(
                actual,
                evaluate_cast(value.clone(), target),
                "{:?} -> {target:?}",
                value
            );
        }
    }
    let nested = evaluate_cast(
        evaluate_cast(ProgramValue::int32_variable(variable), ProgramType::Float32),
        ProgramType::Float64,
    );
    let ProgramValue::Float64(nested) = nested else {
        unreachable!()
    };
    assert_eq!(
        crate::kernel::float64(substitute_bitvector_variable(
            nested.old_form(),
            variable,
            &OldMachineTerm::constant(16_777_217)
        )),
        evaluate_cast(
            evaluate_cast(
                crate::kernel::test_terms::int32_literal_value(16_777_217),
                ProgramType::Float32
            ),
            ProgramType::Float64
        ),
    );
    for source in [
        crate::kernel::float32(OldMachineTerm::constant(0x3fe00000)),
        crate::kernel::float64(OldMachineTerm::uint64_constant(0x3ffc000000000000)),
    ] {
        for target in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let (symbolic, literal) = match &source {
                ProgramValue::Float32(term) => (
                    crate::kernel::float32(OldMachineTerm::var(variable)),
                    term.old_form(),
                ),
                ProgramValue::Float64(term) => (
                    crate::kernel::float64(OldMachineTerm::var(variable)),
                    term.old_form(),
                ),
                _ => unreachable!(),
            };
            let symbolic = evaluate_cast_value(symbolic, target.program_type());
            let (_, operand) = symbolic
                .machine()
                .expect("written result of float-to-integer cast");
            let term = operand.written_predicate_operand();
            let actual = target
                .value_from_term(substitute_bitvector_variable(&term, variable, literal))
                .expect("written constant cast result");
            assert_eq!(actual, evaluate_cast(source.clone(), target.program_type()));
        }
    }
}

#[cfg(test)]
mod float_conversion_freshness_tests {
    use super::*;

    #[test]
    fn retained_float_conversion_freshness_preserves_nested_binders() {
        let _session = crate::kernel::VerificationSession::enter();
        let native = OldMachineTerm::opaque_conversion(
            "c_float32_to_int32",
            OldMachineTerm::opaque_conversion(
                "c_int32_to_float32",
                OldMachineTerm::RangeFold {
                    start: Box::new(OldMachineTerm::constant(0)),
                    end: Box::new(OldMachineTerm::var(Variable(999982))),
                    initial: Box::new(OldMachineTerm::constant(0)),
                    accumulator: Variable(999983),
                    item: Variable(999984),
                    body: Box::new(OldMachineTerm::var(Variable(999983))),
                },
            ),
        );
        let root =
            crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let mut expected = BTreeSet::new();
        collect_bitvector_bound_variables(&native, &mut expected);
        let mut actual = BTreeSet::new();
        collect_machine_bound_variables(MachineOperandView::Shared(&root), &mut actual);
        assert!(expected.contains(&Variable(999983)) && expected.contains(&Variable(999984)));
        assert_eq!(actual, expected);
    }
}

#[cfg(test)]
#[test]
fn stored_machine_freshness_collects_binders_in_guards_and_arms() {
    let _session = crate::kernel::VerificationSession::enter();
    let fold = |id| OldMachineTerm::RangeFold {
        start: Box::new(OldMachineTerm::constant(0)),
        end: Box::new(OldMachineTerm::var(Variable(999970))),
        initial: Box::new(OldMachineTerm::constant(0)),
        accumulator: Variable(id),
        item: Variable(id + 1),
        body: Box::new(OldMachineTerm::var(Variable(id))),
    };
    let native = OldMachineTerm::If {
        condition: crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            [&fold(999971), &OldMachineTerm::constant(1)],
        ),
        then_term: Box::new(fold(999973)),
        else_term: Box::new(fold(999975)),
    };
    let root =
        crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
    let value = ExecutionValue::Shared(root.clone());
    let expected = (999971..=999976).map(Variable).collect::<BTreeSet<_>>();
    let KernelTermNode::MachineIf { arguments } = root.node() else {
        panic!("expected a shared machine conditional");
    };
    let guard = StoredConditionTerm::from_root(arguments[0].clone()).unwrap();
    let before = crate::kernel::KernelTermExport::machine_export_count();
    for (term, binders) in [
        (
            Term::Bitvector32(StoredMachineTerm::from_value(value.clone()).unwrap()),
            expected.clone(),
        ),
        (Term::ProgramValue(value.into()), expected),
        (
            Term::Condition(guard),
            BTreeSet::from([Variable(999971), Variable(999972)]),
        ),
    ] {
        let mut actual = BTreeSet::new();
        collect_term_bound_variables(&term, &mut actual);
        assert_eq!(actual, binders);
    }
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        before
    );
    assert!(!root.has_cached_native_argument());
}

#[cfg(test)]
#[test]
fn pointer_condition_freshness_reads_offsets_and_slice_counts() {
    let _session = crate::kernel::VerificationSession::enter();
    let fold = |id| OldMachineTerm::RangeFold {
        start: Box::new(OldMachineTerm::constant(0)),
        end: Box::new(OldMachineTerm::var(Variable(50))),
        initial: Box::new(OldMachineTerm::constant(0)),
        accumulator: Variable(id),
        item: Variable(id + 1),
        body: Box::new(OldMachineTerm::var(Variable(id))),
    };
    let offset = AddressOffset::scaled_int32_node(fold(51), 4);
    let address = Address::symbolic(Variable(56)).with_offset(offset.clone());
    let pointer =
        Pointer::new(address.clone(), ProgramType::Int32Pointer).with_element_count(fold(53));
    let null = Address::null();
    let empty = Pointer::new(null.clone(), ProgramType::Int32Pointer)
        .with_element_count(OldMachineTerm::uint64_constant(0));
    for (condition, expected) in [
        (
            StoredConditionTerm::written_pointer_equal(&pointer, &empty),
            vec![51, 52, 53, 54],
        ),
        (
            StoredConditionTerm::written_address_equal(&address, &null),
            vec![51, 52],
        ),
        (
            StoredConditionTerm::written_offset_equal(&offset, &AddressOffset::constant(0)),
            vec![51, 52],
        ),
    ] {
        let leaf = KernelTermImport::default().stored_condition(&condition);
        let root = KernelTerm::boolean_equal_raw([leaf.clone(), leaf]);
        let proposition =
            Proposition::ConditionIs(StoredConditionTerm::from_root(root.clone()).unwrap(), true);
        let mut actual = BTreeSet::new();
        collect_proposition_bound_variables(&proposition, &mut actual);
        assert_eq!(actual, expected.into_iter().map(Variable).collect());
    }
}

#[cfg(test)]
#[test]
fn contract_offset_freshness_includes_retained_fold_binders() {
    let _session = crate::kernel::VerificationSession::enter();
    let end = Variable(999985);
    let accumulator = Variable(999986);
    let item = Variable(999987);
    let offset = AddressOffset::scaled_int32_node(
        OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::var(end)),
            initial: Box::new(OldMachineTerm::constant(0)),
            accumulator,
            item,
            body: Box::new(OldMachineTerm::var(accumulator)),
        },
        4,
    );
    let stored = crate::kernel::StoredPointerOffset::from(offset);
    let mut actual = BTreeSet::new();
    collect_term_bound_variables(&Term::PointerOffset(stored), &mut actual);
    assert_eq!(actual, BTreeSet::from([accumulator, item]));
}

#[cfg(test)]
#[test]
fn variable_substitution_keeps_contract_displacements_retained() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Variable(999989);
    let to = OldMachineTerm::constant(17);
    let input = AddressOffset::raw_add(
        AddressOffset::scaled_int32_node(OldMachineTerm::var(from), 4),
        AddressOffset::constant(16),
    );
    let stored = crate::kernel::StoredPointerOffset::from_written(&input.clone());
    let output = substitute_bitvector_variable_in_stored_offset(&stored, from, &to);
    let expected = substitute_bitvector_variable_in_pointer_offset(&input.clone(), from, &to);
    assert_eq!(output, crate::kernel::StoredPointerOffset::from(expected));
    assert!(!stored.has_cached_native_offset());
    assert!(!output.has_cached_native_offset());

    let unchanged = substitute_bitvector_variable_in_stored_offset(&stored, Variable(999990), &to);
    assert_eq!(unchanged.root(), stored.root());
    assert!(!unchanged.has_cached_native_offset());
}

#[cfg(test)]
#[test]
fn collect_bound_variables_from_both_integer_comparison_operands_without_export() {
    use crate::kernel::IntegerComparisonOperator as Op;
    let _session = crate::kernel::VerificationSession::enter();
    let [a, b, c] = [Variable(999991), Variable(999992), Variable(999993)];
    let left = IntegerTerm::add(IntegerTerm::var(a), IntegerTerm::var(b));
    let right = IntegerTerm::var(c);
    for op in [
        Op::Equal,
        Op::NotEqual,
        Op::LessThan,
        Op::LessEqual,
        Op::GreaterThan,
        Op::GreaterEqual,
    ] {
        let condition = op.written(left.clone().into(), right.clone().into());
        let mut variables = BTreeSet::new();
        let exports = crate::kernel::KernelTermExport::integer_export_count();
        collect_stored_condition_bound_variables(&condition, &mut variables);
        assert_eq!(variables, BTreeSet::from([a, b, c]), "{op:?}");
        assert_eq!(
            crate::kernel::KernelTermExport::integer_export_count(),
            exports,
            "{op:?}"
        );
    }
}

#[test]
fn term_substitution_keeps_shared_word_and_program_value_operands() {
    use crate::kernel::{KernelTermExport, MachineBinaryOp};
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let [from, other, to] = [Variable(991_930), Variable(991_931), Variable(991_932)];
    let leaf = |v| KernelTermImport::default().machine(format, &OldMachineTerm::var(v));
    let root =
        KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [leaf(from), leaf(other)]);
    let value = ExecutionValue::Shared(root);
    let source = [
        Term::Bitvector32(StoredMachineTerm::from_value(value.clone()).unwrap()),
        Term::ProgramValue(value.clone().into()),
    ];
    let expected =
        KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [leaf(to), leaf(other)]);
    let exports = KernelTermExport::machine_export_count();
    let replacement = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Multiply,
        [leaf(to), leaf(other)],
    );
    let proposition = Proposition::Equal(source[0].clone(), source[1].clone());
    let Proposition::Equal(Term::Bitvector32(word), Term::ProgramValue(program_value)) =
        crate::kernel::substitute_int32_variable_in_proposition(
            &proposition,
            from,
            StoredMachineTerm::from_value(replacement.clone().into()).unwrap(),
        )
    else {
        panic!("expected both stored machine words");
    };
    let replaced = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [replacement.clone(), leaf(other)],
    );
    assert_eq!(word.root(), Some(&replaced));
    assert_eq!(program_value.value().shared(), Some(&replaced));
    let SpecExpression::Value(spec_value) = substitute_bitvector_variable_in_spec_expression(
        &SpecExpression::Value(value.clone().into()),
        from,
        MachineOperandView::Shared(&replacement),
    ) else {
        panic!("expected a rewritten spec value");
    };
    assert_eq!(spec_value.root(), Some(&replaced));
    let condition = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::LessThan,
        [leaf(from), leaf(other)],
    );
    let rewritten = substitute_bitvector_variable_in_common_condition(
        &condition,
        from,
        MachineOperandView::Shared(&replacement),
    )
    .unwrap();
    assert_eq!(
        rewritten,
        KernelTerm::boolean_comparison(
            format,
            CompareRelation::LessThan,
            [replacement.clone(), leaf(other)],
        )
    );
    let written = OldMachineTerm::var(to);
    for term in source {
        for (replacement, expected) in [
            (MachineOperandView::Old(&written), &expected),
            (MachineOperandView::Shared(&replacement), &replaced),
        ] {
            let rewritten = substitute_bitvector_variable_in_term(&term, from, replacement);
            let root = match &rewritten {
                Term::Bitvector32(word) => word.root(),
                Term::ProgramValue(word) => word.root(),
                _ => panic!("expected machine carrier"),
            };
            assert_eq!(root, Some(expected));
        }
    }
    let address = Address::symbolic(Variable(991_933));
    let key = (address.clone(), ProgramType::Int32);
    let cell = StoredMemoryValue::observed(value);
    let mut memory = SymbolicMemory::new();
    std::sync::Arc::make_mut(&mut memory.cells).insert_retained(address.clone(), cell.clone());
    std::sync::Arc::make_mut(&mut memory.union_cells).insert(key.clone(), cell);
    for (operand, root) in [
        (MachineOperandView::Old(&written), &expected),
        (MachineOperandView::Shared(&replacement), &replaced),
    ] {
        let rewritten = substitute_bitvector_variable_in_memory(&memory, from, operand);
        assert_eq!(
            rewritten.cells.get_retained(&address).unwrap().shared(),
            Some(root)
        );
        let union = rewritten.union_cells.get(&key).unwrap();
        assert!(union.is_observed());
        assert_eq!(union.value().shared(), Some(root));
        if let MachineOperandView::Shared(replacement) = operand {
            let Some(crate::kernel::MemoryConstructionKind::Transform { arguments, .. }) =
                rewritten.diagnostic_construction()
            else {
                panic!("expected memory substitution provenance");
            };
            assert_eq!(arguments[1].shared(), Some(replacement));
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[cfg(test)]
mod scalar_producer_bound_variable_tests {
    use super::*;
    use crate::kernel::{
        ApplicationSlot, PointerIntegerKind, PointerIntegerValue, RetainedProgramValue,
    };

    /// Non-compound scalar call arguments whose values carry bound variables.
    fn scalar_arguments() -> Vec<ProgramValue> {
        let ty = TypeParameterName::intern("ScalarProducerT").algebraic_type();
        let seed = |variable| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "scalar_seed".into(),
                arguments: vec![PureFunctionArgument::Integer(
                    IntegerTerm::Variable(Variable(variable)).into(),
                )],
            },
        };
        let call = |name: &str, variable| OldMachineTerm::ClickFunctionApplication {
            name: name.into(),
            arguments: vec![
                PureFunctionArgument::Integer(IntegerTerm::Variable(Variable(variable)).into()),
                PureFunctionArgument::algebraic(seed(variable + 1)),
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let pointer = Pointer::new(
            Address::symbolic(Variable(1_012_900)),
            ProgramType::Int32Pointer,
        );
        let numeric = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(call(
            "scalar_numeric",
            1_012_910,
        )));
        let bound = OldMachineTerm::ClickFunctionApplication {
            name: "scalar_bound".into(),
            arguments: vec![PureFunctionArgument::algebraic(AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Variable(Variable(1_012_950)),
            })],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        vec![
            crate::kernel::float32(bound),
            crate::kernel::float32(call("scalar_float32", 1_012_920)),
            crate::kernel::float64(call("scalar_float64", 1_012_930)),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                OldMachineTerm::var(Variable(1_012_940)),
            )),
            ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(numeric.clone()),
                pointer: Box::new(pointer.clone()),
                kind: PointerIntegerKind::Exact,
            }),
            ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(numeric),
                pointer: Box::new(pointer.with_type(ProgramType::VoidPointer)),
                kind: PointerIntegerKind::Tagged,
            }),
        ]
    }

    /// Retained word fields of a resource walk their machine operand and
    /// visit exactly the bound variables of their compatibility export.
    #[test]
    fn a_retained_word_field_keeps_its_exported_bound_variables() {
        let _session = crate::kernel::VerificationSession::enter();
        let words: Vec<AlgebraicValue> = scalar_arguments()
            .into_iter()
            .filter(|value| {
                crate::kernel::MachineIntegerType::from_program_type(value.program_type()).is_some()
            })
            .map(AlgebraicValue::Program)
            .collect();
        assert!(words.len() >= 2, "no word arguments");
        let fields = crate::kernel::ResourceFieldValues::from_minted(words);
        let mut words = 0;
        let mut retained = BTreeSet::new();
        collect_resource_field_bound_variables(&fields, &mut retained);
        let mut exported = BTreeSet::new();
        for index in 0..fields.len() {
            words += usize::from(
                fields
                    .retained_program(index)
                    .and_then(ExecutionValue::machine)
                    .is_some(),
            );
            collect_algebraic_value_bound_variables(fields.get(index).unwrap(), &mut exported);
        }
        assert!(words > 0, "no retained word field was built");
        assert!(!exported.is_empty(), "the exports carry no bound variables");
        assert_eq!(retained, exported);
    }

    /// A retained pointer field, borrowed as its written pointer, binds
    /// exactly the variables its compatibility export binds.
    #[test]
    fn a_retained_pointer_field_keeps_its_exported_bound_variables() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = |variable| Address::symbolic(Variable(variable));
        let plain = Pointer::new(address(1_099_500), ProgramType::Int32Pointer);
        let pointers = vec![
            plain.clone(),
            plain.clone().with_test_provenance(address(1_099_501)),
            plain.clone().with_address(Address::new(
                AddressBase::Symbolic(Variable(1_099_502)),
                AddressOffset::constant(8),
            )),
            plain.with_element_count(OldMachineTerm::var(Variable(1_099_503))),
        ];
        let fields = crate::kernel::ResourceFieldValues::from_minted(
            pointers
                .into_iter()
                .map(|pointer| AlgebraicValue::Program(ProgramValue::Pointer(pointer)))
                .collect(),
        );
        let mut borrowed = 0;
        let mut retained = BTreeSet::new();
        collect_resource_field_bound_variables(&fields, &mut retained);
        let mut exported = BTreeSet::new();
        for index in 0..fields.len() {
            borrowed += usize::from(
                fields
                    .retained_program(index)
                    .and_then(|value| match value {
                        ExecutionValue::Shared(root) => root.pointer_payload(),
                        ExecutionValue::Native(_) => None,
                    })
                    .and_then(crate::kernel::SharedPointer::written_view)
                    .is_some(),
            );
            collect_algebraic_value_bound_variables(fields.get(index).unwrap(), &mut exported);
        }
        assert!(borrowed > 0, "no retained pointer field was borrowed");
        assert!(!exported.is_empty(), "the exports carry no bound variables");
        assert_eq!(retained, exported);
    }

    /// The retained walk of a scalar call argument visits exactly the bound
    /// variables its compatibility export visited, for shared producers built
    /// by the call-slot constructor and as reached through a mixed call.
    #[test]
    fn a_scalar_call_argument_keeps_its_exported_bound_variables() {
        let _session = crate::kernel::VerificationSession::enter();
        let arguments = scalar_arguments();
        let mut shared = 0;
        let mut bound_found = false;
        for value in &arguments {
            let slot = ApplicationSlot::new(PureFunctionArgument::Value(value.clone()));
            let ApplicationSlot::Scalar { producer, .. } = &slot else {
                panic!("scalar slot {value:?}");
            };
            assert!(
                slot.retained_compound_machine_argument().is_none(),
                "{value:?}"
            );
            shared += usize::from(producer.value().shared().is_some());
            let mut retained = BTreeSet::new();
            collect_scalar_producer_bound_variables(producer, &mut retained);
            let mut exported = BTreeSet::new();
            collect_program_value_bound_variables(producer.old_form(), &mut exported);
            assert_eq!(retained, exported, "{value:?}");
            bound_found |= retained.contains(&Variable(1_012_950));
        }
        assert!(shared > 0, "no shared scalar producer was built");
        assert!(
            bound_found,
            "the algebraic variable argument was not visited"
        );

        let call = OldMachineTerm::ClickFunctionApplication {
            name: "scalar_observe".into(),
            arguments: arguments
                .into_iter()
                .map(PureFunctionArgument::Value)
                .collect(),
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let stored = RetainedProgramValue::from(ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_written_word(call),
        ));
        let root = stored.root().expect("retained mixed call");
        let Some(crate::kernel::WrittenWordSlot::MixedCall(call)) = root.node().written_word_slot()
        else {
            panic!("selected mixed call");
        };
        let mut exported = BTreeSet::new();
        for slot in call.parts().1 {
            let ApplicationSlot::Scalar { producer, .. } = slot else {
                panic!("scalar slot");
            };
            collect_program_value_bound_variables(producer.old_form(), &mut exported);
        }
        let mut retained = BTreeSet::new();
        collect_shared_bound_variables(root, &mut retained);
        assert_eq!(retained, exported);
    }
}
