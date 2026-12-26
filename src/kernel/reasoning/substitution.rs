use super::*;
use crate::kernel::RetainedInt64;
use crate::kernel::{CompareRelation, SharedAddress, SharedAddressOffset, WrittenPointerEquality};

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
    /// Reinterpret a substituted 32-bit literal at its stored carrier when
    /// it fits. A literal contains no other substitution sites.
    fn stored_program_value(&self, value: &ExecutionValue) -> ExecutionValue {
        let rewritten = self.expression_value(value);
        if let Some(root) = rewritten.shared()
            && let KernelTermNode::MachineLiteral(literal) = root.node()
            && let Some(format) = MachineIntegerType::from_program_type(rewritten.program_type())
            && value.shared() != Some(root)
            && let Some(bits) = MachineOperandView::Shared(root).written_word32()
        {
            match format {
                MachineIntegerType::Int8 if i8::try_from(bits as i32).is_ok() => {
                    return KernelTerm::written_machine_literal(format, u128::from(bits as u8))
                        .into();
                }
                MachineIntegerType::UInt8 if u8::try_from(bits).is_ok() => {
                    return KernelTerm::written_machine_literal(format, u128::from(bits)).into();
                }
                MachineIntegerType::Int16 if i16::try_from(bits as i32).is_ok() => {
                    return KernelTerm::written_machine_literal(format, u128::from(bits as u16))
                        .into();
                }
                MachineIntegerType::UInt32
                    if matches!(literal.written_bits(), (MachineIntegerType::Int32, _)) =>
                {
                    return KernelTerm::written_machine_literal(format, u128::from(bits)).into();
                }
                MachineIntegerType::UInt16 if u16::try_from(bits).is_ok() => {
                    return KernelTerm::written_machine_literal(format, u128::from(bits)).into();
                }
                _ => {}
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

    fn program_expression(&self, expression: &ProgramExpression) -> ProgramExpression {
        walk_program_expression(self, expression)
    }

    fn memory(&self, memory: &SymbolicMemory) -> SymbolicMemory;
    fn algebraic_read(
        &self,
        point: &ProgramPoint,
        pointer: &Address,
        ty: &crate::kernel::AlgebraicType,
    ) -> (ProgramPoint, Address);
    fn stored_algebraic_root(&self, root: &KernelTerm) -> KernelTerm;
    fn algebraic_term(&self, term: &AlgebraicTerm) -> AlgebraicTerm {
        walk_native_algebraic_term(term, self)
    }
    fn algebraic_field(
        &self,
        term: &crate::kernel::StoredAlgebraicTerm,
    ) -> crate::kernel::StoredAlgebraicTerm {
        if let Some(root) = term.root() {
            return crate::kernel::StoredAlgebraicTerm::from_root(self.stored_algebraic_root(root))
                .expect("substitution preserves the datatype");
        }
        let input = term.old_form();
        let rewritten = self.algebraic_term(input);
        if rewritten == *input {
            term.clone()
        } else {
            rewritten.into()
        }
    }
    fn spec_expression(&self, expression: &SpecExpression) -> SpecExpression;
    fn spec_integer(&self, expression: &SpecIntegerExpression) -> SpecIntegerExpression;
    fn spec_proposition(&self, proposition: &SpecProposition) -> SpecProposition;
}

/// The source of a bit-vector variable rewrite: the variable as a typed
/// root. A variable source matches its occurrences by identity at every
/// width, and the shared walker re-reads it at each format it meets.
fn rewrite_source(variable: Variable) -> KernelTerm {
    KernelTerm::variable(
        KernelType::Program(crate::kernel::ProgramType::Int32),
        variable,
    )
}

struct BitvectorSubstitution<'a> {
    from: Variable,
    /// The replacement's root, as the checked walker substitutes it.
    root: &'a KernelTerm,
}

impl<'a> BitvectorSubstitution<'a> {
    fn from_operand(from: Variable, to: &'a KernelTerm) -> Self {
        Self { from, root: to }
    }

    fn operand(&self) -> &'a KernelTerm {
        self.root
    }

    fn boolean_word(&self, word: &crate::kernel::RetainedBool) -> crate::kernel::RetainedBool {
        use crate::kernel::RetainedBool;
        use crate::kernel::proof::term_rewrite::{TermRewrite, without_match_reduction};
        let root = word.operand_root();
        if let KernelTermNode::Match(matched) = root.node() {
            let source = rewrite_source(self.from);
            let mut rewrite = TermRewrite::for_bits(&source, self.operand());
            rewrite.enable_registered_load_resolution();
            let next = without_match_reduction(|| rewrite.retained_match(matched))
                .expect("Boolean match substitution");
            return RetainedBool::from_control_flow(&next.into_term())
                .expect("program Boolean match");
        }
        let rewritten = if let Some((destination, guard)) = word.cast_operand() {
            let guard = StoredConditionTerm::from_root(guard.clone()).expect("Boolean guard");
            let condition = self.stored_condition(&guard);
            if condition.operand_view().constant().is_none() {
                return RetainedBool::cast(destination, &condition);
            }
            KernelTerm::boolean_cast(destination, condition.kernel_operand())
                .with_machine_observation_type(MachineIntegerType::UInt8)
        } else {
            // A raw byte is not a truth test. Substituting the byte 2 must
            // leave 2, including inside a Boolean argument.
            let stored = StoredMachineTerm::from_root(root.clone()).expect("Boolean byte");
            self.stored_word(&stored)
                .producer_root()
                .expect("substituted byte")
        };
        if &rewritten == root {
            return word.clone();
        }
        RetainedBool::from_exact_root(&rewritten).expect("retained Boolean byte")
    }

    fn fold_child(&self, root: &KernelTerm) -> KernelTerm {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        let from = rewrite_source(self.from);
        let mut rewrite = TermRewrite::for_bits(&from, self.operand());
        rewrite.enable_registered_load_resolution();
        let rewritten = rewrite.shared_machine_operand(root);
        if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
            return refused_substitution(error, root.clone());
        }
        rewritten.expect("machine fold child")
    }

    fn machine_fold(&self, fold: &KernelFold) -> KernelTerm {
        let [start, end, initial, body] = &fold.arguments;
        let mut body = body.clone();
        let mut binders = [fold.accumulator, fold.item];
        if !binders.contains(&self.from) {
            let replacement = super::variable_collection::machine_capture_variables(
                MachineOperandView::Shared(self.operand()),
            );
            if binders.iter().any(|binder| replacement.contains(binder)) {
                let mut reserved = replacement.clone();
                reserved.extend([self.from, fold.accumulator, fold.item]);
                let operand = MachineOperandView::Shared(&body);
                reserved.extend(super::variable_collection::machine_capture_variables(
                    operand,
                ));
                collect_machine_bound_variables(&body, &mut reserved);
                let mut fresh = KernelVariableGenerator::fresh_for(0, reserved);
                for binder in &mut binders {
                    if replacement.contains(binder) {
                        let next = fresh.next();
                        let renamed = rewrite_source(next);
                        body = BitvectorSubstitution::from_operand(*binder, &renamed)
                            .fold_child(&body);
                        *binder = next;
                    }
                }
            }
            body = self.fold_child(&body);
        }
        let [accumulator, item] = binders;
        let result = fold
            .rewritten(
                accumulator,
                item,
                [
                    self.fold_child(start),
                    self.fold_child(end),
                    self.fold_child(initial),
                    body,
                ],
            )
            .expect("type-preserving fold substitution");
        result
            .simplify_machine()
            .unwrap_or_else(|| result.into_term())
    }

    fn pointer_value(&self, pointer: &Pointer) -> Pointer {
        let Some(source) = pointer.counted_application() else {
            return pointer.map_pointers(
                |address| self.pointer(address),
                |count| {
                    // Slice metadata is a usize word, even when the pointer
                    // appears inside a mathematical function argument.
                    let word = StoredMachineTerm::new(MachineIntegerType::UInt64, count.clone());
                    self.stored_word(&word).operand_root().clone()
                },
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
            mapped.with_replaced_element_count(KernelTerm::application_count(&count))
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
    fn stored_word(&self, word: &StoredMachineTerm) -> StoredMachineTerm {
        if word.operand_view().variable() == Some(&self.from) {
            let replacement = self.operand();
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
                let Some(next) = substitute_through_load_variable(*var, self.from, self.operand())
                else {
                    return word.clone();
                };
                next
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
                let source = rewrite_source(self.from);
                let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits(
                    &source,
                    self.operand(),
                );
                let rewritten = rewrite.shared_machine_operand(root);
                if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
                    return refused_substitution(error, word.clone());
                }
                rewritten.expect("substitution rewrites a stored word's root")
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
        let source = rewrite_source(self.from);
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
        // A typed call or a scoped match may have no native Integer
        // application. Its own slots still support this substitution.
        let result = rewrite.rewrite_operand(&root);
        if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
            return refused_substitution(error, root);
        }
        result.expect("substitution of a retained Integer")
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
            Term::Integer(integer) => Term::Integer(match integer.root() {
                Some(root) => crate::kernel::StoredIntegerTerm::from_root(
                    self.stored_integer_root(root.clone()),
                )
                .expect("substituted Integer field"),
                None => self.integer(integer.old_form()).into(),
            }),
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
        let operands = operands.map(|operand| {
            let root = KernelTerm::written_machine_operand_view(format, operand);
            self.stored_word(&StoredMachineTerm::new(format, root))
        });
        let views = operands.each_ref().map(StoredMachineTerm::operand_view);
        Some(if crate::kernel::proof::term_rewrite::renaming() {
            StoredConditionTerm::machine_overflows_views(format, operation, views)
        } else {
            StoredConditionTerm::machine_overflows(format, operation, views)
        })
    }
    fn program_value(&self, value: &ProgramValue) -> ProgramValue {
        substitute_bitvector_variable_in_program_value(value, self.from, self.operand())
    }
    fn expression_value(&self, value: &ExecutionValue) -> ExecutionValue {
        if let Some(root) = value.shared() {
            let source = rewrite_source(self.from);
            if let Some(rewritten) =
                crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, self.operand())
                    .shared_machine_operand(root)
            {
                return rewritten.into();
            }
        }
        self.program_value(&value.native()).into()
    }
    fn memory(&self, memory: &SymbolicMemory) -> SymbolicMemory {
        substitute_bitvector_variable_in_memory(memory, self.from, self.operand())
    }
    fn algebraic_read(
        &self,
        point: &ProgramPoint,
        pointer: &Address,
        ty: &crate::kernel::AlgebraicType,
    ) -> (ProgramPoint, Address) {
        if point.is_entry_read() {
            return (point.clone(), self.pointer(pointer));
        }
        let read = AlgebraicTermNode::written_memory_read(point, pointer, ty);
        let parts @ (_, _, kind) = read.written_read_parts();
        let rewritten = substitute_structural_read(parts, self.from, self.operand(), || {
            crate::kernel::eval::read_observation_at(read.written_read_parts()).bytes
        });
        let read = rewritten.map_or(read, |cell| cell.written_read(kind));
        let (point, pointer, _) = read.written_read_parts();
        (point.clone(), pointer.clone())
    }
    fn stored_algebraic_root(&self, root: &KernelTerm) -> KernelTerm {
        use crate::kernel::primitives::structure::WalkError;
        use crate::kernel::proof::term_rewrite::TermRewrite;
        let source = rewrite_source(self.from);
        let mut rewrite = TermRewrite::for_bits_checked(&source, self.operand());
        let result = walk_algebraic_root(root, self, |term| {
            if term.ty() == &KernelType::Integer {
                return Some(self.stored_integer_root(term.clone()));
            }
            if let Some(word) = StoredMachineTerm::from_root(term.clone()) {
                return Some(self.stored_word(&word).operand_root().clone());
            }
            rewrite.rewrite_operand(term)
        });
        if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
            return refused_substitution(error, root.clone());
        }
        match result {
            Ok(value) => value,
            Err(WalkError::Work) => refused_substitution(
                IntegerPureSubstitutionError::WorkLimitExceeded,
                root.clone(),
            ),
            Err(_) => refused_substitution(
                IntegerPureSubstitutionError::UnsupportedCarrier,
                root.clone(),
            ),
        }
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
    fn stored_word(&self, word: &StoredMachineTerm) -> StoredMachineTerm {
        // A numeric address is a leaf of the machine traversal. Its pointer
        // still participates in substitution, including the selected class.
        if matches!(
            word.operand_root().node(),
            KernelTermNode::IntegerAddress { .. }
        ) {
            return StoredMachineTerm::from_value(self.expression_value(word.value()))
                .expect("an address projection stays a machine word");
        }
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
    fn memory(&self, memory: &SymbolicMemory) -> SymbolicMemory {
        substitute_pointer_variable_in_memory(memory, self.from, self.to)
    }
    fn algebraic_read(
        &self,
        point: &ProgramPoint,
        pointer: &Address,
        ty: &crate::kernel::AlgebraicType,
    ) -> (ProgramPoint, Address) {
        if point.is_entry_read() {
            return (point.clone(), self.pointer(pointer));
        }
        let read = AlgebraicTermNode::written_memory_read(point, pointer, ty);
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(
            self.from, self.to,
        );
        if let Some(read) = rewrite.rewrite_algebraic_read(&read)
            && rewrite.refusal().is_none()
            && let Some(AlgebraicTermNode::MemoryLoad { point, pointer }) =
                AlgebraicTermNode::from_written_memory_read(&read, ty)
        {
            return (point, *pointer);
        }
        (point.clone(), pointer.clone())
    }
    fn stored_algebraic_root(&self, root: &KernelTerm) -> KernelTerm {
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(
            self.from, self.to,
        );
        walk_algebraic_root(root, self, |term| rewrite.rewrite_operand(term))
            .unwrap_or_else(|_| root.clone())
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

pub(crate) fn substitute_bitvector_variable_in_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &KernelTerm,
) -> Proposition {
    walk_proposition(proposition, &BitvectorSubstitution::from_operand(from, to))
}

/// Substitution for proof search: `None` when the enclosing work budget runs
/// out during the walk. The exhaustion is already recorded as the tactic's
/// pending limit, so the search drops this instance and the tactic reports an
/// unsuccessful search instead of a partial proposition.
pub(crate) fn try_substitute_bitvector_variable_in_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &KernelTerm,
) -> Option<Proposition> {
    budgeted_walk(|| walk_proposition(proposition, &BitvectorSubstitution::from_operand(from, to)))
}

/// [`try_substitute_bitvector_variable_in_proposition`] on one machine word.
pub(in crate::kernel) fn try_substitute_bitvector_variable_in_word(
    word: &StoredMachineTerm,
    from: Variable,
    to: &KernelTerm,
) -> Option<StoredMachineTerm> {
    budgeted_walk(|| substitute_bitvector_variable_in_word(word, from, to))
}

/// [`try_substitute_bitvector_variable_in_proposition`] on one address offset.
pub(in crate::kernel) fn try_substitute_bitvector_variable_in_pointer_offset(
    offset: &AddressOffset,
    from: Variable,
    to: &KernelTerm,
) -> Option<AddressOffset> {
    budgeted_walk(|| substitute_bitvector_variable_in_pointer_offset(offset, from, to))
}

fn budgeted_walk<T>(walk: impl FnOnce() -> T) -> Option<T> {
    let previous = BUDGETED_WALK.with(|walk| walk.replace(Some(false)));
    let result = walk();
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
pub(in crate::kernel) fn restate_loop_exit_scalar(
    proposition: &Proposition,
    from: Variable,
    to: &KernelTerm,
) -> Proposition {
    substitute_bitvector_variable_in_proposition(proposition, from, to)
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_execution_statement(
    statement: &ProgramStatement,
    from: Variable,
    to: &KernelTerm,
) -> ProgramStatement {
    walk_execution_statement(statement, &BitvectorSubstitution::from_operand(from, to))
}

#[cfg(test)]
fn substitute_bitvector_variable_in_execution_state(
    state: &ExecutionState,
    from: Variable,
    to: &KernelTerm,
) -> ExecutionState {
    walk_execution_state(state, &BitvectorSubstitution::from_operand(from, to))
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_resource(
    resource: &Resource,
    from: Variable,
    to: &KernelTerm,
) -> Resource {
    walk_resource(resource, &BitvectorSubstitution::from_operand(from, to))
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_program_function(
    function: &ProgramFunction,
    from: Variable,
    to: &KernelTerm,
) -> ProgramFunction {
    walk_program_function(function, &BitvectorSubstitution::from_operand(from, to))
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_resource_spec(
    resource: &ResourceSpec,
    from: Variable,
    to: &KernelTerm,
) -> ResourceSpec {
    walk_resource_spec(resource, &BitvectorSubstitution::from_operand(from, to))
}

pub(crate) fn substitute_pointer_variable_in_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &Address,
) -> Proposition {
    walk_proposition(proposition, &PointerSubstitution { from, to })
}

/// Bind a pointer witness without discarding its subobject provenance.
pub fn substitute_pointer_value_in_proposition(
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
            has_a_view: definition.has_a_view,
            nests_a_view: definition.nests_a_view,
            authorized: definition.authorized,
            sealed: definition.sealed,
            reaches_population: definition.reaches_population,
            may_own_allocation: definition.may_own_allocation,
            owned_footprint_unnamed: definition.owned_footprint_unnamed,
            footprint_reads_memory: definition.footprint_reads_memory,
            footprint_reads_only_owned_cells: definition.footprint_reads_only_owned_cells,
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
        shared_static_storage: function.shared_static_storage,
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
            result.arguments = walk_resource_fields(&instance.arguments, s);
            result.fields = walk_resource_fields(&instance.fields, s);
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
            arguments: walk_resource_fields(arguments, s),
        },
        Resource::Token { name, arguments } => Resource::Token {
            name: name.clone(),
            arguments: walk_resource_fields(arguments, s),
        },
    }
}

/// Resource fields walked as they are stored: a retained field through its
/// root, a native input in place.
fn walk_resource_fields<S: VariableSubstitution + ?Sized>(
    fields: &ResourceFieldValues,
    s: &S,
) -> ResourceFieldValues {
    let walked = ResourceFieldValues::from_stored((0..fields.len()).map(|index| {
        match fields.stored_field(index).expect("field index") {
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
                StoredResourceField::Algebraic(s.stored_algebraic_root(&root))
            }
        }
    }));
    match fields.moment() {
        Some(moment) => walked.with_moment(Some(crate::kernel::primitives::ResourceMoment {
            memory: crate::kernel::intern_memory_ref(&s.memory(moment.memory())),
            point: moment.point.clone(),
            while_held: moment.while_held,
        })),
        None => walked,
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
                    program_type,
                    slot,
                    constant,
                } => LocalBinding::ArrayObject {
                    program_type: *program_type,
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
        opened_resource_views: state.opened_resource_views.clone(),
        held_since: None,
        thread_ledger: state.thread_ledger.clone(),
        mutex_ledger: state.mutex_ledger.clone(),
        mutex_input_reservations: state.mutex_input_reservations.clone(),
        opaque_mutex_acquisitions: state.opaque_mutex_acquisitions.clone(),
        named_authorities: state.named_authorities.clone(),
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
        returns_record: state.returns_record,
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
        ProgramStatement::AssertSeparate {
            left,
            right,
            access_types,
            label,
        } => ProgramStatement::AssertSeparate {
            left: s.program_expression(left),
            right: s.program_expression(right),
            access_types: *access_types,
            label: label.clone(),
        },
        ProgramStatement::Assert {
            condition,
            exact,
            label,
        } => ProgramStatement::Assert {
            condition: s.program_expression(condition),
            exact: *exact,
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

/// Rebuild arithmetic once per shared node. The stored-word operations own
/// atomic reads and conversions, while a fold or match must enter its own
/// scope before rewriting any of its children.
fn substitute_machine_root<S: VariableSubstitution + ?Sized>(
    root: &KernelTerm,
    substitution: &S,
    results: &mut std::collections::HashMap<u64, KernelTerm>,
) -> Option<KernelTerm> {
    crate::kernel::memory_history::map_machine_root(
        root,
        |node| {
            let word = StoredMachineTerm::from_root(node.clone())?;
            Some(substitution.stored_word(&word).operand_root().clone())
        },
        crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node,
        |_| true,
        |node| {
            if !matches!(
                node.node(),
                KernelTermNode::Fold(_) | KernelTermNode::Match(_)
            ) {
                return Ok(None);
            }
            let value = substitution.expression_value(&ExecutionValue::Shared(node.clone()));
            let (format, root) = value.machine().ok_or(())?;
            Ok(Some(root.with_machine_observation_type(format)))
        },
        |guard| {
            let field = StoredConditionTerm::from_root(guard.clone())?;
            Some(substitution.stored_condition(&field).kernel_operand())
        },
        results,
    )
}

fn substitute_machine_operand<S: VariableSubstitution + ?Sized>(
    value: &SharedMachineIntegerTerm,
    substitution: &S,
) -> SharedMachineIntegerTerm {
    let root = value.producer();
    let Some(next) = substitute_machine_root(root, substitution, &mut Default::default()) else {
        return refused_substitution(unfinished_walk(), value.clone());
    };
    if next == *root {
        return value.clone();
    }
    SharedMachineIntegerTerm::from_shared(value.ty(), next)
        .expect("machine substitution preserves the operand type")
}

fn walk_pure_function_argument<S: VariableSubstitution + ?Sized>(
    argument: &PureFunctionArgument,
    s: &S,
) -> PureFunctionArgument {
    match argument {
        PureFunctionArgument::Integer(value) => {
            let stored = crate::kernel::StoredIntegerTerm::from_root(value.root().clone())
                .expect("Integer argument");
            let Term::Integer(next) = s.term(&Term::Integer(stored)) else {
                unreachable!("substitution preserves the argument type")
            };
            PureFunctionArgument::Integer(next.into_shared())
        }
        PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(value)) => {
            let next = substitute_machine_operand(value, s);
            // Preserve the program argument's unsigned spelling on a changed
            // word. A same-width rereading keeps the signed literal node.
            if next.ty() == MachineIntegerType::UInt32
                && next.producer() != value.producer()
                && let Some((MachineIntegerType::Int32, bits)) =
                    MachineOperandView::Shared(next.producer()).written_literal_bits()
            {
                let root = KernelTerm::written_machine_literal(
                    next.ty(),
                    u128::from(crate::kernel::constant_u32(bits)),
                );
                return PureFunctionArgument::from(
                    SharedMachineIntegerTerm::from_shared(next.ty(), root)
                        .expect("unsigned argument literal"),
                );
            }
            PureFunctionArgument::from(next)
        }
        crate::kernel::program_argument!(value) => {
            // The boxed integer walk already substitutes the stored root. It
            // also checks carrier admission and substitutes only the address
            // of a registered word32 read, never its name.
            PureFunctionArgument::from(s.program_value(value))
        }
        PureFunctionArgument::Algebraic(value) => match value.root() {
            Some(root) => PureFunctionArgument::Algebraic(
                crate::kernel::AlgebraicArgument::from_root(s.stored_algebraic_root(root)),
            ),
            None => PureFunctionArgument::algebraic(s.algebraic_term(value.old_form())),
        },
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
        ResourceFact::Own(resource, quantity) => ResourceFact::own_quantity(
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
    substituted.intact_transfer = resource.intact_transfer;
    substituted.view_source = resource.view_source;
    substituted.view_iteration = resource.view_iteration.as_deref().map(|(index, lo, hi)| {
        Box::new((
            index.clone(),
            s.program_expression(lo),
            s.program_expression(hi),
        ))
    });
    substituted.cell_layout = resource.cell_layout.clone();
    match resource.authority_binding() {
        Some((identity, binder)) => substituted
            .with_authority_binding(identity, binder.to_string())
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
    sequence.map_values(
        |value| s.program_value(value),
        |value| s.stored_program_value(value),
    )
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
                    crate::kernel::test_terms::scaled_int32_root(
                        crate::kernel::test_terms::int32_literal(0),
                        4,
                    ),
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
                        ProgramType::Int32.ptr(),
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
                    Sort::for_pointer(ProgramType::Int32.ptr(), None).unwrap(),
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
                crate::kernel::test_terms::scaled_int32_root(
                    crate::kernel::test_terms::int32_fold_node(
                        crate::kernel::test_terms::int32_var(start),
                        end,
                        crate::kernel::test_terms::int32_literal(0),
                        Variable(991105),
                        item,
                        crate::kernel::test_terms::int32_var(item),
                    ),
                    4,
                ),
            )
        };
        for order in [declarations, [declarations[1], declarations[0]]] {
            for cached in [false, true] {
                let _session = crate::kernel::VerificationSession::enter();
                let offset = scaled(index, crate::kernel::test_terms::int32_var(end));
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
                    Pointer::new(address, ProgramType::Int32.ptr())
                        .with_provenance(Address::symbolic(provenance))
                        .with_bounds(Some(SubobjectBounds::new(
                            Address::symbolic(provenance),
                            &crate::kernel::test_terms::int32_var(end),
                        )))
                        .with_element_count(crate::kernel::test_terms::uint64_var(count))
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
                    Sort::INT32,
                    &body,
                )
                .unwrap();
                let Proposition::ForAll { var, body, .. } = &quantified else {
                    panic!("expected binder")
                };
                let Proposition::And(p, o) = body.as_ref() else {
                    panic!("expected both predicates")
                };
                let check_pointers =
                    |proposition: &Proposition,
                     expected: &AddressOffset,
                     count: &crate::kernel::KernelTerm| {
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
                            let AddressBase::AutomaticLocal { binding, .. } =
                                &pointer.address().base
                            else {
                                panic!("expected local")
                            };
                            assert_eq!(
                                (binding.spelling(), binding.program_type()),
                                (Some(name), Some(ty))
                            );
                            assert_eq!(&pointer.address().offset, expected);
                            assert_eq!(pointer.element_count(), Some(count));
                            assert_eq!(pointer.provenance(), &Address::symbolic(provenance));
                            let bounds = pointer.array_object().bounds().unwrap();
                            assert_eq!(bounds.start(), &Address::symbolic(provenance));
                            assert_eq!(
                                bounds.width(),
                                &crate::kernel::test_terms::machine_variable(
                                    crate::kernel::MachineIntegerType::Int32,
                                    end,
                                )
                            );
                        }
                    };
                let expected = scaled(**var, crate::kernel::test_terms::int32_var(end));
                check_pointers(p, &expected, &crate::kernel::test_terms::uint64_var(count));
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
                        &crate::kernel::test_terms::int32_literal(5)
                    ),
                    quantified
                );

                let replacement = crate::kernel::test_terms::int32_literal(7);
                let instance =
                    substitute_bitvector_variable_in_proposition(&quantified, end, &replacement);
                let length = crate::kernel::test_terms::uint64_literal(11);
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
                crate::kernel::test_terms::int32_var_offset(a, 4),
                crate::kernel::test_terms::int32_var_offset(b, 8),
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
                Sort::INT32,
                &body,
            )
            .unwrap();
            let mapped = crate::kernel::quantifiers::rename_quantified_variable(
                &quantified,
                free,
                renamed,
                &Sort::INT32,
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
                &crate::kernel::test_terms::int32_literal(3),
            );
            assert_eq!(shadowed, mapped);

            let instance = substitute_bitvector_variable_in_proposition(
                &mapped,
                renamed,
                &crate::kernel::test_terms::int32_var(free),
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
        let replacement = word(to);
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
            crate::kernel::test_terms::int32_var_offset(variable, 1),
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
                &crate::kernel::test_terms::int32_literal(4)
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
                    crate::kernel::test_terms::int32_var_offset(Variable(100_000), 4),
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
            &crate::kernel::test_terms::int32_var(Variable(3_200_000)),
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
            &crate::kernel::test_terms::int32_literal(4),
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
        use crate::kernel::test_terms as t;
        let start = t::int32_var(from);
        let end = t::int32_add(start.clone(), t::int32_literal(1));
        let range = MemoryRange::from_bound_operands(
            Address::new(
                AddressBase::Concrete("substitution:range".into()),
                crate::kernel::test_terms::int32_var_offset(from, 4),
            ),
            t::stored(start),
            t::stored(end),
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
            &crate::kernel::test_terms::int32_literal(4),
        );
        let ProgramStatement::Loop { effect_checks, .. } = substituted else {
            panic!("substitution changed the statement shape");
        };
        let actual = effect_checks[0]
            .validated_ranges()
            .expect("validated carrier must be retained");
        assert_eq!(
            actual[0].start_operand().written_literal_bits(),
            Some((crate::kernel::MachineIntegerType::Int32, 4))
        );
        assert_eq!(
            actual[0].end_operand().written_literal_bits(),
            Some((crate::kernel::MachineIntegerType::Int32, 5))
        );
        assert_eq!(actual[0].base.offset, AddressOffset::constant(16));
    }

    #[test]
    fn pointer_substitution_rewrites_validated_ranges_and_derived_interface() {
        let from = Variable(71_002);
        let replacement = Address::new(
            AddressBase::Concrete("substitution:replacement".into()),
            AddressOffset::constant(2),
        );
        let range = crate::kernel::test_terms::int32_literal_range(
            Address::new(AddressBase::Symbolic(from), AddressOffset::constant(0)),
            0,
            1,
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
        // A bitvector load variable names an integer read, whose root is its
        // selected read at the kind's own format.
        let root = load
            .integer_operand()
            .expect("a bitvector load variable names an integer read");
        resolved = substitute_bitvector_variable_in_proposition(&resolved, variable, &root);
    }
    resolved
}

/// The body of an algebraic quantifier with its variable `from` replaced by
/// `to`. A value the walk cannot enter refuses the opening: leaving the bound
/// variable there would let it match one left by another quantifier.
pub fn open_algebraic_variable_in_proposition(
    body: &Proposition,
    from: Variable,
    to: &AlgebraicTerm,
) -> Result<Proposition, String> {
    let (program, integer) = Default::default();
    let algebraic = BTreeMap::from([(from, to.clone())]);
    let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_typed_variables(
        &program, &integer, &algebraic,
    );
    let opened = rewrite.substitute_proposition(body);
    match rewrite.refusal() {
        Some(reason) => Err(format!("datatype substitution refused: {reason:?}")),
        None if rewrite.replaced_anything() => Ok(opened),
        None => Ok(body.clone()),
    }
}

/// Capture-avoiding substitution for an algebraic quantifier variable.
///
/// Algebraic values can contain C and Integer fields, but only algebraic
/// binders shadow this substitution.  `TermRewrite` owns the corresponding
/// capture avoidance for constructor-match binders; this traversal adds the
/// proposition-quantifier layer that its leaf-only proposition API
/// deliberately does not cross.
pub fn substitute_algebraic_variable_in_proposition(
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
        // An index such as `p[length(xs)]` puts the variable inside a memory
        // or resource leaf, so these are rewritten like every other leaf: a
        // leaf kept as written would keep the opened quantifier's binder.
        Proposition::VolatileAccess(_)
        | Proposition::SequenceMembership { .. }
        | Proposition::MemoryLoadable { .. }
        | Proposition::MemoryCanStore { .. }
        | Proposition::MemoryReadDefined { .. }
        | Proposition::ResourceSeparate { .. }
        | Proposition::ResourceViewable { .. }
        | Proposition::ResourceContains { .. } => {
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
    substitutions: &BTreeMap<Variable, KernelTerm>,
) -> Proposition {
    if substitutions.is_empty() {
        return proposition.clone();
    }

    let mut reserved = BTreeSet::new();
    collect_proposition_bitvector_variables(proposition, &mut reserved);
    collect_proposition_bound_variables(proposition, &mut reserved);
    for (source, replacement) in substitutions {
        reserved.insert(*source);
        collect_bitvector_variables(MachineOperandView::Shared(replacement), &mut reserved);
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
            &crate::kernel::test_terms::int32_var(*temporary),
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
    super::variable_collection::collect_across_implications(
        proposition,
        variables,
        collect_proposition_bound_variables_one,
        |var, variables| {
            variables.insert(var);
        },
    );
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
        Term::Bitvector32(bits) => collect_machine_bound_variables(bits.operand_root(), variables),
        Term::Integer(integer) => match integer.root() {
            Some(root) => collect_integer_root_bound_variables(root, variables),
            None => collect_integer_bound_variables(integer.old_form(), variables),
        },
        Term::PointerOffset(offset) => {
            let root = offset.root();
            root.visit_root_in_order(false, |node| {
                if let Some(index) = node.index() {
                    collect_machine_bound_variables(index, variables);
                }
            });
        }
        Term::ProgramValue(value) => {
            collect_expression_value_bound_variables(value.value(), variables)
        }
        Term::Sequence(sequence) => collect_sequence_bound_variables(sequence, variables),
        Term::Algebraic(term) => match term.root() {
            Some(root) => collect_shared_bound_variables(root, variables),
            None => collect_algebraic_bound_variables(term.old_form(), variables),
        },
        Term::ExecutionState(state) => collect_execution_state_bound_variables(state, variables),
        // A point binds nothing: it names a place.
        Term::ArrayReadPoint(_) => {}
    }
}

fn collect_sequence_bound_variables(sequence: &SequenceTerm, variables: &mut BTreeSet<Variable>) {
    match sequence.node().as_ref() {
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

fn collect_resource_field_bound_variables(
    fields: &crate::kernel::ResourceFieldValues,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some(moment) = fields.moment() {
        collect_memory_bound_variables(moment.memory(), variables);
    }
    for field in fields.roots() {
        collect_field_bound_variables(field, variables);
    }
}

fn collect_field_bound_variables(
    field: crate::kernel::ResourceFieldRoot<'_>,
    variables: &mut BTreeSet<Variable>,
) {
    use crate::kernel::ResourceFieldRoot as Field;
    match field {
        Field::Input(value) => collect_algebraic_value_bound_variables(value, variables),
        Field::Program(value) => collect_expression_value_bound_variables(value.value(), variables),
        Field::Integer(root) | Field::Algebraic(root) => {
            collect_shared_bound_variables(root, variables)
        }
    }
}

pub(super) fn collect_expression_value_bound_variables(
    value: &ExecutionValue,
    variables: &mut BTreeSet<Variable>,
) {
    // Plain machine values cannot introduce binders. Avoid allocating a
    // collector and a worklist for each unchanged local and stored word.
    if let ExecutionValue::Shared(root) = value
        && machine_word_has_no_binders(root)
    {
        return;
    }
    match value {
        ExecutionValue::Native(value) => collect_program_value_bound_variables(value, variables),
        ExecutionValue::Shared(root) if matches!(root.ty(), KernelType::Program(ty) if ty.is_pointer()) =>
        {
            // An address variable is reserved together with its pointer's
            // provenance, offsets and metadata. A word variable is free.
            collect_written_pointer_bound_variables(
                value.pointer().expect("pointer value"),
                variables,
            );
        }
        ExecutionValue::Shared(root) => collect_shared_bound_variables(root, variables),
    }
}

/// The addresses and wide-pointer metadata a pointer mentions.
fn collect_written_pointer_bound_variables(pointer: &Pointer, variables: &mut BTreeSet<Variable>) {
    for address in pointer.pointers() {
        collect_pointer_bound_variables(address, variables);
    }
    if let Some(count) = pointer.shared().element_count_root() {
        collect_machine_bound_variables(count, variables);
    }
}

fn collect_program_value_bound_variables(value: &ProgramValue, variables: &mut BTreeSet<Variable>) {
    match value {
        ProgramValue::PointerInteger(record) => {
            collect_program_value_bound_variables(&record.numeric, variables);
            collect_written_pointer_bound_variables(&record.pointer, variables);
        }
        ProgramValue::Bool(value) => {
            collect_machine_bound_variables(value.operand_root(), variables)
        }
        ProgramValue::Float32(value) => collect_shared_bound_variables(value.root(), variables),
        ProgramValue::Float64(value) => collect_shared_bound_variables(value.root(), variables),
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
            let (_, operand) = value.written_integer_root().expect("wide integer operand");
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
            collect_expression_value_bound_variables(value.value(), variables)
        }
        _ => crate::kernel::program_expression::for_each_child(expression, |child| {
            collect_program_expression_bound_variables(child, variables)
        }),
    }
}

pub(in crate::kernel) fn collect_execution_statement_bound_variables(
    statement: &ProgramStatement,
    variables: &mut BTreeSet<Variable>,
) {
    use super::variable_collection::{StatementInput::*, visit_statement_inputs};
    visit_statement_inputs(statement, &mut |input| match input {
        Expression(expression) => collect_program_expression_bound_variables(expression, variables),
        Invariant(proposition) => collect_proposition_bound_variables(proposition, variables),
        Check(proposition) => collect_spec_proposition_bound_variables(proposition, variables),
        Effect(effect) => collect_loop_effect_bound_variables(effect, variables),
        Measure(_) => {}
    });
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
    super::variable_collection::collect_local_binders(state, variables);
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
    collect_resource_term_bound_variables(resource.term(), variables);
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
    for resource in interface.contract_resource_specs() {
        collect_resource_spec_bound_variables(resource, variables);
    }
    for proposition in interface.contract_propositions() {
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

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static MEMORY_BOUND_CELL_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A debug cross-check's own whole collection is not counted.
#[cfg(any(test, feature = "test-support"))]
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
    for start in crate::kernel::primitives::padded_starts(&memory.heap.padded_objects) {
        collect_pointer_bound_variables(start, variables);
    }
    let dropped = memory.heap.dropped_objects.values();
    for range in dropped.filter_map(|dropped| dropped.range.as_ref()) {
        collect_memory_range_bound_variables(range, variables);
    }
    for (pointer, byte) in memory.heap.initialized.partial_map().iter() {
        collect_pointer_bound_variables(pointer, variables);
        if let Some(value) = &byte.value {
            collect_program_value_bound_variables(value, variables);
        }
    }
    for contents in memory.blocks.values() {
        collect_machine_bound_variables(contents.allocation_size().byte_root(), variables);
    }
    for (pointer, value) in memory.cells.concrete().iter() {
        #[cfg(any(test, feature = "test-support"))]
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
    for start in memory.padded_starts_entering(base) {
        collect_pointer_bound_variables(start, variables);
    }
    let (before, after) = (&base.heap.dropped_objects, &memory.heap.dropped_objects);
    for range in crate::kernel::primitives::dropped_ranges_entering(before, after) {
        collect_memory_range_bound_variables(range, variables);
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
            collect_machine_bound_variables(contents.allocation_size().byte_root(), variables);
        }
    }
    for change in base.cells.concrete().diff(memory.cells.concrete()) {
        let pointer = change.key();
        if let Some(value) = memory.cells.concrete().get(pointer) {
            #[cfg(any(test, feature = "test-support"))]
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

pub(super) fn collect_resource_bound_variables(
    resource: &Resource,
    variables: &mut BTreeSet<Variable>,
) {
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
            for operand in iterated.operand_roots() {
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
    collect_machine_bound_variables(start.operand_root(), variables);
    collect_machine_bound_variables(end.operand_root(), variables);
}

/// Collects identities introduced by `RangeFold` binders inside a term.
/// `collect_bitvector_variables` intentionally removes those identities from
/// its result because they are not free; freshness construction needs the
/// bound identities as well so a logical or fold binder cannot reuse one.
fn collect_machine_bound_variables(root: &KernelTerm, variables: &mut BTreeSet<Variable>) {
    if MachineOperandView::Shared(root).written_leaf().is_none() {
        collect_shared_bound_variables(root, variables);
    }
}

// An observation can own an unsized argument slot. Read that slot directly
// so reserving names never has to materialize its written call.
fn collect_observation_bound_variables(
    observation: &SharedMachineIntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    if let Some(slot) = observation.written_slot() {
        let mut roots = Vec::new();
        collect_word_slot_bound_variables(std::slice::from_ref(slot), &mut roots, variables);
        collect_root_bound_variables(roots, variables);
    } else {
        let root = observation.producer();
        collect_machine_bound_variables(root, variables);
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

fn collect_word_slot_bound_variables<'a>(
    slots: &'a [crate::kernel::WrittenWordSlot],
    roots: &mut Vec<&'a KernelTerm>,
    variables: &mut BTreeSet<Variable>,
) {
    use crate::kernel::{ApplicationSlot, WrittenWordSlot as Slot};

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
            Slot::Produced(producer) => roots.push(producer.operand_root()),
            Slot::Float(root) => roots.push(root),
            Slot::Leaf(..) => {}
            Slot::BoolCast(_, guard, _) => {
                let BooleanOperandView::Shared(root) = guard.operand_view();
                roots.push(root);
            }
            Slot::Read(read, _) => {
                let (point, address, _) = read.written_read_parts();
                collect_memory_bitvector_variables(point.seen_memory().memory(), variables);
                collect_pointer_offset_bound_variables(&address.offset, variables);
            }
            Slot::Address(address, ..) => {
                collect_pointer_offset_bound_variables(&address.offset, variables);
            }
            Slot::IntegerConversion(integer, ..) => {
                collect_shared_integer_bound_variables(integer, variables);
            }
            Slot::MixedCall(call) => {
                for slot in call.parts().1 {
                    match slot {
                        ApplicationSlot::Scalar { producer, .. } => {
                            if let Some(root) = slot.retained_compound_machine_argument() {
                                roots.push(root);
                            } else {
                                collect_expression_value_bound_variables(
                                    producer.value(),
                                    variables,
                                );
                            }
                        }
                        ApplicationSlot::Input(argument) => {
                            collect_call_argument_bound_variables(argument, variables);
                        }
                    }
                }
            }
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
        PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(value)) => {
            collect_observation_bound_variables(value, variables);
        }
        crate::kernel::program_argument!(value) => {
            collect_program_value_bound_variables(value, variables)
        }
        // A root-formed argument is walked as its root, so its old form is
        // never exported.
        PureFunctionArgument::Algebraic(term) => match term.root() {
            Some(root) => collect_shared_bound_variables(root, variables),
            None => collect_algebraic_bound_variables(term.old_form(), variables),
        },
        PureFunctionArgument::Integer(_) => {}
        // The array's point binds nothing: it names a place.
        PureFunctionArgument::ArrayRef { pointer, .. } => {
            collect_program_value_bound_variables(pointer, variables);
        }
    }
}

/// A scalar call argument's bound variables, read from its retained value
/// without exporting a shared root to its native form.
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
            collect_machine_bound_variables(argument, variables);
        }
        _ => pending.push(argument),
    }
}

fn collect_shared_bound_variables(root: &KernelTerm, variables: &mut BTreeSet<Variable>) {
    collect_root_bound_variables(vec![root], variables);
}

fn machine_word_has_no_binders(root: &KernelTerm) -> bool {
    root.is_shared_machine_operand()
        && !root.has_machine_reads()
        && !root.has_machine_conversions()
        && !root.has_machine_folds()
        && !root.has_machine_matches()
}

fn collect_root_bound_variables(mut pending: Vec<&KernelTerm>, variables: &mut BTreeSet<Variable>) {
    let mut seen = std::collections::HashSet::new();
    while let Some(root) = pending.pop() {
        if super::variable_collection::checked_collection_checkpoint() {
            return;
        }
        if machine_word_has_no_binders(root) {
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
                let integer =
                    crate::kernel::machine_integer::comparison::written_integer_operand_root(root);
                collect_shared_integer_bound_variables(
                    &SharedIntegerTerm::from_root(integer.clone()),
                    variables,
                );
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
            KernelTermNode::If { arguments } => pending.extend(arguments),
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
            KernelTermNode::MachineObservationInput { observation, .. } => {
                if let Some(application) = observation.captured_machine_application() {
                    collect_application_bound_variables(application, variables);
                } else if let Some(slot) = observation.written_slot() {
                    collect_word_slot_bound_variables(
                        std::slice::from_ref(slot),
                        &mut pending,
                        variables,
                    );
                } else {
                    pending.push(observation.producer());
                }
            }
            node @ (KernelTermNode::WrittenMachine(_) | KernelTermNode::ImportedScalar(_)) => {
                let slots = match node.written_word_slots() {
                    Some((_, arguments)) => arguments,
                    None => {
                        std::slice::from_ref(node.written_word_slot().expect("selected word input"))
                    }
                };
                collect_word_slot_bound_variables(slots, &mut pending, variables);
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
                        Some(value) => collect_observation_bound_variables(value, variables),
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
                    if ty.is_pointer()
            ) =>
            {
                // Only bound names in the address components and stored
                // metadata matter. The point of an array binds no names.
                if let KernelTermNode::ArrayReference { pointer, .. } = root.node() {
                    pending.push(pointer);
                } else if let Some(pointer) = root.pointer_payload() {
                    if let Some(written) = pointer.written_view() {
                        collect_written_pointer_bound_variables(written, variables);
                    } else {
                        for address in pointer.addresses() {
                            push_offset_indices(address.offset(), &mut pending);
                        }
                        pending.extend(pointer.element_count_root());
                    }
                } else if let Some(field) = root.written_argument() {
                    collect_call_argument_bound_variables(field, variables);
                } else {
                    pending.extend(root.children());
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
            | KernelTermNode::FloatConvert { operand, .. }
            | KernelTermNode::FloatNegate { operand } => pending.push(operand),
            KernelTermNode::FloatBinary { arguments, .. } => pending.extend(arguments),
            KernelTermNode::Call { arguments, .. } => pending.extend(arguments),
            KernelTermNode::ThreadHandle(_)
            | KernelTermNode::MachineLiteral(_)
            | KernelTermNode::FloatLiteral { .. } => {}
            KernelTermNode::NativeDescriptor(_)
            | KernelTermNode::ObservedArgument(_)
            | KernelTermNode::CallArgument(_) => {
                if let Some(producer) = root
                    .written_machine_slot()
                    .and_then(|value| value.written_operand_root())
                {
                    pending.push(producer);
                } else if let Some(argument) = root.written_argument() {
                    collect_call_argument_bound_variables(argument, variables);
                }
            }
            _ => unreachable!("unexpected bound-variable input {:?}", root.ty()),
        }
    }
}

// Follow only the still-owned parts of a written operand. All selected
// children enter the same typed walk so a shared subtree is visited once.
fn collect_algebraic_bound_variables(term: &AlgebraicTerm, variables: &mut BTreeSet<Variable>) {
    match &term.node {
        AlgebraicTermNode::TypeValue(_) => {}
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
        node @ (AlgebraicTermNode::Package { .. } | AlgebraicTermNode::Constructor { .. }) => {
            for field in node.data_fields() {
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
                collect_call_argument_bound_variables(argument, variables);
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
        ConditionInput::FloatOperand(root) => collect_shared_bound_variables(root, variables),
        ConditionInput::Typed(value) => {
            let mut roots = Vec::new();
            push_call_argument_root(value, &mut roots, variables);
            collect_root_bound_variables(roots, variables);
        }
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
        collect_observation_bound_variables(value, variables);
    });
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_word(
    word: &StoredMachineTerm,
    from: Variable,
    to: &KernelTerm,
) -> StoredMachineTerm {
    BitvectorSubstitution::from_operand(from, to).stored_word(word)
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_term(
    term: &Term,
    from: Variable,
    to: &KernelTerm,
) -> Term {
    BitvectorSubstitution::from_operand(from, to).term(term)
}

/// Only the selected cell participates in execution substitution. The
/// owner of the substitution supplies the rules for its program point,
/// and the owner of a match handles the entire scope in one operation.
fn walk_algebraic_root<S: VariableSubstitution + ?Sized>(
    root: &KernelTerm,
    s: &S,
    mut operand: impl FnMut(&KernelTerm) -> Option<KernelTerm>,
) -> crate::kernel::primitives::structure::WalkResult<KernelTerm> {
    use crate::kernel::primitives::structure::{Head, Payload, Read, WalkError};
    root.transform(|term, _| {
        Ok(Some(match (term.ty(), term.node().layer().head) {
            (KernelType::Algebraic(ty), Head::Input(Payload::Read(Read::Algebraic(read)))) => {
                let (point, cell) = read.parts();
                let address = cell.written().map_err(|_| WalkError::Opaque)?;
                let (point, pointer) = s.algebraic_read(point, address, ty);
                KernelTerm::algebraic_read(ty.clone(), point, pointer.shared().clone())
            }
            (KernelType::Algebraic(_), Head::Variable(_) | Head::Atom) => term.clone(),
            (
                KernelType::Algebraic(_),
                Head::If | Head::Constructor(_) | Head::Package(_) | Head::AlgebraicCall(_),
            )
            | (_, Head::Parameter | Head::Array(_)) => return Ok(None),
            (KernelType::Bool, _) => {
                let condition =
                    StoredConditionTerm::from_root(term.clone()).ok_or(WalkError::Invalid)?;
                s.stored_condition(&condition).kernel_operand()
            }
            _ => operand(term).ok_or(WalkError::Opaque)?,
        }))
    })
}

/// Typed constructors which arrived as a native input still contain
/// native fields. Retain that representation for the output. Both
/// substitutions use the same rules for its ordered fields.
fn walk_native_algebraic_term<S: VariableSubstitution + ?Sized>(
    input: &AlgebraicTerm,
    s: &S,
) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: input.algebraic_type.clone(),
        node: match &input.node {
            AlgebraicTermNode::Package { operation, operand } => AlgebraicTermNode::Package {
                operation: operation.clone(),
                operand: Box::new(walk_algebraic_value(operand.as_ref(), s)),
            },
            AlgebraicTermNode::TypeValue(key) => AlgebraicTermNode::TypeValue(key.clone()),
            AlgebraicTermNode::Variable(variable) => AlgebraicTermNode::Variable(*variable),
            AlgebraicTermNode::MemoryLoad { point, pointer } => {
                let (point, pointer) = s.algebraic_read(point, pointer, &input.algebraic_type);
                AlgebraicTermNode::MemoryLoad {
                    point,
                    pointer: Box::new(pointer),
                }
            }
            AlgebraicTermNode::Constructor { variant, fields } => AlgebraicTermNode::Constructor {
                variant: variant.clone(),
                fields: fields
                    .iter()
                    .map(|field| walk_algebraic_value(field, s))
                    .collect(),
            },
            AlgebraicTermNode::Match { scrutinee, arms } => AlgebraicTermNode::Match {
                scrutinee: Box::new(s.algebraic_term(scrutinee)),
                arms: arms
                    .iter()
                    .map(|arm| AlgebraicResultMatchArm {
                        binding_names: arm.binding_names.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm
                            .bindings
                            .iter()
                            .map(|binding| walk_algebraic_value(binding, s))
                            .collect(),
                        body: s.algebraic_term(&arm.body),
                    })
                    .collect(),
            },
            AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
                AlgebraicTermNode::PureFunctionApplication {
                    name: name.clone(),
                    arguments: arguments
                        .iter()
                        .map(|argument| walk_pure_function_argument(argument, s))
                        .collect(),
                }
            }
            AlgebraicTermNode::If {
                condition,
                then_term,
                else_term,
            } => AlgebraicTermNode::If {
                condition: s.stored_condition(condition),
                then_term: Box::new(s.algebraic_term(then_term)),
                else_term: Box::new(s.algebraic_term(else_term)),
            },
        },
    }
}

fn substitute_bitvector_variable_in_integer(
    term: &IntegerTerm,
    from: Variable,
    to: &KernelTerm,
) -> IntegerTerm {
    if BUDGETED_WALK.with(|walk| walk.get() == Some(true)) {
        return term.clone();
    }
    match substitute_bitvector_variable_in_integer_checked(term, from, to) {
        Ok(result) => result,
        Err(error) => refused_substitution(error, term.clone()),
    }
}

fn substitute_bitvector_variable_in_integer_checked(
    term: &IntegerTerm,
    from: Variable,
    to: &KernelTerm,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    substitute_bitvector_variable_in_integer_checked_with_mode(term, from, to, false)
}

fn substitute_bitvector_variable_in_integer_checked_with_registered_loads(
    term: &IntegerTerm,
    from: Variable,
    to: &KernelTerm,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    substitute_bitvector_variable_in_integer_checked_with_mode(term, from, to, true)
}

fn substitute_bitvector_variable_in_integer_checked_with_mode(
    term: &IntegerTerm,
    from: Variable,
    to: &KernelTerm,
    resolve_registered_loads: bool,
) -> Result<IntegerTerm, IntegerPureSubstitutionError> {
    let source = rewrite_source(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to);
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
    let root = crate::kernel::KernelTermImport::default().integer_input(term);
    collect_integer_root_bound_variables(&root, variables);
}

fn collect_shared_integer_bound_variables(
    term: &SharedIntegerTerm,
    variables: &mut BTreeSet<Variable>,
) {
    collect_integer_root_bound_variables(term.root(), variables);
}

/// Integer occurrences reserved by proposition substitution. Calls contribute
/// only their Integer arguments. Conditions and matches use their existing
/// carrier-specific readers. A fold filters its body after all children have
/// been read, so a shared child outside the binder retains its free names.
fn collect_integer_root_bound_variables(root: &KernelTerm, variables: &mut BTreeSet<Variable>) {
    use super::variable_collection::{
        checked_collection_checkpoint, collect_operand_bitvector_variables,
        collect_shared_integer_term_variables, union_variables,
    };
    use crate::kernel::primitives::structure::{
        BindingStack, Bindings, Head, Operation, Slot, Step, Visits, WalkError, WalkResult,
    };
    type Names = crate::persistent::PersistentSet<Variable>;
    fn names(values: BTreeSet<Variable>) -> Names {
        values
            .into_iter()
            .fold(Names::default(), |result, name| result.with_value(name))
    }

    struct IntegerNames;
    impl Operation for IntegerNames {
        type Value = Names;
        fn visits(&self) -> Visits {
            Visits::Intrinsic
        }
        fn checkpoint(&mut self, _: usize) -> WalkResult<()> {
            if checked_collection_checkpoint() {
                Err(WalkError::Work)
            } else {
                Ok(())
            }
        }
        fn input(&mut self, parent: &KernelTerm, slot: Slot<'_>) -> WalkResult<Option<Names>> {
            if slot.value.ty() == &crate::kernel::KernelType::Integer {
                return Ok(None);
            }
            let mut values = BTreeSet::new();
            match parent.node().layer().head {
                Head::Call(_) => {}
                Head::If => collect_condition_view_bound_variables(
                    BooleanOperandView::Shared(slot.value),
                    &mut values,
                ),
                Head::Fold(_) => collect_operand_bitvector_variables(
                    MachineOperandView::Shared(slot.value),
                    &mut values,
                ),
                _ => return Err(WalkError::Invalid),
            }
            Ok(Some(names(values)))
        }
        fn enter(&mut self, term: &KernelTerm, _: &BindingStack) -> WalkResult<Step<Names>> {
            let layer = term.node().layer();
            let result = match layer.head {
                Head::Variable(name) => Names::default().with_value(name),
                Head::Atom | Head::Observe(_) => Names::default(),
                Head::If | Head::Fold(_) | Head::Call(_) | Head::Integer(_) => {
                    return Ok(Step::Descend);
                }
                Head::Match(_) => {
                    let mut values = BTreeSet::new();
                    collect_shared_integer_term_variables(
                        &SharedIntegerTerm::from_root(term.clone()),
                        &mut values,
                    );
                    names(values)
                }
                Head::Input(_)
                    if let Some(PureFunctionArgument::Integer(value)) = term.written_argument() =>
                {
                    value.root().fold_scoped(self)?
                }
                _ => return Err(WalkError::Invalid),
            };
            Ok(Step::Done(result))
        }
        fn finish(
            &mut self,
            term: &KernelTerm,
            _: &BindingStack,
            children: Vec<Names>,
        ) -> WalkResult<Names> {
            let mut result = Names::default();
            for (slot, mut input) in term.node().layer().slots().zip(children) {
                if let Some(Bindings::Fold(fold)) = slot.bindings {
                    input = input.without_value(&fold.accumulator);
                    if fold.index.ty() == crate::kernel::KernelType::Integer {
                        input = input.without_value(&fold.item);
                    }
                }
                result = union_variables(&result, &input);
            }
            Ok(result)
        }
    }

    match root.fold_scoped(&mut IntegerNames) {
        Ok(names) => {
            if !crate::instrumentation::checked_collection_exhausted() {
                variables.extend(names.iter().copied());
            }
        }
        Err(WalkError::Work) if crate::instrumentation::checked_collection_exhausted() => {}
        Err(error) => unreachable!("unsupported Integer substitution input: {error:?}"),
    }
}

/// The proposition fragment accepted by checked mathematical-integer
/// instantiation.  Integer binders are deliberately kept separate from the
/// machine and resource proposition carriers: cloning an unsupported carrier
/// here would make a proof object appear instantiated while leaving an
/// occurrence of the old variable behind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IntegerPureSubstitutionError {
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
        // The singleton constant is an `int32` word, retained as its typed
        // literal root.
        TypedProgramValueReplacement::Machine(
            StoredMachineTerm::from_root(KernelTerm::int32_literal(value as i32 as u32))
                .expect("int32 literal"),
        ),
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
/// [`substitute_integer_variable_in_pure_proposition`] with a shared
/// replacement.
// TODO((B) SharedIntegerTerm Deref removal): the walker reads the
// replacement's native form until `TermRewrite::for_integer_variables`
// takes a shared one.
pub fn substitute_shared_integer_variable_in_pure_proposition(
    proposition: &Proposition,
    from: Variable,
    to: &SharedIntegerTerm,
) -> Result<Proposition, IntegerPureSubstitutionError> {
    substitute_integer_variable_in_pure_proposition(proposition, from, to.as_ref())
}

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

/// Why a walk that reports only failure stopped: the enclosing budget ran
/// out, or it met a value it cannot carry.
fn unfinished_walk() -> IntegerPureSubstitutionError {
    if crate::instrumentation::deadline_exceeded_with_work(0) {
        IntegerPureSubstitutionError::WorkLimitExceeded
    } else {
        IntegerPureSubstitutionError::UnsupportedCarrier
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
                Sort::Integer | Sort::Algebraic(_) | Sort::ProgramInteger(_) | Sort::Pointer(_)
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
                Sort::Integer | Sort::Algebraic(_) | Sort::ProgramInteger(_) | Sort::Pointer(_)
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
    let is_c = matches!(sort, Sort::ProgramInteger(_) | Sort::Pointer(_));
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
            ProgramValue::Pointer(Pointer::new(pointer.clone(), ProgramType::Void.ptr())).into(),
        )) else {
            unreachable!("pointer rewrite changed its carrier")
        };
        let Some(pointer) = term_source_0.pointer_value() else {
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
    let pointer = ProgramValue::Pointer(Pointer::new(base.clone(), ProgramType::Void.ptr()));
    let term_source_0 @ Term::ProgramValue(_) = walker.term(&Term::ProgramValue(pointer.into()))
    else {
        unreachable!("pointer rewrite changed its carrier")
    };
    let Some(pointer) = term_source_0.pointer_value() else {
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
    matches!(term, Term::Sequence(sequence) if sequence.element_type().is_none_or(crate::kernel::spec::retained_sequence_element_type))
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
    let with_item = if let Some(item_type) = machine_item {
        let temporary_word = KernelTerm::variable(
            KernelType::Program(item_type.program_type()),
            temporary_item,
        );
        substitute_bitvector_variable_in_integer_checked_with_registered_loads(
            &with_temporary,
            item,
            &temporary_word,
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
        let source = rewrite_source(temporary_item);
        let operand = operand.producer();
        let mut rewrite =
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, operand);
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
                SharedMachineIntegerTerm::literal(item_type, u128::from(value as i32 as u32))
            }),
        (IntegerTerm::Constant(value), MachineIntegerType::UInt64) => value
            .to_u64()
            .map(|value| SharedMachineIntegerTerm::literal(item_type, u128::from(value))),
        _ => None,
    }
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_algebraic_term(
    term: &AlgebraicTerm,
    from: Variable,
    to: &KernelTerm,
) -> AlgebraicTerm {
    BitvectorSubstitution::from_operand(from, to).algebraic_term(term)
}

#[cfg(test)]
pub(in crate::kernel) fn substitute_bitvector_variable_in_program_expression(
    expression: &ProgramExpression,
    from: Variable,
    to: &KernelTerm,
) -> ProgramExpression {
    BitvectorSubstitution::from_operand(from, to).program_expression(expression)
}

fn walk_program_expression<S: VariableSubstitution + ?Sized>(
    substitution: &S,
    expression: &ProgramExpression,
) -> ProgramExpression {
    let boxed = |child| Box::new(substitution.program_expression(child));
    match expression {
        ProgramExpression::StringLiteral(_) => expression.clone(),
        ProgramExpression::Value(value) => {
            ProgramExpression::value(substitution.stored_program_value(value.value()))
        }
        ProgramExpression::Variable(name) => ProgramExpression::Variable(name.clone()),
        ProgramExpression::FunctionAddress(name) => {
            ProgramExpression::FunctionAddress(name.clone())
        }
        ProgramExpression::StepResult { .. } => expression.clone(),
        ProgramExpression::Cast {
            expression,
            target_type,
            integer_mode,
            pointee_struct_size,
            pointee_volatile,
            pointee_constant,
            explicit_qualification,
        } => ProgramExpression::Cast {
            expression: boxed(expression),
            target_type: *target_type,
            integer_mode: *integer_mode,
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
            condition: boxed(condition),
            then_branch: boxed(then_branch),
            else_branch: boxed(else_branch),
        },
        ProgramExpression::FloatClassification {
            expression,
            classification,
        } => ProgramExpression::FloatClassification {
            expression: boxed(expression),
            classification: *classification,
        },
        ProgramExpression::Negate(expression) => ProgramExpression::Negate(boxed(expression)),
        ProgramExpression::FloatNegate(expression) => {
            ProgramExpression::FloatNegate(boxed(expression))
        }
        ProgramExpression::Pack { observation, value } => ProgramExpression::Pack {
            observation: observation.clone(),
            value: boxed(value),
        },
        ProgramExpression::EnumConstruct {
            enum_type,
            variant,
            fields,
        } => ProgramExpression::EnumConstruct {
            enum_type: *enum_type,
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|field| substitution.program_expression(field))
                .collect(),
        },
        ProgramExpression::EnumField {
            value,
            variant,
            index,
        } => ProgramExpression::EnumField {
            value: boxed(value),
            variant: variant.clone(),
            index: *index,
        },
        ProgramExpression::EnumIs { value, variant } => ProgramExpression::EnumIs {
            value: boxed(value),
            variant: variant.clone(),
        },
        ProgramExpression::SliceLength(slice) => ProgramExpression::SliceLength(boxed(slice)),
        ProgramExpression::SliceData(slice) => ProgramExpression::SliceData(boxed(slice)),
        ProgramExpression::SliceFromRawParts { data, count } => {
            ProgramExpression::SliceFromRawParts {
                data: boxed(data),
                count: boxed(count),
            }
        }
        ProgramExpression::AddressOf(body) => ProgramExpression::AddressOf(boxed(body)),
        ProgramExpression::CheckedObjectAddress(extent, body) => {
            ProgramExpression::CheckedObjectAddress(*extent, boxed(body))
        }
        ProgramExpression::PointerOffsetBytes { pointer, bytes } => {
            ProgramExpression::PointerOffsetBytes {
                pointer: boxed(pointer),
                bytes: *bytes,
            }
        }
        ProgramExpression::Subobject { pointer, width } => ProgramExpression::Subobject {
            pointer: boxed(pointer),
            width: *width,
        },
        ProgramExpression::Not(body) => ProgramExpression::Not(boxed(body)),
        ProgramExpression::Load(body) => ProgramExpression::Load(boxed(body)),
        ProgramExpression::TypedLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
            access_class,
            source,
        } => ProgramExpression::TypedLoad {
            pointer: boxed(pointer),
            value_type: *value_type,
            volatile: *volatile,
            pointee_constant: *pointee_constant,
            access_class: access_class.clone(),
            source: source.clone(),
        },
        ProgramExpression::LessThan(left, right) => {
            ProgramExpression::LessThan(boxed(left), boxed(right))
        }
        ProgramExpression::LessEqual(left, right) => {
            ProgramExpression::LessEqual(boxed(left), boxed(right))
        }
        ProgramExpression::GreaterThan(left, right) => {
            ProgramExpression::GreaterThan(boxed(left), boxed(right))
        }
        ProgramExpression::GreaterEqual(left, right) => {
            ProgramExpression::GreaterEqual(boxed(left), boxed(right))
        }
        ProgramExpression::Equal(left, right) => {
            ProgramExpression::Equal(boxed(left), boxed(right))
        }
        ProgramExpression::NotEqual(left, right) => {
            ProgramExpression::NotEqual(boxed(left), boxed(right))
        }
        ProgramExpression::And(left, right) => ProgramExpression::And(boxed(left), boxed(right)),
        ProgramExpression::Or(left, right) => ProgramExpression::Or(boxed(left), boxed(right)),
        ProgramExpression::Add(left, right) => ProgramExpression::Add(boxed(left), boxed(right)),
        ProgramExpression::Subtract(left, right) => {
            ProgramExpression::Subtract(boxed(left), boxed(right))
        }
        ProgramExpression::Multiply(left, right) => {
            ProgramExpression::Multiply(boxed(left), boxed(right))
        }
        ProgramExpression::Divide(left, right) => {
            ProgramExpression::Divide(boxed(left), boxed(right))
        }
        ProgramExpression::Remainder(left, right) => {
            ProgramExpression::Remainder(boxed(left), boxed(right))
        }
        ProgramExpression::ShiftLeft(left, right) => {
            ProgramExpression::ShiftLeft(boxed(left), boxed(right))
        }
        ProgramExpression::RustShiftLeft(left, right) => {
            ProgramExpression::RustShiftLeft(boxed(left), boxed(right))
        }
        ProgramExpression::ShiftRight(left, right) => {
            ProgramExpression::ShiftRight(boxed(left), boxed(right))
        }
        ProgramExpression::RustShiftRight(left, right) => {
            ProgramExpression::RustShiftRight(boxed(left), boxed(right))
        }
        ProgramExpression::BitwiseAnd(left, right) => {
            ProgramExpression::BitwiseAnd(boxed(left), boxed(right))
        }
        ProgramExpression::BitwiseOr(left, right) => {
            ProgramExpression::BitwiseOr(boxed(left), boxed(right))
        }
        ProgramExpression::BitwiseXor(left, right) => {
            ProgramExpression::BitwiseXor(boxed(left), boxed(right))
        }
        ProgramExpression::BitwiseNot(expression) => {
            ProgramExpression::BitwiseNot(boxed(expression))
        }
        ProgramExpression::Index(left, right) => {
            ProgramExpression::Index(boxed(left), boxed(right))
        }
    }
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_spec_expression(
    expression: &SpecExpression,
    from: Variable,
    to: &KernelTerm,
) -> SpecExpression {
    let source = rewrite_source(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to);
    rewrite
        .spec_expression(expression)
        .unwrap_or_else(|error| panic!("spec expression substitution refused: {error}"))
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_spec_proposition(
    proposition: &SpecProposition,
    from: Variable,
    to: &KernelTerm,
) -> SpecProposition {
    let source = rewrite_source(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to);
    rewrite
        .spec_proposition(proposition)
        .unwrap_or_else(|error| panic!("spec proposition substitution refused: {error}"))
}

fn substitute_bitvector_variable_in_spec_integer(
    expression: &SpecIntegerExpression,
    from: Variable,
    to: &KernelTerm,
) -> SpecIntegerExpression {
    let source = rewrite_source(from);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, to);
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
                IntegerTerm::Machine(crate::kernel::test_terms::int32_index(
                    crate::kernel::test_terms::int32_var(source),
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
            &crate::kernel::test_terms::int32_var(item),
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
        assert_eq!(substituted_source.operand_view().variable(), Some(&item));
    }

    #[test]
    fn spec_integer_fold_does_not_substitute_through_its_own_item_binder() {
        let source = Variable(320);
        let rewritten = substitute_bitvector_variable_in_spec_expression(
            &int32_fold(source, source),
            source,
            &crate::kernel::test_terms::int32_literal(5),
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
                IntegerTerm::Machine(crate::kernel::test_terms::int32_index(
                    crate::kernel::test_terms::int32_var(source)
                ))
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
            written_range: false,
            body: Box::new(SpecProposition::Comparison {
                left: int32_value(source),
                operator: ComparisonOperator::Equal,
                right: int32_value(binder),
            }),
        };
        let rewritten = substitute_bitvector_variable_in_spec_proposition(
            &proposition,
            source,
            &crate::kernel::test_terms::int32_var(binder),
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
            written_range: false,
            body: Box::new(SpecProposition::Comparison {
                left: int32_value(source),
                operator: ComparisonOperator::Equal,
                right: SpecExpression::value(crate::kernel::test_terms::int32_literal_value(8)),
            }),
        };
        let rewritten = substitute_bitvector_variable_in_spec_proposition(
            &proposition,
            source,
            &crate::kernel::test_terms::int32_literal(5),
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
                        &crate::kernel::test_terms::int32_literal(1),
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
        use crate::kernel::test_terms::{
            conditions, int32_read, int32_var, int32_variable, scale_int32,
        };
        let equation = |pointer| {
            Proposition::condition_is(
                conditions::int32_equal(int32_read(point.clone(), pointer), int32_variable(38_553)),
                true,
            )
        };
        let before = base.with_offset(scale_int32(int32_var(index), 4));
        let after = base.offset_by_bytes(28);

        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let read_root = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            &before,
            LoadKind::Int32,
        )
        .unwrap();
        // The symbolic block can lend its address. A range bound on a
        // non-inline block instead needs a cached address after selection.
        let bound = Address::range_bound(
            &crate::kernel::AddressBase::Concrete("indexed-range".into()),
            before.offset.clone(),
        );
        let addresses = [&before, &bound].map(|pointer| {
            KernelTerm::numeric_address_term(
                MachineIntegerType::UInt64,
                pointer,
                AddressObjectClass::new(Some(class.clone())),
            )
        });
        let replacement_root = crate::kernel::test_terms::int32_literal(7);
        for warm in [false, true] {
            if warm {
                read_root.cache_descriptor_read();
                for (root, pointer) in addresses.iter().zip([&before, &bound]) {
                    assert_eq!(root.written_integer_address(), Some(pointer));
                }
            }
            let rewrite = |root: &KernelTerm| {
                let word =
                    StoredMachineTerm::from_value(ExecutionValue::Shared(root.clone())).unwrap();
                substitute_bitvector_variable_in_word(&word, index, &replacement_root)
            };
            let next_read = rewrite(&read_root);
            let (site, pointer, kind) = next_read.operand_view().written_read_parts().unwrap();
            assert_eq!(site.read_version_id(), point.read_version_id());
            assert_eq!(site.seen_memory(), point.seen_memory());
            assert_eq!((pointer, kind), (&after, LoadKind::Int32));
            let range_after = bound.with_offset(after.offset.clone());
            for (root, expected) in addresses.iter().zip([&after, &range_after]) {
                let next_address = rewrite(root);
                let (pointer, object_class) =
                    next_address.operand_view().integer_address_parts().unwrap();
                assert_eq!(pointer.written().unwrap(), expected);
                assert_eq!(object_class, Some(&class));
                assert!(!root.has_exported_machine_leaf());
            }
            assert_eq!(read_root.has_cached_machine_leaf(), warm);
            assert!(!addresses[0].has_cached_machine_leaf());
            assert_eq!(addresses[1].has_cached_machine_leaf(), warm);
        }
        assert_eq!(
            substitute_bitvector_variable_in_proposition(
                &equation(before),
                index,
                &replacement_root
            ),
            equation(after)
        );
    }

    #[test]
    fn read_and_address_binders_are_collected_without_exporting_their_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let [accumulator, item] = [38_561, 38_562].map(Variable);
        use crate::kernel::test_terms as t;
        let index = t::int32_fold_node(
            t::int32_literal(0),
            t::int32_literal(3),
            t::int32_literal(0),
            accumulator,
            item,
            t::int32_add(t::int32_var(accumulator), t::int32_var(item)),
        );
        let pointer =
            Address::symbolic(Variable(38_563)).with_offset(t::scale_int32_root(index, 4));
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
        let expected = BTreeSet::from([accumulator, item]);
        for root in [&read_root, &address_root] {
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
        use crate::kernel::test_terms::{int32_variable, machine_literal};
        for (format, carrier, nan_bits, negative_zero_bits) in [
            (
                KernelFloatType::Float32,
                MachineIntegerType::UInt32,
                0xffc01234,
                0x80000000,
            ),
            (
                KernelFloatType::Float64,
                MachineIntegerType::UInt64,
                0xfff8000000001234,
                0x8000000000000000,
            ),
        ] {
            let x = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
            let nan_root = machine_literal(carrier, nan_bits);
            let negative_zero = machine_literal(carrier, negative_zero_bits);
            let nan = KernelTerm::opaque_float_replacement(format, &nan_root).unwrap();
            let compare = StoredConditionTerm::from_root(
                KernelTerm::float_compare(
                    format,
                    ComparisonOperator::LessThan,
                    [nan.clone(), x.clone()],
                )
                .unwrap(),
            )
            .unwrap();
            let classify = StoredConditionTerm::from_root(
                KernelTerm::float_classify(format, FloatClassification::Nan, x).unwrap(),
            )
            .unwrap();
            let other = int32_variable(999707);
            let replace = |condition: &StoredConditionTerm, replacement: &KernelTerm| {
                BitvectorSubstitution::from_operand(variable, replacement)
                    .stored_condition(condition)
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
                let exports = KernelTermExport::machine_export_count();
                let symbolic = replace(&compare, &other);
                let (actual_format, op, [left, right]) =
                    symbolic.operand_view().float_comparison().unwrap();
                assert_eq!((actual_format, op), (format, ComparisonOperator::LessThan));
                assert_eq!(left.retained_operand(), nan);
                assert_eq!(left.literal_bits(), Some(nan_bits as u64));
                assert_eq!(right.variable(), Some(Variable(999707)));
                assert_eq!(
                    replace(&compare, &negative_zero).operand_view().constant(),
                    Some(false)
                );
                assert_eq!(
                    replace(&classify, &nan_root).operand_view().constant(),
                    Some(true)
                );
                assert_eq!(
                    replace(&classify, &negative_zero).operand_view().constant(),
                    Some(false)
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn narrow_order_substitution_retains_literal_comparisons_in_both_carriers() {
        use crate::kernel::{CompareRelation as R, MachineIntegerType as T};
        for format in [T::Int8, T::UInt8, T::Int16, T::UInt16] {
            let _session = crate::kernel::VerificationSession::enter();
            let variable = Variable(999705);
            let replacement = crate::kernel::test_terms::machine_literal(format, 9);
            let left = crate::kernel::test_terms::machine_variable(format, variable);
            let right = crate::kernel::test_terms::machine_literal(format, 5);
            for relation in [R::LessThan, R::LessEqual, R::GreaterThan, R::GreaterEqual] {
                let root = KernelTerm::boolean_comparison_raw(
                    format,
                    relation,
                    [left.clone(), right.clone()],
                );
                let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
                let substituted = BitvectorSubstitution::from_operand(variable, &replacement)
                    .stored_condition(&condition);
                let mapped = substitute_bitvector_variable_in_common_condition(
                    &root,
                    variable,
                    &replacement,
                )
                .unwrap();
                for output in [substituted, StoredConditionTerm::from_root(mapped).unwrap()] {
                    let (width, op, sides) = output
                        .producer_view()
                        .comparison()
                        .expect("written narrow comparison");
                    assert_eq!((width, op), (format, relation));
                    assert_eq!(
                        sides.map(MachineOperandView::written_literal_bits),
                        [Some((format, 9)), Some((format, 5))]
                    );
                }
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
    if matches!(
        address.atom(),
        AddressBase::Load(_) | AddressBase::SliceData(_)
    ) {
        let written = address.written().map_err(|_| ())?;
        return Ok(substitution.pointer(written).into_shared());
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
pub(in crate::kernel) fn substitute_bitvector_variable_in_common_condition(
    condition: &KernelTerm,
    from: Variable,
    to: &KernelTerm,
) -> Option<KernelTerm> {
    let replacement = to;
    let substitution = BitvectorSubstitution::from_operand(from, replacement);
    let source = rewrite_source(from);
    let mut retained_rewrite = None;
    let mut machine_results = std::collections::HashMap::new();
    let mut map_machine = |argument: &KernelTerm, format: MachineIntegerType| {
        // The selected-root traversal handles written leaves and keeps each
        // read at its original program point when rewriting the address.
        if MachineOperandView::Shared(replacement)
            .written_leaf()
            .is_none()
        {
            let rewrite = retained_rewrite.get_or_insert_with(|| {
                let mut rewrite =
                    crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, replacement);
                rewrite.enable_registered_load_resolution();
                rewrite
            });
            let mapped = rewrite.shared_machine_operand(argument)?;
            return rewrite
                .refusal()
                .is_none()
                .then(|| MachineOperandView::Shared(&mapped).retain(format));
        }
        let mapped = substitute_machine_root(argument, &substitution, &mut machine_results)?;
        Some(MachineOperandView::Shared(&mapped).retain(format))
    };
    condition
        .map_boolean_and_call_arguments::<()>(|leaf| {
            if matches!(leaf.node(), KernelTermNode::BoolLiteral(_)) {
                return Ok(leaf.clone());
            }
            if leaf.ty() != &KernelType::Bool {
                let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
                    &source,
                    replacement,
                );
                rewrite.enable_registered_load_resolution();
                let result = rewrite.rewrite_operand(leaf);
                if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
                    return refused_substitution(error, Err(()));
                }
                return result.ok_or(());
            }
            if let Some(variable) = crate::kernel::BooleanOperandView::Shared(leaf).variable() {
                return Ok(if *variable != from {
                    leaf.clone()
                } else if crate::kernel::proof::term_rewrite::renaming()
                    && let KernelTermNode::Variable(v) = replacement.node()
                {
                    KernelTerm::variable(KernelType::Bool, *v)
                } else {
                    replacement.bool_word_truth()
                });
            }
            if let crate::kernel::KernelTermNode::BoolCompare {
                format,
                relation,
                arguments,
            } = leaf.node()
            {
                let arguments = arguments.each_ref().map(|argument| {
                    map_machine(argument, *format).map(|value| {
                        KernelTerm::retained_machine_operand(*format, value.operand_view())
                    })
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
                            .direct_literal()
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
            if matches!(leaf.node(), KernelTermNode::PointerTermEqual { .. }) {
                let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
                    &source,
                    replacement,
                );
                rewrite.enable_registered_load_resolution();
                let result = rewrite.rewrite_conditional_pointer_equality(&view.stored_field());
                if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
                    return refused_substitution(error, Err(()));
                }
                return result.map(|field| field.kernel_operand()).ok_or(());
            }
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
                return crate::kernel::proof::term_rewrite::TermRewrite::substitute_float_condition(
                    &source, replacement, predicate,
                ).map(|field| field.kernel_operand()).ok_or(());
            }
            if let Some(sides) = view.algebraic_equality_operands() {
                return Ok(KernelTerm::algebraic_equal_raw(
                    sides.map(|root| substitution.stored_algebraic_root(root)),
                ));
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
    if let Some(sides) = view.algebraic_equality_operands() {
        let substitution = PointerSubstitution { from, to };
        return Some(KernelTerm::algebraic_equal_raw(
            sides.map(|root| substitution.stored_algebraic_root(root)),
        ));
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
    if matches!(condition.node(), KernelTermNode::PointerTermEqual { .. }) {
        let mut rewrite =
            crate::kernel::proof::term_rewrite::TermRewrite::for_pointer_variable(from, to);
        rewrite.enable_registered_load_resolution();
        return rewrite
            .rewrite_conditional_pointer_equality(&view.stored_field())
            .map(|field| field.kernel_operand());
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
                AddressBase::Load(_) | AddressBase::SliceData(_) => {
                    let written = address.written().ok()?;
                    return Some(
                        substitute_pointer_variable_in_pointer(written, from, to).into_shared(),
                    );
                }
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
    if operands.iter().any(|operand| {
        matches!(operand.root().node(), KernelTermNode::Call { .. })
            && operand.root().captured_machine_application().is_none()
    }) {
        let source = rewrite_source(substitution.from);
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
            &source,
            substitution.operand(),
        );
        rewrite.enable_registered_load_resolution();
        let result = rewrite.rewrite_stored_integer_comparison(&condition.stored_field());
        if let Err(error) = integer_substitution_refusal(rewrite.refusal()) {
            return refused_substitution(error, Some(condition.stored_field()));
        }
        return result;
    }
    let [left, right] = operands.map(|term| {
        SharedIntegerTerm::from_root(substitution.stored_integer_root(term.into_root()))
    });
    Some(operator.shared_condition(left, right))
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_condition(
    condition: &StoredConditionTerm,
    from: Variable,
    to: &KernelTerm,
) -> StoredConditionTerm {
    let substitution = BitvectorSubstitution::from_operand(from, to);
    substitution
        .condition_root(&condition.kernel_operand())
        .and_then(StoredConditionTerm::from_root)
        .unwrap_or_else(|| {
            // The walk could not rebuild this condition. It may stay as
            // written only when it does not mention the variable.
            let written = Proposition::condition_is(condition.clone(), true);
            if crate::kernel::proposition_variables(&written).contains(&from) {
                refused_substitution(unfinished_walk(), condition.clone())
            } else {
                condition.clone()
            }
        })
}

fn substitute_through_load_variable(
    variable: Variable,
    from: Variable,
    to: &KernelTerm,
) -> Option<KernelTerm> {
    if !crate::kernel::is_load_variable(&variable) {
        return None;
    }
    let (registered, pointer) = crate::kernel::eval::registered_load_point_for_variable(&variable)?;
    let kind = crate::kernel::eval::registered_load_kind_for_variable(&variable)?;
    let format = kind.written_integer_format()?;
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
    let point = registered.reread_at_site(
        &substituted_pointer,
        Some(kind.access_extent(bytes.unwrap_or_else(|| kind.byte_width()))),
    );
    // Instantiation preserves the original read's byte dependency: the read
    // at the rewritten address accesses what the registered read did.
    if let Some(bytes) = bytes {
        crate::kernel::eval::record_read_access_width(&point, &substituted_pointer, kind, bytes);
    }
    Some(crate::kernel::eval::canonical_root(
        &crate::kernel::KernelMemoryRead::at(point, &substituted_pointer)
            .scalar_operand(format, kind),
    ))
}

fn substitute_read(
    operand: MachineOperandView<'_>,
    from: Variable,
    to: &KernelTerm,
) -> Option<RewrittenScalarRead> {
    let parts @ (_, _, kind) = operand.written_read_parts()?;
    substitute_structural_read(parts, from, to, || {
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
    to: &KernelTerm,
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
                memory.unchanged_since_extent(&rewritten_pointer, kind.access_extent(bytes))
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
    let point = memory.reread_at_site(&rewritten_pointer, Some(kind.access_extent(bytes)));
    Some(exact(&point, &rewritten_pointer, kind, bytes))
}

#[cfg(test)]
mod read_substitution_scaling_tests {
    include!("../../scaling_tests/kernel/reasoning/substitution/read_substitution.rs");
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_pointer_offset(
    offset: &AddressOffset,
    from: Variable,
    to: &KernelTerm,
) -> AddressOffset {
    substitute_bitvector_variable_in_pointer_offset_cow(offset, from, to).into_owned()
}

/// Keep an unchanged pointer spelling intact. Rebuilding every `Add` through
/// the normalizing constructor changes an otherwise untouched memory cell's
/// key, which in turn mints a different state for a binder rename that did
/// not occur anywhere in that cell.
fn substitute_bitvector_variable_in_pointer_offset_cow<'a>(
    offset: &'a AddressOffset,
    from: Variable,
    to: &KernelTerm,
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

fn substitute_in_scaled_pointer_index(
    value: &SharedMachineIntegerTerm,
    byte_width: i64,
    unsigned: Option<bool>,
    from: Variable,
    to: &KernelTerm,
) -> Option<AddressOffset> {
    let substitution = BitvectorSubstitution::from_operand(from, to);
    let rewritten = substitute_machine_operand(value, &substitution);
    (!crate::kernel::memory_history::pointer_index_syntax_equal(value, &rewritten)).then(|| {
        crate::kernel::memory_history::rebuild_scaled_pointer_index(rewritten, byte_width, unsigned)
    })
}

fn substitute_bitvector_variable_in_stored_offset(
    offset: &crate::kernel::StoredPointerOffset,
    from: Variable,
    to: &KernelTerm,
) -> crate::kernel::StoredPointerOffset {
    use crate::kernel::{KernelAddressOffset, SharedAddressOffset, StoredPointerOffset};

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

pub(in crate::kernel) fn substitute_bitvector_variable_in_pointer(
    pointer: &Address,
    from: Variable,
    to: &KernelTerm,
) -> Address {
    let offset = substitute_bitvector_variable_in_pointer_offset_cow(&pointer.offset, from, to);
    if matches!(
        pointer.base,
        AddressBase::Load(_) | AddressBase::SliceData(_) | AddressBase::PureFunctionApplication(_)
    ) {
        // Rewrite the defining load or call independently of the displacement.
        // Substituting a literal index must fold its scale just as it does
        // for a pointer whose base is a variable.
        let source = rewrite_source(from);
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
pub(in crate::kernel) fn substitute_bitvector_variable_in_memory(
    memory: &SymbolicMemory,
    from: Variable,
    to: &KernelTerm,
) -> SymbolicMemory {
    // A state carried by value (a loadability or effect proposition) is
    // interned only to consult and fill the absent-variable memo; interning
    // an already-registered state is a shallow lookup.
    let shared = crate::kernel::intern_memory(memory.clone());
    let identity = shared.arena_id();
    if memory_lacks_variable(identity, from) {
        return memory.clone();
    }
    let substituted = rewrite_memory_state(memory, from, to);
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
    to: &KernelTerm,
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
    use crate::kernel::test_terms::{int32_add, int32_var as var};
    let replacement = int32_add(var(accumulator), var(item));
    let body = int32_add(var(source), replacement.clone());
    let fold = KernelFold::new(
        crate::kernel::KernelFoldIndex::Int32,
        accumulator,
        item,
        [var(source), var(end), var(accumulator), body],
    )
    .unwrap();
    let word = StoredMachineTerm::from_value(ExecutionValue::Shared(fold.into_term())).unwrap();
    let exports = KernelTermExport::machine_export_count();
    let rewritten = BitvectorSubstitution::from_operand(source, &replacement).stored_word(&word);
    let Some(KernelTermNode::Fold(fold)) = rewritten.root().map(KernelTerm::node) else {
        panic!("stored machine fold");
    };
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_ne!(fold.accumulator, accumulator);
    assert_ne!(fold.item, item);
    assert_ne!(fold.accumulator, fold.item);
    let [start, stop, seed, body] = &fold.arguments;
    assert_eq!(
        [start, stop, seed],
        [&replacement, &var(end), &var(accumulator)]
    );
    let mut free = BTreeSet::new();
    collect_bitvector_variables(MachineOperandView::Shared(body), &mut free);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(
        free,
        BTreeSet::from([accumulator, item, fold.accumulator, fold.item])
    );
}

#[cfg(test)]
#[test]
fn count_argument_bound_variables_keep_both_nested_fold_binders() {
    let _session = crate::kernel::VerificationSession::enter();
    use crate::kernel::test_terms as t;
    let fold = |accumulator, item| {
        t::int32_range_fold(
            accumulator,
            item,
            [
                t::int32_literal(1),
                t::int32_literal(4),
                t::int32_literal(0),
                t::int32_var(accumulator),
            ],
        )
    };
    let variables = [
        Variable(84008),
        Variable(84009),
        Variable(84010),
        Variable(84011),
    ];
    let first = fold(variables[0], variables[1]);
    let second = fold(variables[2], variables[3]);
    let call = SharedPureApplication::intern_fixture(
        "rows".into(),
        vec![
            PureFunctionArgument::from(t::int32_value(first)),
            PureFunctionArgument::from(t::int32_index(second)),
        ],
    );
    let typed = KernelTerm::application_count(&call);
    let before = KernelTermExport::machine_export_count();
    let mut reserved = BTreeSet::new();
    collect_machine_bound_variables(&typed, &mut reserved);
    assert_eq!(reserved, variables.into());
    assert!(!call.has_native_call_output());
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

#[cfg(test)]
#[test]
fn slice_count_substitution_preserves_the_unsigned_word() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Variable(84001);
    let slice =
        Pointer::new(Address::null(), ProgramType::Int32.ptr()).with_element_count_variable(from);
    let length = crate::kernel::test_terms::uint64_literal(1 << 40);
    let change = BitvectorSubstitution::from_operand(from, &length);
    let unchanged = BitvectorSubstitution::from_operand(Variable(84002), &length);
    assert_eq!(
        unchanged.pointer_value(&slice).element_count(),
        slice.element_count()
    );
    let replaced = change.pointer_value(&slice);
    assert_eq!(replaced.element_count(), Some(&length));
    assert_eq!(
        change.pointer_value(&replaced).element_count(),
        Some(&length)
    );
}

#[cfg(test)]
#[test]
fn allocation_size_substitution_keeps_the_typed_slice_application_count() {
    let _session = crate::kernel::VerificationSession::enter();
    let from = Variable(84003);
    let argument =
        |term: KernelTerm| PureFunctionArgument::from(crate::kernel::test_terms::int32_value(term));
    let call = SharedPureApplication::intern_fixture(
        "bytes_of".into(),
        vec![argument(crate::kernel::test_terms::int32_var(from))],
    );
    let size = AllocationSize::uint64(crate::kernel::test_terms::stored(
        KernelTerm::application_count(&call),
    ));
    let replacement = crate::kernel::test_terms::int32_literal(7);
    let before = KernelTermExport::machine_export_count();
    let untouched =
        BitvectorSubstitution::from_operand(Variable(84004), &replacement).allocation_size(&size);
    let MachineOperandView::Shared(root) = untouched.byte_operand();
    let KernelTermNode::ApplicationCount(count) = root.node() else {
        panic!("slice application count")
    };
    assert_eq!(count.application.payload_id(), call.payload_id());
    let rewritten = BitvectorSubstitution::from_operand(from, &replacement).allocation_size(&size);
    let MachineOperandView::Shared(root) = rewritten.byte_operand();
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
    read_only.size = AllocationSize::from_stored(crate::kernel::test_terms::stored(
        crate::kernel::test_terms::int32_var(from),
    ))
    .unwrap();
    std::sync::Arc::make_mut(&mut memory.blocks).insert("global:protected".into(), read_only);
    let pending = Address::symbolic(Variable(84002));
    let wide = crate::kernel::test_terms::uint64_literal(1 << 40);
    memory = memory.with_pending_heap_allocation(
        pending.clone(),
        AllocationSize::from_value(ExecutionValue::Shared(wide.clone())).unwrap(),
        false,
    );
    let rewritten = substitute_bitvector_variable_in_memory_contents(
        &memory,
        from,
        &crate::kernel::test_terms::int32_literal(16),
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

fn substitute_bitvector_variable_in_memory_contents(
    memory: &SymbolicMemory,
    from: Variable,
    to: &KernelTerm,
) -> SymbolicMemory {
    crate::instrumentation::record_deterministic_work(
        memory.cells.representation_len() + memory.union_cells.len() + memory.blocks.len(),
    );
    let substitution = BitvectorSubstitution::from_operand(from, to);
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
            dropped_objects: memory
                .heap
                .dropped_objects
                .iter()
                .map(|(base, dropped)| {
                    let mut dropped = dropped.clone();
                    dropped.range = dropped
                        .range
                        .map(|range| walk_memory_range(&range, &substitution));
                    (substitution.pointer(base), dropped)
                })
                .collect(),
            padded_objects: crate::kernel::primitives::map_padded_objects(
                &memory.heap.padded_objects,
                |start| substitution.pointer(start),
            ),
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
            reallocating_blocks: memory
                .heap
                .reallocating_blocks
                .iter()
                .map(|(old, result)| (substitution.pointer(old), substitution.pointer(result)))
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
            substitution.operand().clone().into(),
        ],
    );
    result
}

pub(in crate::kernel) fn substitute_bitvector_variable_in_program_value(
    value: &ProgramValue,
    from: Variable,
    to: &KernelTerm,
) -> ProgramValue {
    let substitution = BitvectorSubstitution::from_operand(from, to);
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
        ProgramValue::Bool(bits) => ProgramValue::Bool(substitution.boolean_word(bits)),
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
                .expect("wide integer operand");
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
        ProgramValue::Float32(_) | ProgramValue::Float64(_) => {
            crate::kernel::proof::term_rewrite::TermRewrite::substitute_float_bits(
                &rewrite_source(from),
                to,
                value,
            )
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
        Term::Algebraic(term) => {
            Term::Algebraic(PointerSubstitution { from, to }.algebraic_field(term))
        }
        // A point names a place, not a term: substitution keeps it.
        Term::ArrayReadPoint(point) => Term::ArrayReadPoint(point.clone()),
        Term::ExecutionState(state) => Term::ExecutionState(Box::new(
            substitute_pointer_variable_in_execution_state(state, from, to),
        )),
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
    if matches!(
        &pointer.base,
        AddressBase::PureFunctionApplication(_) | AddressBase::Load(_) | AddressBase::SliceData(_)
    ) {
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
            // Heap blocks only: no pointer variable names one.
            retired_heap_blocks: memory.forgotten.retired_heap_blocks.clone(),
            // Nor a static object.
            taken_static_blocks: memory.forgotten.taken_static_blocks.clone(),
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
            dropped_objects: memory
                .heap
                .dropped_objects
                .iter()
                .map(|(base, dropped)| {
                    let mut dropped = dropped.clone();
                    dropped.range = dropped
                        .range
                        .map(|range| walk_memory_range(&range, &substitution));
                    (
                        substitute_pointer_variable_in_pointer(base, from, to),
                        dropped,
                    )
                })
                .collect(),
            padded_objects: crate::kernel::primitives::map_padded_objects(
                &memory.heap.padded_objects,
                |start| substitute_pointer_variable_in_pointer(start, from, to),
            ),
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
            reallocating_blocks: memory
                .heap
                .reallocating_blocks
                .iter()
                .map(|(old, result)| {
                    (
                        substitute_pointer_variable_in_pointer(old, from, to),
                        substitute_pointer_variable_in_pointer(result, from, to),
                    )
                })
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
    let substitute_field = |field: &SpecAlgebraicValue| match field {
        SpecAlgebraicValue::Program(field) => SpecAlgebraicValue::Program(
            substitute_pointer_variable_in_spec_expression(field, from, to),
        ),
        SpecAlgebraicValue::Integer(field) => SpecAlgebraicValue::Integer(field.clone()),
        SpecAlgebraicValue::Algebraic(field) => SpecAlgebraicValue::Algebraic(
            substitute_pointer_variable_in_spec_algebraic_expression(field, from, to),
        ),
    };
    let node = match &expression.node {
        SpecAlgebraicExpressionNode::TypeValue(key) => {
            SpecAlgebraicExpressionNode::TypeValue(key.clone())
        }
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
        SpecAlgebraicExpressionNode::Package { operation, operand } => {
            SpecAlgebraicExpressionNode::Package {
                operation: operation.clone(),
                operand: Box::new(substitute_field(operand)),
            }
        }
        SpecAlgebraicExpressionNode::Constructor { variant, fields } => {
            SpecAlgebraicExpressionNode::Constructor {
                variant: variant.clone(),
                fields: fields.iter().map(substitute_field).collect(),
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
        SpecAlgebraicExpressionNode::PureFunctionApplication { call } => {
            SpecAlgebraicExpressionNode::PureFunctionApplication {
                call: call.map(|argument| {
                    substitute_pointer_variable_in_spec_function_argument(argument, from, to)
                }),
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
    let boxed_expression = |child: &SpecExpression| {
        Box::new(substitute_pointer_variable_in_spec_expression(
            child, from, to,
        ))
    };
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
            PointerSubstitution { from, to }.program_expression(expression),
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
            let left = boxed_expression(left);
            let right = boxed_expression(right);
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
        SpecExpression::Negate(expression) => SpecExpression::Negate(boxed_expression(expression)),
        SpecExpression::BitwiseNot(expression) => {
            SpecExpression::BitwiseNot(boxed_expression(expression))
        }
        SpecExpression::Cast(expression, target_type) => {
            SpecExpression::Cast(boxed_expression(expression), *target_type)
        }
        SpecExpression::NarrowArithmetic(expression, format) => {
            SpecExpression::NarrowArithmetic(boxed_expression(expression), *format)
        }
        SpecExpression::PointerCoercion(expression, target_type) => {
            SpecExpression::PointerCoercion(boxed_expression(expression), *target_type)
        }
        SpecExpression::SliceLength(slice) => SpecExpression::SliceLength(boxed_expression(slice)),
        SpecExpression::SliceData(slice) => SpecExpression::SliceData(boxed_expression(slice)),
        SpecExpression::SliceFromRawParts { data, count } => SpecExpression::SliceFromRawParts {
            data: boxed_expression(data),
            count: boxed_expression(count),
        },
        SpecExpression::PointerWithAddress { pointer, address } => {
            SpecExpression::PointerWithAddress {
                pointer: boxed_expression(pointer),
                address: boxed_expression(address),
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
            then_branch: boxed_expression(then_branch),
            else_branch: boxed_expression(else_branch),
        },
        SpecExpression::Requires { requirement, value } => SpecExpression::Requires {
            requirement: Box::new(substitute_pointer_variable_in_spec_proposition(
                requirement,
                from,
                to,
            )),
            value: boxed_expression(value),
        },
        SpecExpression::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => SpecExpression::RangeFold {
            start: boxed_expression(start),
            end: boxed_expression(end),
            initial: boxed_expression(initial),
            accumulator: accumulator.clone(),
            item: item.clone(),
            body: boxed_expression(body),
        },
        SpecExpression::Let { name, value, body } => SpecExpression::Let {
            name: name.clone(),
            value: boxed_expression(value),
            body: boxed_expression(body),
        },
        SpecExpression::PureFunctionApplication {
            call,
            pointer_result,
            result_object_class,
        } => SpecExpression::PureFunctionApplication {
            call: call.map(|argument| {
                substitute_pointer_variable_in_spec_function_argument(argument, from, to)
            }),
            pointer_result: pointer_result.clone(),
            result_object_class: result_object_class.clone(),
        },
        SpecExpression::LoopEntryState(expression) => {
            SpecExpression::LoopEntryState(boxed_expression(expression))
        }
        SpecExpression::Subobject { pointer, width } => SpecExpression::Subobject {
            pointer: boxed_expression(pointer),
            width: *width,
        },
        SpecExpression::PointerOffset {
            pointer,
            elements,
            byte_width,
        } => SpecExpression::PointerOffset {
            pointer: boxed_expression(pointer),
            elements: boxed_expression(elements),
            byte_width: *byte_width,
        },
        SpecExpression::AggregateFieldValue {
            parameter,
            pointer,
            value_type,
        } => SpecExpression::AggregateFieldValue {
            parameter: parameter.clone(),
            pointer: boxed_expression(pointer),
            value_type: *value_type,
        },
        SpecExpression::MemoryLoad {
            point: memory,
            pointer,
            value_type,
            exact,
        } => SpecExpression::MemoryLoad {
            point: substitute_pointer_variable_in_spec_point(memory, from, to),
            pointer: boxed_expression(pointer),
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
    let boxed_expression = |child: &SpecExpression| {
        Box::new(substitute_pointer_variable_in_spec_expression(
            child, from, to,
        ))
    };
    let boxed_integer = |child: &SpecIntegerExpression| {
        Box::new(substitute_pointer_variable_in_spec_integer(child, from, to))
    };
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
                        body: boxed_integer(&arm.body),
                    })
                    .collect(),
            }
        }
        SpecIntegerExpression::PureFunctionApplication { call } => {
            SpecIntegerExpression::PureFunctionApplication {
                call: call.map(|argument| {
                    substitute_pointer_variable_in_spec_function_argument(argument, from, to)
                }),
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
            then_branch: boxed_integer(then_branch),
            else_branch: boxed_integer(else_branch),
        },
        SpecIntegerExpression::FromMachine(value) => {
            SpecIntegerExpression::FromMachine(boxed_expression(value))
        }
        SpecIntegerExpression::Negate(value) => SpecIntegerExpression::Negate(boxed_integer(value)),
        SpecIntegerExpression::Add(left, right) => {
            SpecIntegerExpression::Add(boxed_integer(left), boxed_integer(right))
        }
        SpecIntegerExpression::Subtract(left, right) => {
            SpecIntegerExpression::Subtract(boxed_integer(left), boxed_integer(right))
        }
        SpecIntegerExpression::TruncatingQuotient(left, right) => {
            SpecIntegerExpression::TruncatingQuotient(boxed_integer(left), boxed_integer(right))
        }
        SpecIntegerExpression::TruncatingRemainder(left, right) => {
            SpecIntegerExpression::TruncatingRemainder(boxed_integer(left), boxed_integer(right))
        }
        SpecIntegerExpression::Multiply(left, right) => {
            SpecIntegerExpression::Multiply(boxed_integer(left), boxed_integer(right))
        }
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
                        start: boxed_expression(start),
                        end: boxed_expression(end),
                    }
                }
                SpecIntegerRangeFoldIndex::UInt64 { start, end } => {
                    SpecIntegerRangeFoldIndex::UInt64 {
                        start: boxed_expression(start),
                        end: boxed_expression(end),
                    }
                }
                SpecIntegerRangeFoldIndex::Integer { start, end } => {
                    SpecIntegerRangeFoldIndex::Integer {
                        start: boxed_integer(start),
                        end: boxed_integer(end),
                    }
                }
            };
            SpecIntegerExpression::RangeFold {
                index,
                initial: boxed_integer(initial),
                accumulator: *accumulator,
                item: *item,
                body: boxed_integer(body),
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
    let boxed_proposition = |child: &SpecProposition| {
        Box::new(substitute_pointer_variable_in_spec_proposition(
            child, from, to,
        ))
    };
    match proposition {
        SpecProposition::Truth(value) => SpecProposition::Truth(*value),
        SpecProposition::ForAllInteger {
            name,
            variable,
            body,
        } => SpecProposition::ForAllInteger {
            name: name.clone(),
            variable: *variable,
            body: boxed_proposition(body),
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
            body: boxed_proposition(body),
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
        SpecProposition::And(left, right) => {
            SpecProposition::And(boxed_proposition(left), boxed_proposition(right))
        }
        SpecProposition::Or(left, right) => {
            SpecProposition::Or(boxed_proposition(left), boxed_proposition(right))
        }
        SpecProposition::Not(body) => SpecProposition::Not(boxed_proposition(body)),
        SpecProposition::Implies(left, right) => {
            SpecProposition::Implies(boxed_proposition(left), boxed_proposition(right))
        }
        SpecProposition::ForAllMachineInteger {
            name,
            variable,
            integer_type,
            written_range,
            body,
        } => SpecProposition::ForAllMachineInteger {
            name: name.clone(),
            variable: *variable,
            integer_type: *integer_type,
            written_range: *written_range,
            body: boxed_proposition(body),
        },
        SpecProposition::ForAllInt32 {
            name,
            variable,
            written_range,
            body,
        } => SpecProposition::ForAllInt32 {
            name: name.clone(),
            variable: *variable,
            written_range: *written_range,
            body: boxed_proposition(body),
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
            body: boxed_proposition(body),
        },
        SpecProposition::ExistsInteger {
            name,
            variable,
            body,
        } => SpecProposition::ExistsInteger {
            name: name.clone(),
            variable: *variable,
            body: boxed_proposition(body),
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
            body: boxed_proposition(body),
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
            body: boxed_proposition(body),
        },
        SpecProposition::ExistsInt32 {
            name,
            variable,
            body,
        } => SpecProposition::ExistsInt32 {
            name: name.clone(),
            variable: *variable,
            body: boxed_proposition(body),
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
            body: boxed_proposition(body),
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
                        whole_state,
                    } => SpecPredicateArgument::ArrayRef {
                        whole_state: *whole_state,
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
    let boxed_expression = |child: &SpecExpression| {
        Box::new(substitute_pointer_variable_in_spec_expression(
            child, from, to,
        ))
    };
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
        SpecResource::Composite {
            name,
            arguments,
            moment,
        } => SpecResource::Composite {
            name: name.clone(),
            moment: moment.clone(),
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
            mutex: boxed_expression(mutex),
            at_entry: *at_entry,
        },
        SpecResource::MutexLive { mutex, at_entry } => SpecResource::MutexLive {
            mutex: boxed_expression(mutex),
            at_entry: *at_entry,
        },
        SpecResource::PopulationAuthority {
            family,
            anchor,
            schema,
            population_arity,
        } => SpecResource::PopulationAuthority {
            family: family.clone(),
            anchor: boxed_expression(anchor),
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
        let value =
            ProgramValue::typed_pointer(Address::symbolic(Variable(918)), ProgramType::Int32.ptr());
        assert_eq!(
            substitute_bitvector_variable_in_program_value(
                &value,
                Variable(919),
                &crate::kernel::test_terms::int32_literal(0)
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
            ProgramType::UInt8.ptr(),
            "text",
            Vec::new(),
            program_return(crate::kernel::program_expression::int32_literal(0)),
        )
        .with_return_pointee_constant(true);
        assert!(
            substitute_bitvector_variable_in_program_function(
                &function,
                Variable(914),
                &crate::kernel::test_terms::int32_literal(0),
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
        use crate::kernel::test_terms::{
            conditions, int32_literal, int32_variable, integer_to_machine, shared_machine, stored,
        };
        let _session = crate::kernel::VerificationSession::enter();
        let destination = MachineIntegerType::UInt8;
        let observation = MachineIntegerType::Int64;
        let observation_of = |id| {
            IntegerTerm::Machine(shared_machine(
                MachineIntegerType::Int32,
                int32_variable(id),
            ))
        };
        let conversions = |value: KernelTerm, integer: IntegerTerm| {
            let guard = conditions::int32_equal(value, int32_literal(7));
            [
                integer_to_machine(destination, integer),
                KernelTerm::boolean_cast(destination, guard.kernel_operand()),
            ]
            .map(|root| root.with_machine_observation_type(observation))
        };
        for (to, integer) in [
            (int32_variable(710), observation_of(710)),
            (int32_literal(7), IntegerTerm::constant_i64(7)),
        ] {
            for (root, expected) in conversions(int32_variable(709), observation_of(709))
                .into_iter()
                .zip(conversions(to.clone(), integer))
            {
                let term = Term::Bitvector32(stored(root.clone()));
                let exports = KernelTermExport::machine_export_count();
                let Term::Bitvector32(result) =
                    substitute_bitvector_variable_in_term(&term, Variable(709), &to)
                else {
                    unreachable!()
                };
                assert_eq!(result.operand_root().ty(), root.ty());
                assert_eq!(result.operand_root(), &expected);
                assert!(!root.has_cached_native_argument());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn integer_to_machine_substitution_descends_math_payload_and_keeps_destination() {
        use crate::kernel::test_terms::{
            int32_variable, integer_to_machine, shared_machine, substitute_word,
        };
        let word = |id| {
            integer_to_machine(
                MachineIntegerType::UInt32,
                IntegerTerm::Machine(shared_machine(
                    MachineIntegerType::Int32,
                    int32_variable(id),
                )),
            )
        };
        assert_eq!(
            substitute_word(&word(701), Variable(701), &int32_variable(702)),
            word(702)
        );
    }

    #[test]
    fn integer_to_machine_substitution_reuses_unchanged_shared_payload() {
        use crate::kernel::test_terms::{int32_literal, integer_to_machine, substitute_word};
        let payload = SharedIntegerTerm::from(IntegerTerm::Variable(Variable(703)));
        let term = integer_to_machine(MachineIntegerType::Int32, payload.clone());
        let replaced = substitute_word(&term, Variable(704), &int32_literal(0));
        let KernelTermNode::IntegerToMachine { operand, .. } = replaced.node() else {
            panic!("substitution changed the carrier shape")
        };
        assert_eq!(operand, payload.root());
        assert_eq!(replaced, term);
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
        let bits = crate::kernel::test_terms::integer_address(&source);
        let term = IntegerTerm::from_machine(
            MachineIntegerType::UInt64,
            MachineOperandView::Shared(&bits),
        )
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
        let (address, class) = observation.operand_view().integer_address_parts().unwrap();
        assert_eq!(address, expected.shared());
        assert_eq!(class, None);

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
    fn substituted_argument_keeps_the_written_carrier_and_the_unchanged_producer() {
        use crate::kernel::{KernelTermExport, test_terms as t};
        let _session = crate::kernel::VerificationSession::enter();
        let x = Variable(821);
        let replacement = t::int32_literal(u32::MAX);
        let substitution = BitvectorSubstitution::from_operand(x, &replacement);
        for (original, expected) in [
            (t::int32_var(x), t::int32_literal(u32::MAX)),
            (
                KernelTerm::variable(KernelType::Program(ProgramType::UInt32), x),
                KernelTerm::written_machine_literal(
                    MachineIntegerType::UInt32,
                    u128::from(u32::MAX),
                ),
            ),
        ] {
            let input =
                PureFunctionArgument::from(ProgramValue::from_word32_root(&original).unwrap());
            let expected_value =
                PureFunctionArgument::from(ProgramValue::from_word32_root(&expected).unwrap());
            let exports = KernelTermExport::machine_export_count();
            let result = walk_pure_function_argument(&input, &substitution);
            assert_eq!(result, expected_value);
            let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word)) =
                &result
            else {
                panic!("typed replacement")
            };
            assert_eq!(word.producer().id(), expected.id());
            assert_eq!(
                &KernelType::Program(word.ty().program_type()),
                original.ty()
            );
            let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(same)) =
                walk_pure_function_argument(&expected_value, &substitution)
            else {
                panic!("unchanged carrier")
            };
            assert_eq!(same.producer().id(), expected.id());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn substituted_wide_arguments_retain_address_classes_and_composed_offsets() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::{KernelTermExport, KernelTermImport, test_terms as roots};

        let _session = crate::kernel::VerificationSession::enter();
        let binder = Variable(822);
        let source = Address::new(AddressBase::Symbolic(binder), AddressOffset::constant(8));
        let replacement = Address::new(
            AddressBase::Symbolic(Variable(823)),
            AddressOffset::constant(4),
        );
        let expected = replacement.with_offset(AddressOffset::constant(12));
        let substitution = PointerSubstitution {
            from: binder,
            to: &replacement,
        };
        let exports = KernelTermExport::machine_export_count();
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            for class in [CScalarClass::Int, CScalarClass::Char] {
                let root = |pointer| {
                    KernelTerm::rewritten_integer_address(
                        format,
                        pointer,
                        Some(CAccessClass::Scalar(class)),
                    )
                };
                let original = root(&source);
                let input = roots::machine_value(format, original.clone());
                for argument in [
                    PureFunctionArgument::from(input.clone()),
                    PureFunctionArgument::from(input),
                ] {
                    let result = walk_pure_function_argument(&argument, &substitution);
                    let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(
                        word,
                    )) = &result
                    else {
                        panic!("typed wide address")
                    };
                    let actual = KernelTermImport::default().argument(&result);
                    assert_eq!(word.ty(), format);
                    assert_eq!(actual, root(&expected), "{format:?} {class:?} {argument:?}");
                    let KernelTermNode::IntegerAddress { object_class, .. } = actual.node() else {
                        panic!("address projection")
                    };
                    assert_eq!(object_class.as_ref(), Some(&CAccessClass::Scalar(class)));
                    assert!(!word.has_boxed_operand());
                }
                assert!(!original.has_cached_machine_leaf());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn substituted_wide_arguments_keep_the_rewritten_mixed_call_key() {
        use crate::kernel::execution_value::storage_keys::ArgumentKey;
        use crate::kernel::{KernelTermExport, KernelTermImport, test_terms as roots};

        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(824);
        let to = Variable(825);
        let replacement = roots::int32_var(to);
        let substitution = BitvectorSubstitution::from_operand(from, &replacement);
        let exports = KernelTermExport::machine_export_count();
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let call = |id| {
                ProgramValue::machine_call(
                    format,
                    "rewrite_wide_argument".into(),
                    vec![
                        PureFunctionArgument::from(roots::int32_value(roots::int32_var(id))),
                        PureFunctionArgument::Integer(IntegerTerm::constant_i64(11).into()),
                    ],
                )
                .unwrap()
            };
            let original = call(from);
            let rewritten = call(to);
            let expected = PureFunctionArgument::from(rewritten.clone());
            let expected_key = ArgumentKey::native(&expected);
            let application = crate::kernel::SharedPureApplication::intern_carried(
                "rewrite_wide_argument".into(),
                vec![
                    PureFunctionArgument::from(roots::int32_value(roots::int32_var(from))),
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(11).into()),
                ],
                crate::kernel::DeclaredResultType::declared(crate::kernel::KernelType::Program(
                    format.program_type(),
                )),
            );
            let captured = KernelTermImport::click_call_root(format, &application);
            assert!(captured.captured_machine_application().is_some());
            let shared =
                crate::kernel::SharedMachineIntegerTerm::from_shared(format, captured).unwrap();
            for input in [
                PureFunctionArgument::from(original.clone()),
                PureFunctionArgument::from(shared),
            ] {
                let result = walk_pure_function_argument(&input, &substitution);
                let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word)) =
                    &result
                else {
                    panic!("retained mixed call")
                };
                assert_eq!(word.ty(), format);
                assert_ne!(input, result);
                assert_eq!(result, expected);
                assert_eq!(ArgumentKey::native(&result), expected_key);
                let root = KernelTermImport::default().argument(&result);
                assert_eq!(
                    KernelTermExport::machine_program_value(format, &root).unwrap(),
                    rewritten
                );
                if let Some(call) = root.node().written_word_mixed_call() {
                    assert!(!call.has_native_output());
                } else {
                    // A shared substitution can rebuild the same key as a
                    // typed call. Check its ordered inputs and cold producer.
                    let KernelTermNode::Call { name, arguments } = root.node() else {
                        panic!("expected the rewritten mixed call at {format:?}: {root:?}");
                    };
                    assert_eq!(name, "rewrite_wide_argument");
                    assert_eq!(arguments.len(), 2);
                    assert_eq!(arguments[0].ty(), replacement.ty());
                    assert_eq!(arguments[1].ty(), &crate::kernel::KernelType::Integer);
                    if let Some(call) = root.captured_machine_application() {
                        assert!(!call.has_native_call_output());
                    } else {
                        assert!(!root.has_machine_leaf_output());
                    }
                    assert!(!root.has_exported_machine_leaf());
                }
                assert!(
                    !rewritten
                        .written_integer_root()
                        .unwrap()
                        .1
                        .node()
                        .written_word_mixed_call()
                        .unwrap()
                        .has_native_output()
                );
            }
            assert!(
                !original
                    .written_integer_root()
                    .unwrap()
                    .1
                    .node()
                    .written_word_mixed_call()
                    .unwrap()
                    .has_native_output()
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn integer_applications_rewrite_program_and_nested_integer_arguments() {
        let from = Variable(817);
        use crate::kernel::test_terms as t;
        let make = |variable| {
            let machine = t::int32_var(variable);
            IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
                "observed".into(),
                vec![
                    PureFunctionArgument::from(t::int32_value(&machine)),
                    PureFunctionArgument::Integer(
                        IntegerTerm::Machine(t::int32_index(machine)).into(),
                    ),
                ],
            ))
        };
        let original = make(from);
        let expected = make(Variable(818));
        assert_eq!(
            substitute_bitvector_variable_in_integer(
                &original,
                from,
                &crate::kernel::test_terms::int32_var(Variable(818))
            ),
            expected
        );
        assert_eq!(
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits(
                &rewrite_source(from),
                &rewrite_source(Variable(818))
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
                    PureFunctionArgument::from(crate::kernel::int32(
                        crate::kernel::StoredMachineTerm::variable(
                            crate::kernel::MachineIntegerType::Int32,
                            Variable(996_482),
                        ),
                    )),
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
        // A call argument formed from that root is walked as the root: the
        // same variables, no old form exported.
        let argument = crate::kernel::AlgebraicArgument::from_root(root);
        let before = crate::omt_census::conversion_count();
        let mut from_argument = BTreeSet::new();
        collect_call_argument_bound_variables(
            &PureFunctionArgument::Algebraic(argument.clone()),
            &mut from_argument,
        );
        assert_eq!(from_argument, expected);
        assert_eq!(crate::omt_census::conversion_count(), before);
        assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    }

    #[test]
    fn match_binder_lookup_borrows_the_scrutinee_fields_and_declarations() {
        use crate::kernel::test_terms as t;
        use crate::kernel::{AlgebraicValueType, KernelMatch, KernelTermExport, KernelType};

        let _session = crate::kernel::VerificationSession::enter();
        for carrier in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let mut inner = KernelMatch::test_scrutinee(vec![]);
            inner.node = AlgebraicTermNode::Variable(Variable(996_471));
            let nested = KernelMatch::test_arm(
                KernelTermImport::for_exact_field_inputs().algebraic(&inner),
                vec![],
                Default::default(),
                t::machine_variable(carrier, Variable(996_472)),
            )
            .into_term();
            let mut scrutinee = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(carrier.program_type()),
                AlgebraicValueType::Integer,
            ]);
            scrutinee.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![
                    AlgebraicValue::Program(
                        crate::kernel::wrap_machine_root(carrier, &nested).expect("wide match"),
                    ),
                    AlgebraicValue::Integer(IntegerTerm::Variable(Variable(996_473))),
                ],
            };
            let retained = KernelMatch::test_arm(
                KernelTermImport::for_exact_field_inputs().algebraic(&scrutinee),
                vec![
                    t::machine_variable(carrier, Variable(996_474)),
                    KernelTerm::variable(KernelType::Integer, Variable(996_475)),
                ],
                Default::default(),
                t::int32_literal(7),
            )
            .into_term();
            let expected =
                BTreeSet::from([Variable(996_471), Variable(996_473), Variable(996_475)]);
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
    fn a_machine_match_renames_only_the_capturing_binding_before_substitution() {
        use crate::kernel::test_terms::{machine_if, machine_variable, substitute_word};
        use crate::kernel::{AlgebraicValueType, KernelMatch};
        let _session = crate::kernel::VerificationSession::enter();
        let [signed, unsigned, free, guard] = [996_478, 996_479, 996_480, 996_481].map(Variable);
        let format = MachineIntegerType::UInt128;
        let scrutinee = KernelMatch::test_scrutinee(
            [MachineIntegerType::Int128, format]
                .map(|ty| AlgebraicValueType::Program(ty.program_type()))
                .to_vec(),
        );
        let AlgebraicTermNode::Variable(selector) = scrutinee.node else {
            panic!("symbolic scrutinee")
        };
        let scrutinee = KernelTermImport::default().algebraic(&scrutinee);
        let wide = |id| machine_variable(format, id);
        let choice = |left, right| {
            machine_if(
                &StoredConditionTerm::variable(guard),
                wide(left),
                wide(right),
            )
        };
        let first = machine_variable(MachineIntegerType::Int128, signed);
        let matched = KernelMatch::test_arm(
            scrutinee.clone(),
            vec![first.clone(), wide(unsigned)],
            BindingNames::written(&["signed".into(), "unsigned".into()]),
            choice(free, unsigned),
        )
        .into_term();
        let exports = KernelTermExport::machine_export_count();
        let result = substitute_word(&matched, free, &wide(unsigned));
        let KernelTermNode::Match(result) = result.node() else {
            panic!("machine match result")
        };
        assert_eq!(result.arguments[0], scrutinee);
        let [arm] = result.arms.as_slice() else {
            panic!("one arm")
        };
        let [left, right] = arm.bindings.as_slice() else {
            panic!("two bindings")
        };
        let fresh = *MachineOperandView::Shared(right).variable().unwrap();
        assert!(![selector, signed, unsigned, free, guard].contains(&fresh));
        assert_eq!(left, &first);
        assert_eq!(right, &wide(fresh));
        assert_eq!(arm.binding_names.get(1), Some("unsigned"));
        assert_eq!(result.arguments[1], choice(unsigned, fresh));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn unsized_match_arguments_keep_wide_declarations_retained_during_scope_walks() {
        use crate::kernel::proof::term_rewrite::IntegerSubstitutionVariableCollector;
        use crate::kernel::test_terms::machine_variable;
        use crate::kernel::{AlgebraicValueType, KernelMatch, WrittenWordSlot};
        use crate::kernel::{KernelTermExport, VerificationSession};

        let _session = VerificationSession::enter();
        let signed = Variable(996_478);
        let unsigned = Variable(996_479);
        let formats = [MachineIntegerType::Int128, MachineIntegerType::UInt128];
        let scrutinee = KernelMatch::test_scrutinee(
            formats
                .map(|format| AlgebraicValueType::Program(format.program_type()))
                .to_vec(),
        );
        let AlgebraicTermNode::Variable(selector) = scrutinee.node else {
            panic!("symbolic scrutinee");
        };
        let bindings = formats
            .into_iter()
            .zip([signed, unsigned])
            .map(|(format, variable)| AlgebraicValue::Program(format.symbolic_value(variable)))
            .collect();
        let expected_scrutinee = KernelTermImport::default().algebraic(&scrutinee);
        let body = machine_variable(formats[1], unsigned);
        let slot = WrittenWordSlot::fixture_match_arm(
            scrutinee,
            "Arm",
            bindings,
            BindingNames::written(&["signed".into(), "unsigned".into()]),
            body.clone(),
        );
        let format = MachineIntegerType::Int32;
        let root = KernelTerm::written_word_call(format, "selected".into(), [slot]);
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
        let Some((name, [slot @ WrittenWordSlot::Produced(_)])) = root.node().written_word_slots()
        else {
            panic!("written match argument");
        };
        assert_eq!(name, "selected");
        let opened = slot.opened(formats[1]);
        let KernelTermNode::Match(result) = opened.node() else {
            panic!("match argument");
        };
        assert_eq!(result.arguments, [expected_scrutinee, body]);
        let [arm] = result.arms.as_slice() else {
            panic!("one match arm")
        };
        assert_eq!(arm.variant, "Arm");
        assert_eq!(
            arm.bindings,
            [
                machine_variable(formats[0], signed),
                machine_variable(formats[1], unsigned)
            ]
        );
        assert_eq!(arm.binding_names.get(0), Some("signed"));
        assert_eq!(arm.binding_names.get(1), Some("unsigned"));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.node().written_call_has_native_output());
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
        use crate::kernel::test_terms as t;
        let fold = t::int32_range_fold(
            accumulator,
            item,
            [
                t::int32_literal(0),
                t::int32_literal(1),
                t::int32_literal(2),
                t::int32_var(accumulator),
            ],
        );
        let matched = KernelMatch::test_arm(
            KernelTermImport::default().algebraic(&scrutinee),
            vec![],
            Default::default(),
            fold,
        )
        .into_term();
        let typed = KernelTerm::fixture_call(
            KernelType::Program(format.program_type()),
            "inner".into(),
            vec![
                matched.clone(),
                KernelTerm::variable(KernelType::Integer, Variable(996_477)),
            ],
        );
        let expected = BTreeSet::from([selector, accumulator, item]);
        let check_walk = |root: &KernelTerm, collect: fn(&KernelTerm, &mut BTreeSet<Variable>)| {
            let exports = KernelTermExport::machine_export_count();
            let arm_outputs = KernelMatch::scalar_output_count();
            let mut actual = BTreeSet::new();
            collect(root, &mut actual);
            assert_eq!(actual, expected);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
        };
        check_walk(&typed, collect_shared_bound_variables);
        let setup_exports = KernelTermExport::machine_export_count();
        let setup_arm_outputs = KernelMatch::scalar_output_count();
        let boxed = t::written_word_call(format, "boxed_word", [matched.clone()]);
        let declared = crate::kernel::DeclaredResultType::int32();
        for word in [matched, boxed.clone()] {
            let arguments = vec![
                PureFunctionArgument::from(t::int32_value(word)),
                PureFunctionArgument::Integer(IntegerTerm::constant_i64(13).into()),
            ];
            let application = SharedPureApplication::intern_carried(
                "inner".into(),
                arguments.clone(),
                declared.clone(),
            );
            let captured = KernelTermImport::click_call_root(format, &application);
            let direct =
                t::written_mixed_call(format, "inner", arguments.clone(), declared.clone());
            let outer = t::word_call_with_mixed_argument(
                format,
                "outer",
                "inner",
                arguments,
                declared.clone(),
            );
            for (written, producer) in [(direct, captured), (outer.clone(), outer)] {
                check_walk(&written, collect_machine_bound_variables);
                let observation = SharedMachineIntegerTerm::from_shared(format, producer).unwrap();
                let root = KernelTerm::machine_observation_leaf(format, observation);
                check_walk(&root, collect_shared_bound_variables);
                assert!(!written.node().written_call_has_native_output());
                assert!(!root.node().written_call_has_native_output());
            }
            assert!(!application.has_native_call_output());
            assert!(!application.has_written_scalar_argument_output(0));
        }
        assert!(!boxed.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), setup_exports);
        assert_eq!(KernelMatch::scalar_output_count(), setup_arm_outputs);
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
        use crate::kernel::test_terms::{int32_add, int32_var};
        let _session = crate::kernel::VerificationSession::enter();
        let [x, y, free] = [31, 32, 33].map(Variable);
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let scrutinee = KernelTermImport::default().algebraic(&scrutinee);
        let body = |a, b| int32_add(int32_add(int32_var(a), int32_var(b)), int32_var(free));
        let matched = |variable| {
            let root = KernelMatch::test_arm(
                scrutinee.clone(),
                vec![int32_var(variable)],
                BindingNames::written(&["payload".into()]),
                body(x, y),
            )
            .into_term();
            StoredMachineTerm::from_root(root).unwrap()
        };
        let replace = |term| substitute_bitvector_variable_in_word(term, x, &int32_var(y));
        let shadowed = matched(x);
        let capturing = matched(y);
        let exports = KernelTermExport::machine_export_count();
        let outputs = KernelMatch::scalar_output_count();
        assert_eq!(replace(&shadowed).root(), shadowed.root());
        let result = replace(&capturing);
        let Some(KernelTermNode::Match(rewritten)) = result.root().map(KernelTerm::node) else {
            panic!("symbolic match");
        };
        assert_eq!(rewritten.arguments[0], scrutinee);
        let [arm] = rewritten.arms.as_slice() else {
            panic!("single arm")
        };
        let [declaration] = arm.bindings.as_slice() else {
            panic!("machine declaration")
        };
        let fresh = *MachineOperandView::Shared(declaration)
            .variable()
            .expect("machine binder");
        assert!(![x, y, free].contains(&fresh));
        assert_eq!(rewritten.arguments[1], body(y, fresh));
        assert_eq!(arm.binding_names.get(0), Some("payload"));
        let substitute_argument = |word: &StoredMachineTerm| {
            let value = crate::kernel::RetainedInt32::from_match_root(word.root().unwrap().clone())
                .unwrap();
            walk_pure_function_argument(
                &PureFunctionArgument::from(ProgramValue::Int32(value)),
                &BitvectorSubstitution::from_operand(x, &int32_var(y)),
            )
        };
        let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(same)) =
            substitute_argument(&shadowed)
        else {
            panic!("shadowed argument")
        };
        assert_eq!(same.producer(), shadowed.root().unwrap());
        let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(next)) =
            substitute_argument(&capturing)
        else {
            panic!("substituted argument")
        };
        let KernelTermNode::Match(next) = next.producer().node() else {
            panic!("retained match")
        };
        let binder = *MachineOperandView::Shared(&next.arms[0].bindings[0])
            .variable()
            .unwrap();
        assert!(![x, y, free].contains(&binder));
        assert_eq!(next.arguments[1], body(y, binder));
        assert_eq!(KernelMatch::scalar_output_count(), outputs);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn substitution_freshens_match_binder_while_preserving_free_replacement() {
        let x = Variable(9001);
        let y = Variable(9002);
        let body = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
            "observe".into(),
            vec![
                PureFunctionArgument::from(ProgramValue::int32_variable(y)),
                PureFunctionArgument::from(ProgramValue::int32_variable(x)),
                PureFunctionArgument::from(crate::kernel::test_terms::int32_variable_value(9003)),
            ],
        ));
        let rewritten = substitute_bitvector_variable_in_integer(
            &symbolic_match(body, y),
            x,
            &crate::kernel::test_terms::int32_var(y),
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
        assert_eq!(application.arity(), 3);
        for (index, expected) in [fresh, y, Variable(9003)].into_iter().enumerate() {
            let Some(word) = application.argument(index).machine_input() else {
                panic!("expected the selected C argument");
            };
            assert_eq!(word.ty(), crate::kernel::MachineIntegerType::Int32);
            assert_eq!(word.operand_view().variable(), Some(&expected));
            assert_eq!(
                word.producer(),
                &crate::kernel::test_terms::int32_var(expected)
            );
        }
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
            vec![PureFunctionArgument::from(ProgramValue::int32_variable(y))],
        ));
        let rewritten = substitute_bitvector_variable_in_integer(
            &symbolic_match(body, y),
            y,
            &crate::kernel::test_terms::int32_var(z),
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
            &[PureFunctionArgument::from(ProgramValue::int32_variable(y))]
        );
    }

    #[test]
    fn substitution_freshens_each_integral_match_carrier() {
        let source = Variable(9040);
        let replacement = Variable(9041);
        let carriers = [
            ProgramValue::Bool(crate::kernel::RetainedBool::byte_variable(replacement)),
            MachineIntegerType::Int8.symbolic_value(replacement),
            MachineIntegerType::Int16.symbolic_value(replacement),
            MachineIntegerType::Int32.symbolic_value(replacement),
            MachineIntegerType::UInt8.symbolic_value(replacement),
            MachineIntegerType::UInt16.symbolic_value(replacement),
            MachineIntegerType::UInt32.symbolic_value(replacement),
            MachineIntegerType::Int64.symbolic_value(replacement),
            MachineIntegerType::UInt64.symbolic_value(replacement),
        ];
        for carrier in carriers {
            let body = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
                "observe".into(),
                vec![PureFunctionArgument::from(ProgramValue::int32_variable(
                    source,
                ))],
            ));
            let rewritten = substitute_bitvector_variable_in_integer(
                &symbolic_match_with_binding(body, AlgebraicValue::Program(carrier.clone())),
                source,
                &crate::kernel::test_terms::int32_var(replacement),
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

    use crate::kernel::test_terms as t;

    fn application(integer: IntegerTerm, machine: KernelTerm) -> IntegerTerm {
        IntegerTerm::PureFunctionApplication(SharedPureApplication::intern_fixture(
            "opaque".into(),
            vec![
                PureFunctionArgument::Integer(integer.into()),
                PureFunctionArgument::from(t::int32_value(machine)),
            ],
        ))
    }

    #[test]
    fn integer_substitution_descends_function_and_reverse_conversion_arguments() {
        let from = Variable(87);
        let converted = t::integer_to_machine(MachineIntegerType::Int32, IntegerTerm::var(from));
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
                        t::integer_to_machine(
                            MachineIntegerType::Int32,
                            IntegerTerm::constant_i64(9)
                        )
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
                Term::Integer(application(IntegerTerm::var(from), t::int32_var(bound)).into()),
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
                Term::Integer(application(IntegerTerm::var(bound), t::int32_var(bound)).into()),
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
                crate::kernel::test_terms::scaled_int32_root(
                    crate::kernel::test_terms::integer_to_machine(
                        crate::kernel::MachineIntegerType::Int32,
                        IntegerTerm::var(free_index),
                    ),
                    4,
                ),
            ),
            crate::kernel::LoadKind::Int32,
            4,
        );
        let replacement = IntegerTerm::Machine(t::int32_index(t::int32_var(load)));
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
        let Some(rewritten_load) = machine.operand_view().variable() else {
            panic!("registered load was expanded into the memory state")
        };
        let (rewritten_memory, rewritten_pointer) =
            crate::kernel::eval::registered_load_for_variable(rewritten_load)
                .expect("replacement load must retain its defining pointer");
        assert_eq!(rewritten_memory, memory);
        let crate::kernel::OffsetView::Int32Scaled { index, byte_width } =
            rewritten_pointer.offset.view()
        else {
            panic!("expected the scaled witness index");
        };
        assert_eq!(byte_width, 4);
        let (destination, value) = index.operand_view().stored_integer_conversion().unwrap();
        assert_eq!(destination, MachineIntegerType::Int32);
        assert_eq!(value, SharedIntegerTerm::from(IntegerTerm::var(free_index)));
    }

    fn program_int_equality(left: Variable, right: Variable) -> Proposition {
        Proposition::Equal(
            Term::Bitvector32(crate::kernel::StoredMachineTerm::variable(
                crate::kernel::MachineIntegerType::Int32,
                left,
            )),
            Term::Bitvector32(crate::kernel::StoredMachineTerm::variable(
                crate::kernel::MachineIntegerType::Int32,
                right,
            )),
        )
    }

    #[test]
    fn integer_substitution_freshens_nested_program_binder_by_carrier() {
        let source = Variable(9_200);
        let c_binder = Variable(9_201);
        let replacement = IntegerTerm::Machine(t::int32_index(t::int32_var(c_binder)));
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            c_binder,
            Sort::INT32,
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
            Sort::INT32,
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
            MachineOperandView::Shared(&t::integer_address(&Address::symbolic(inner_pointer))),
        )
        .expect("pointer observations are Integer-valued");
        let pointer_value = |variable| {
            Term::ProgramValue(
                ProgramValue::Pointer(Pointer::new(
                    Address::symbolic(variable),
                    ProgramType::Int32.ptr(),
                ))
                .into(),
            )
        };
        let proposition = crate::kernel::quantifiers::test_forall(
            Default::default(),
            outer_c,
            Sort::INT32,
            crate::kernel::quantifiers::test_exists(
                "inner".into(),
                inner_integer,
                Sort::Integer,
                crate::kernel::quantifiers::test_forall(
                    Default::default(),
                    inner_pointer,
                    Sort::for_pointer(ProgramType::Int32.ptr(), None).unwrap(),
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
            int32_index(
                crate::kernel::test_terms::int32_literal(0),
                crate::kernel::test_terms::int32_literal(1),
            ),
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            program_item(source),
        );
        let from = rewrite_source(source);
        let exports = KernelTermExport::machine_export_count();
        let replacement = replacement.producer();
        let mut rewrite =
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&from, replacement);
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

    fn int32_index(
        start: crate::kernel::KernelTerm,
        end: crate::kernel::KernelTerm,
    ) -> IntegerRangeFoldIndex {
        IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::from_shared(start).unwrap(),
            end: SharedIntegerRangeEndpoint::from_shared(end).unwrap(),
        }
    }

    fn program_item(value: Variable) -> IntegerTerm {
        program_item_value(crate::kernel::test_terms::int32_var(value))
    }

    fn program_item_value(value: KernelTerm) -> IntegerTerm {
        IntegerTerm::Machine(crate::kernel::test_terms::int32_index(value))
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
            int32_index(
                crate::kernel::test_terms::int32_literal(0),
                crate::kernel::test_terms::int32_literal(1),
            ),
            IntegerTerm::var(accumulator),
            accumulator,
            item,
            body,
        );

        let replaced = substitute_bitvector_variable_in_integer(
            &fold,
            source,
            &crate::kernel::test_terms::int32_var(item),
        );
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
            if machine.operand_view().variable() == Some(&free_zero))
        );
        let IntegerTerm::Add(prefix, free_item) = left.as_ref() else {
            panic!("missing free y+1 term")
        };
        assert!(matches!(free_item.as_ref(), IntegerTerm::Machine(machine)
            if machine.operand_view().variable() == Some(&free_y_plus_one)));
        let IntegerTerm::Add(replaced_source, bound_item) = prefix.as_ref() else {
            panic!("missing source and item terms")
        };
        assert!(
            matches!(replaced_source.as_ref(), IntegerTerm::Machine(machine)
            if machine.operand_view().variable() == Some(&item))
        );
        assert!(matches!(bound_item.as_ref(), IntegerTerm::Machine(machine)
            if machine.operand_view().variable() == Some(&fresh_item)));
    }

    #[test]
    fn int32_fold_substitution_keeps_bound_item_but_rewrites_endpoints_and_initial() {
        let source = Variable(70_010);
        let accumulator = Variable(70_011);
        let body = program_item(source);
        let fold = IntegerTerm::range_fold(
            int32_index(
                crate::kernel::test_terms::int32_var(source),
                crate::kernel::test_terms::int32_var(source),
            ),
            program_item(source),
            accumulator,
            source,
            body,
        );

        let replaced = substitute_bitvector_variable_in_integer(
            &fold,
            source,
            &crate::kernel::test_terms::int32_literal(9),
        );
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
        for endpoint in [start, end] {
            assert_eq!(
                endpoint
                    .machine_operand()
                    .operand_view()
                    .written_literal_bits(),
                Some((MachineIntegerType::Int32, 9))
            );
        }
        // The initial value was `to_integer(source)`, so substituting a literal
        // decides that observation: it is the mathematical 9, the same Integer
        // an evaluation of `to_integer(9)` produces. The body's observation is
        // of the bound item and stays an observation.
        assert_eq!(initial.as_ref(), &IntegerTerm::constant_i64(9));
        assert!(matches!(body.as_ref(), IntegerTerm::Machine(machine)
            if machine.operand_view().variable() == Some(&source)));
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
            &crate::kernel::test_terms::int32_literal(9),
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
        let format = MachineIntegerType::UInt32;
        let wrong_width = crate::kernel::test_terms::machine_variable(format, Variable(70_054));
        let malformed = IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(format, wrong_width).unwrap(),
        );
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
        use crate::kernel::test_terms::{int32_var, scale_int32, substitute_word};
        let _session = crate::kernel::VerificationSession::enter();
        for bytes in [4u32, 8] {
            let memory = intern_memory(SymbolicMemory::new());
            let binder = Variable(70_156 + u64::from(bytes));
            let target = Variable(70_170 + u64::from(bytes));
            let address =
                |id| Address::new(AddressBase::ExternalArgument, scale_int32(int32_var(id), 4));
            let original = crate::kernel::eval::select_exact_scalar_cell(
                &ProgramPoint::unplaced(&memory),
                &address(binder),
                LoadKind::Int32,
                bytes,
            )
            .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32);
            let substituted = substitute_word(&original, binder, &int32_var(target));
            assert!(matches!(
                substituted.node(),
                KernelTermNode::MemoryLoad { .. }
            ));
            let observed = crate::kernel::eval::scalar_read_observation(
                MachineOperandView::Shared(&substituted),
            )
            .unwrap();
            assert_eq!(observed.bytes, bytes);
            assert_eq!(observed.pointer, address(target));
        }
    }

    #[test]
    fn int32_fold_substitution_rewrites_registered_load_address_only() {
        let item = Variable(70_056);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block("array", 16));
        let pointer = Address::new(
            AddressBase::Concrete("array".into()),
            crate::kernel::test_terms::int32_var_offset(item, 4),
        );
        let load_variable = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
        );
        let body = program_item(load_variable);
        let result = instantiate_integer_range_fold_step(
            &body,
            Variable(70_057),
            &IntegerTerm::constant_i64(0),
            item,
            &program_item_value(crate::kernel::test_terms::int32_literal(0)),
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
                crate::kernel::test_terms::int32_var_offset(item, 4),
            ),
        );
        let load_variable = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
        );
        let body = program_item(load_variable);
        let result = instantiate_integer_range_fold_step(
            &body,
            Variable(70_059),
            &IntegerTerm::constant_i64(0),
            item,
            &program_item_value(crate::kernel::test_terms::int32_literal(0)),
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
        use crate::kernel::test_terms as t;
        let mut payload = t::int32_var(source);
        for _ in 0..64 {
            payload = t::int32_add(payload, t::int32_literal(1));
        }
        let term = program_item_value(payload);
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
                        &crate::kernel::test_terms::int32_literal(7),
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
            &crate::kernel::test_terms::int32_literal(7),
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
        Pointer::new(Address::symbolic(variable), ProgramType::Int32.ptr())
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
            Sort::for_pointer(ProgramType::Int32.ptr(), None).unwrap(),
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
            Sort::for_pointer(ProgramType::Int32.ptr(), None).unwrap(),
            leaf,
        );
        assert_eq!(
            substitute_pointer_value_in_proposition(&shadowed, from, &pointer_value(captured))
                .unwrap(),
            shadowed
        );
    }

    fn observed(variable: Variable) -> IntegerTerm {
        use crate::kernel::test_terms as t;
        IntegerTerm::Machine(t::int32_index(t::int32_var(variable)))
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
        for sort in [Sort::INT32, Sort::Integer] {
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
                let expected = if sort == Sort::INT32 {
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
        let witness = crate::kernel::test_terms::int32_variable(70_132);
        let instantiate =
            || try_substitute_bitvector_variable_in_proposition(&source, variable, &witness);
        let candidate = crate::kernel::test_terms::stored(witness.clone());
        let guided =
            || crate::kernel::try_instantiate_guided_candidate(&source, variable, &candidate);
        let close = || {
            crate::kernel::quantifiers::close_forall(
                Default::default(),
                variable,
                crate::kernel::Sort::INT32,
                &source,
            )
        };
        // Matching a quantified fact to a goal renames the fact's binder.
        let aligned = || {
            crate::kernel::api::substitute_quantified_body_capture_free(
                &source,
                variable,
                Variable(70_135),
                &crate::kernel::Sort::INT32,
            )
        };
        // Forty-one instances spend every limit below while one is formed.
        let index = crate::kernel::test_terms::int32_variable(70_133);
        let less_equal = |left: KernelTerm, right: KernelTerm| {
            Box::new(Proposition::condition_is(
                crate::kernel::test_terms::root_condition::signed_less_equal(left, right),
                true,
            ))
        };
        let literal = crate::kernel::test_terms::int32_literal;
        let finite = crate::kernel::reasoning::forall_int32(
            Variable(70_133),
            Proposition::Implies(
                Box::new(Proposition::And(
                    less_equal(literal(0), index.clone()),
                    less_equal(index.clone(), literal(40)),
                )),
                less_equal(index, crate::kernel::test_terms::int32_variable(70_134)),
            ),
        );
        let enumerated = || {
            crate::kernel::finite_forall_goal_instances(&finite, false)?
                .map(|(_, instance)| instance)
                .last()?
        };
        // The guided search also walks a lone index word and address offset.
        let mut index_word = crate::kernel::test_terms::int32_variable(variable.0);
        for other in 70_140..70_240 {
            index_word = crate::kernel::test_terms::int32_add(
                index_word,
                crate::kernel::test_terms::int32_variable(other),
            );
        }
        let any = source.clone();
        let stored_word = crate::kernel::test_terms::stored(index_word.clone());
        let word = || {
            try_substitute_bitvector_variable_in_word(&stored_word, variable, &witness)
                .map(|_| any.clone())
        };
        let scaled = crate::kernel::test_terms::scaled_int32_node(index_word, 4);
        let offset = || {
            try_substitute_bitvector_variable_in_pointer_offset(&scaled, variable, &witness)
                .map(|_| any.clone())
        };
        for walk in [
            &instantiate as &dyn Fn() -> Option<Proposition>,
            &word,
            &offset,
            &guided,
            &close,
            &enumerated,
            &aligned,
        ] {
            assert!(walk().is_some());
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
                            let result = walk();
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
                Term::Bitvector32(crate::kernel::StoredMachineTerm::variable(
                    crate::kernel::MachineIntegerType::Int32,
                    variable,
                )),
                Term::Integer(IntegerTerm::var(variable).into()),
            ],
        };
        assert_eq!(
            substitute_machine_constant_in_pure_proposition(&source, variable, 7),
            Ok(Proposition::Predicate {
                name: "opaque".into(),
                arguments: vec![
                    Term::Integer(IntegerTerm::constant_i64(7).into()),
                    Term::Bitvector32(crate::kernel::StoredMachineTerm::from(7)),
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
                sort: Sort::INT32,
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
fn substitution_keeps_a_raw_boolean_byte_in_a_match_and_folds_logical_casts() {
    use crate::kernel::{KernelMatch, KernelTermExport, RetainedBool, VerificationSession};
    let _session = VerificationSession::enter();
    let name = Variable(999_951);
    let byte = MachineIntegerType::UInt8;
    let two = KernelTerm::written_machine_literal(byte, 2);
    let variable = ProgramValue::Bool(RetainedBool::byte_variable(name));
    let (_, matched) = KernelMatch::test_boolean(variable.clone());
    let (_, nested) = KernelMatch::test_boolean(matched.clone());
    let exports = KernelTermExport::machine_export_count();
    let outputs = KernelMatch::scalar_output_count();
    let substitute = |value| substitute_bitvector_variable_in_program_value(value, name, &two);
    let byte_value = substitute(&variable);
    let ProgramValue::Bool(ref raw) = byte_value else {
        unreachable!()
    };
    assert_eq!(raw.written_literal_bits(), Some((byte, 2)));
    let mut expected = byte_value;
    for input in [&matched, &nested] {
        let ProgramValue::Bool(result) = substitute(input) else {
            unreachable!()
        };
        let KernelTermNode::Match(matched) = result.operand_root().node() else {
            panic!("a substitution must preserve the program match")
        };
        let [_, body] = matched.arguments.as_slice() else {
            panic!("one arm")
        };
        let crate::kernel::program_argument!(value) =
            KernelTermExport::default().argument(body).unwrap()
        else {
            panic!("Boolean arm")
        };
        assert_eq!(value, expected);
        assert!(!result.operand_root().has_exported_machine_leaf());
        expected = ProgramValue::Bool(result);
    }
    let condition = StoredConditionTerm::from_root(KernelTerm::boolean_comparison_raw(
        byte,
        CompareRelation::Equal,
        [
            KernelTerm::variable(KernelType::Program(ProgramType::UInt8), name),
            two.clone(),
        ],
    ))
    .unwrap();
    let cast = ProgramValue::Bool(RetainedBool::cast(byte, &condition));
    assert_eq!(substitute(&cast), ProgramValue::bool_constant(true));
    assert_eq!(KernelMatch::scalar_output_count(), outputs);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[cfg(test)]
#[test]
fn float_argument_substitution_keeps_bit_patterns_and_unchanged_producers() {
    use crate::kernel::{KernelTermExport, MachineBinaryOp, VerificationSession, WrittenWordSlot};
    let _session = VerificationSession::enter();
    let name = Variable(999_952);
    for (format, carrier, bits) in [
        (
            KernelFloatType::Float32,
            MachineIntegerType::UInt32,
            0x7fc0_0123,
        ),
        (
            KernelFloatType::Float64,
            MachineIntegerType::UInt64,
            0x8000_0000_0000_0000,
        ),
    ] {
        let ty = KernelType::Program(format.program_type());
        let sibling = KernelTerm::variable(ty.clone(), Variable(999_953));
        let argument = KernelTerm::variable(ty, name);
        let call = KernelTerm::float_call(
            format,
            "float_payload".into(),
            vec![(argument, None), (sibling.clone(), None)],
        );
        let operand = format.retain(call);
        let replacement = KernelTerm::written_machine_literal(carrier, bits);
        let other = KernelTerm::variable(
            KernelType::Program(carrier.program_type()),
            Variable(999_954),
        );
        let sum = KernelTerm::machine_binary_shared(
            carrier,
            MachineBinaryOp::Add,
            [replacement.clone(), other],
        );
        for replacement in [&replacement, &sum] {
            let exports = (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count(),
            );
            let value = substitute_bitvector_variable_in_program_value(&operand, name, replacement);
            let root = match &value {
                ProgramValue::Float32(bits) => bits.root(),
                ProgramValue::Float64(bits) => bits.root(),
                _ => panic!("float call"),
            };
            let KernelTermNode::FloatCall(call) = root.node() else {
                panic!("call retained")
            };
            if replacement == &sum {
                let Some(WrittenWordSlot::Produced(producer)) =
                    call.arguments[0].node().written_word_slot()
                else {
                    panic!("compound replacement");
                };
                assert_eq!(producer.operand_root(), &sum);
                assert!(!producer.has_written_output());
            } else {
                assert_eq!(call.arguments[0], format.written_literal(carrier, bits));
            }
            assert_eq!(call.arguments[1], sibling);
            assert_eq!(
                (
                    KernelTermExport::machine_export_count(),
                    KernelTermExport::float_export_count()
                ),
                exports
            );
        }
        let source = rewrite_source(name);
        let mut proof = crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, &sum);
        let _ = proof.term(&Term::ProgramValue(operand.into()));
        assert!(
            proof.refusal().is_some(),
            "proof rewriting still refuses non-atomic float bits"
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
        ProgramValue::UInt32(crate::kernel::RetainedUInt32::literal(u128::from(u32::MAX))),
        ProgramValue::int64_literal(i64::MIN),
        ProgramValue::uint64_literal(u64::MAX),
        crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0x80000000)),
        crate::kernel::float32(crate::kernel::FloatWord::int32_bits(1)),
        crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0x7f800000)),
        crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0x7f800123)),
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x8000000000000000)),
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x3ff0000010000000)),
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x7ff0000000000000)),
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0xfff8000000000123)),
    ];
    for value in sources {
        for target in [ProgramType::Float32, ProgramType::Float64] {
            let (symbolic_value, literal) = if let Some(view) =
                crate::kernel::FloatOperandView::from_value(&value)
            {
                let (carrier, bits) = view.literal().expect("literal bit pattern");
                let symbolic = match view.format() {
                    crate::kernel::KernelFloatType::Float32 => crate::kernel::float32(variable),
                    crate::kernel::KernelFloatType::Float64 => crate::kernel::float64(variable),
                };
                (symbolic, KernelTerm::written_machine_literal(carrier, bits))
            } else {
                let (format, operand) = value.written_integer_root().expect("integer cast source");
                (format.symbolic_value(variable), operand.clone())
            };
            let symbolic = evaluate_cast(symbolic_value, target);
            let actual =
                substitute_bitvector_variable_in_program_value(&symbolic, variable, &literal);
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
    assert_eq!(
        substitute_bitvector_variable_in_program_value(
            &nested,
            variable,
            &crate::kernel::test_terms::int32_literal(16_777_217)
        ),
        evaluate_cast(
            evaluate_cast(
                crate::kernel::test_terms::int32_literal_value(16_777_217),
                ProgramType::Float32
            ),
            ProgramType::Float64
        ),
    );
    for (source, symbolic, literal) in [
        (
            crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0x3fe00000)),
            crate::kernel::float32(variable),
            crate::kernel::test_terms::int32_literal(0x3fe00000),
        ),
        (
            crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x3ffc000000000000)),
            crate::kernel::float64(variable),
            crate::kernel::test_terms::uint64_literal(0x3ffc000000000000),
        ),
    ] {
        for target in crate::kernel::machine_integer::FORMATS_THROUGH_64 {
            let symbolic = evaluate_cast(symbolic.clone(), target.program_type());
            let actual =
                substitute_bitvector_variable_in_program_value(&symbolic, variable, &literal);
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
        use crate::kernel::{
            FloatClassification, KernelFloatType, KernelTermExport, ProgramType, test_terms as t,
        };
        let fold = t::int32_fold_node(
            t::int32_literal(0),
            t::int32_variable(999982),
            t::int32_literal(0),
            Variable(999983),
            Variable(999984),
            t::int32_variable(999983),
        );
        let expected = BTreeSet::from([Variable(999983), Variable(999984)]);
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let converted =
                KernelTerm::float_convert(format, ProgramType::Int32, fold.clone()).unwrap();
            let root = KernelTerm::numeric_float_convert(
                ProgramType::Int32,
                format.program_type(),
                converted.clone(),
            )
            .unwrap();
            let classification =
                KernelTerm::float_classify(format, FloatClassification::Finite, converted.clone())
                    .unwrap();
            let field = StoredConditionTerm::from_root(classification).unwrap();
            let retained = StoredProgramValue::from(ExecutionValue::Shared(converted.clone()));
            let float = format.retain(converted);
            let boolean = ProgramValue::of_stored_bool(field.clone());
            let words = KernelTermExport::machine_export_count();
            let floats = KernelTermExport::float_export_count();
            let mut actual = BTreeSet::new();
            collect_machine_bound_variables(&root, &mut actual);
            assert_eq!(actual, expected);
            actual.clear();
            collect_term_bound_variables(&Term::ProgramValue(retained.clone()), &mut actual);
            assert_eq!(actual, expected);
            actual.clear();
            collect_program_expression_bound_variables(
                &ProgramExpression::Value(retained),
                &mut actual,
            );
            assert_eq!(actual, expected);
            for value in [&float, &boolean] {
                actual.clear();
                collect_program_value_bound_variables(value, &mut actual);
                assert_eq!(actual, expected);
            }
            actual.clear();
            collect_condition_view_bound_variables(field.producer_view(), &mut actual);
            assert_eq!(actual, expected);
            assert_eq!(KernelTermExport::machine_export_count(), words);
            assert_eq!(KernelTermExport::float_export_count(), floats);
        }
    }
}

#[cfg(test)]
#[test]
fn stored_machine_freshness_collects_binders_in_guards_and_arms() {
    let _session = crate::kernel::VerificationSession::enter();
    use crate::kernel::test_terms as t;
    let fold = |id| {
        t::int32_fold_node(
            t::int32_literal(0),
            t::int32_variable(999970),
            t::int32_literal(0),
            Variable(id),
            Variable(id + 1),
            t::int32_variable(id),
        )
    };
    let guard = t::root_condition::written_comparison(
        MachineIntegerType::Int32,
        CompareRelation::LessThan,
        [&fold(999971), &t::int32_literal(1)],
    );
    let root = t::machine_if(&guard, fold(999973), fold(999975));
    let value = ExecutionValue::Shared(root.clone());
    let expected = (999971..=999976).map(Variable).collect::<BTreeSet<_>>();
    let KernelTermNode::If { arguments } = root.node() else {
        panic!("expected a shared machine conditional");
    };
    let guard = StoredConditionTerm::from_root(arguments[0].clone()).unwrap();
    let format = MachineIntegerType::Int32;
    let call = t::written_word_call(format, "with_arms", [root.clone()]);
    let cast = KernelTerm::bool_cast(format, arguments[0].clone()).unwrap();
    let slot = crate::kernel::WrittenWordSlot::rewritten_argument(cast).unwrap();
    let cast_call = KernelTerm::written_word_call(format, "with_guard".into(), [slot]);
    let before = crate::kernel::KernelTermExport::machine_export_count();
    for (input, binders) in [
        (&call, expected.clone()),
        (
            &cast_call,
            BTreeSet::from([Variable(999971), Variable(999972)]),
        ),
    ] {
        let mut actual = BTreeSet::new();
        collect_shared_bound_variables(input, &mut actual);
        assert_eq!(actual, binders);
        assert!(!input.node().written_call_has_native_output());
    }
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
    use crate::kernel::test_terms::{int32_fold_node, int32_literal, int32_var, scaled_int32_node};
    let fold = |id| {
        int32_fold_node(
            int32_literal(0),
            int32_var(Variable(50)),
            int32_literal(0),
            Variable(id),
            Variable(id + 1),
            int32_var(Variable(id)),
        )
    };
    let offset = scaled_int32_node(fold(51), 4);
    let address = Address::symbolic(Variable(56)).with_offset(offset.clone());
    let pointer = Pointer::new(address.clone(), ProgramType::Int32.ptr())
        .with_element_count(fold(53).with_machine_observation_type(MachineIntegerType::UInt64));
    let null = Address::null();
    let empty = Pointer::new(null.clone(), ProgramType::Int32.ptr())
        .with_element_count(crate::kernel::test_terms::uint64_literal(0));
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
    let offset = crate::kernel::test_terms::scaled_int32_root(
        crate::kernel::test_terms::int32_fold_node(
            crate::kernel::test_terms::int32_literal(0),
            crate::kernel::test_terms::int32_var(end),
            crate::kernel::test_terms::int32_literal(0),
            accumulator,
            item,
            crate::kernel::test_terms::int32_var(accumulator),
        ),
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
    let to = crate::kernel::test_terms::int32_literal(17);
    let input = AddressOffset::raw_add(
        crate::kernel::test_terms::int32_var_offset(from, 4),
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
fn bound_variables_of_shared_arithmetic_visit_the_integer_conversion_without_export() {
    use crate::kernel::{KernelTermExport, MachineBinaryOp, MachineUnaryOp};
    let _session = crate::kernel::VerificationSession::enter();
    let [a, b] = [Variable(999987), Variable(999988)];
    let sum = SharedIntegerTerm::intern(IntegerTerm::add(IntegerTerm::var(a), IntegerTerm::var(b)));
    let format = MachineIntegerType::Int32;
    let converted = KernelTerm::integer_to_machine(format, sum.root().clone()).unwrap();
    let complement =
        KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, converted.clone());
    let root = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [converted.clone(), complement],
    );
    let mut variables = BTreeSet::new();
    let integers = KernelTermExport::integer_export_count();
    let words = KernelTermExport::machine_export_count();
    collect_machine_bound_variables(&root, &mut variables);
    assert_eq!(variables, BTreeSet::from([a, b]));
    assert_eq!(KernelTermExport::integer_export_count(), integers);
    assert_eq!(KernelTermExport::machine_export_count(), words);
    assert!(!converted.has_machine_leaf_output());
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
    let leaf = |v| crate::kernel::test_terms::machine_variable(format, v);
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
        &replacement,
    ) else {
        panic!("expected a rewritten spec value");
    };
    assert_eq!(spec_value.root(), Some(&replaced));
    let condition = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::LessThan,
        [leaf(from), leaf(other)],
    );
    let rewritten =
        substitute_bitvector_variable_in_common_condition(&condition, from, &replacement).unwrap();
    assert_eq!(
        rewritten,
        KernelTerm::boolean_comparison(
            format,
            CompareRelation::LessThan,
            [replacement.clone(), leaf(other)],
        )
    );
    let variable = leaf(to);
    for term in source {
        for (input, expected) in [(&variable, &expected), (&replacement, &replaced)] {
            let rewritten = substitute_bitvector_variable_in_term(&term, from, input);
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
    for (input, root) in [(&variable, &expected), (&replacement, &replaced)] {
        let rewritten = substitute_bitvector_variable_in_memory(&memory, from, input);
        assert_eq!(
            rewritten.cells.get_retained(&address).unwrap().shared(),
            Some(root)
        );
        let union = rewritten.union_cells.get(&key).unwrap();
        assert!(union.is_observed());
        assert_eq!(union.value().shared(), Some(root));
        let Some(crate::kernel::MemoryConstructionKind::Transform { arguments, .. }) =
            rewritten.diagnostic_construction()
        else {
            panic!("expected memory substitution provenance");
        };
        assert_eq!(arguments[1].shared(), Some(input));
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
        let arguments = |variable| {
            vec![
                PureFunctionArgument::Integer(IntegerTerm::Variable(Variable(variable)).into()),
                PureFunctionArgument::algebraic(seed(variable + 1)),
            ]
        };
        let float = |format: crate::kernel::KernelFloatType, name: &str, variable| {
            let mut inputs = crate::kernel::KernelTermImport::for_exact_field_inputs();
            let children = arguments(variable)
                .iter()
                .map(|argument| (inputs.argument(argument), None))
                .collect();
            format.retain(KernelTerm::float_call(format, name.into(), children))
        };
        let pointer = Pointer::new(
            Address::symbolic(Variable(1_012_900)),
            ProgramType::Int32.ptr(),
        );
        let numeric = ProgramValue::machine_call(
            MachineIntegerType::UInt64,
            "scalar_numeric".into(),
            arguments(1_012_910),
        )
        .unwrap();
        let bound = KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(1_012_950));
        vec![
            crate::kernel::float32(KernelTerm::float_call(
                crate::kernel::KernelFloatType::Float32,
                "scalar_bound".into(),
                vec![(bound, None)],
            )),
            float(
                crate::kernel::KernelFloatType::Float32,
                "scalar_float32",
                1_012_920,
            ),
            float(
                crate::kernel::KernelFloatType::Float64,
                "scalar_float64",
                1_012_930,
            ),
            MachineIntegerType::UInt64.symbolic_value(Variable(1_012_940)),
            ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(numeric.clone()),
                pointer: Box::new(pointer.clone()),
                kind: PointerIntegerKind::Exact,
            }),
            ProgramValue::PointerInteger(PointerIntegerValue {
                numeric: Box::new(numeric),
                pointer: Box::new(pointer.with_type(ProgramType::Void.ptr())),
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
        let plain = Pointer::new(address(1_099_500), ProgramType::Int32.ptr());
        let pointers = vec![
            plain.clone(),
            plain.clone().with_test_provenance(address(1_099_501)),
            plain.clone().with_address(Address::new(
                AddressBase::Symbolic(Variable(1_099_502)),
                AddressOffset::constant(8),
            )),
            plain.with_element_count(crate::kernel::test_terms::uint64_var(Variable(1_099_503))),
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
            let slot = ApplicationSlot::scalar_fixture(value.clone());
            let ApplicationSlot::Scalar { producer, .. } = &slot else {
                panic!("scalar slot {value:?}");
            };
            assert!(
                slot.retained_compound_machine_argument().is_none(),
                "{value:?}"
            );
            shared += usize::from(producer.value().shared().is_some());
            let mut retained = BTreeSet::new();
            collect_expression_value_bound_variables(producer.value(), &mut retained);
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

        let call = crate::kernel::test_terms::written_mixed_slots(
            MachineIntegerType::UInt8,
            "scalar_observe",
            arguments.into_iter().map(ApplicationSlot::scalar_fixture),
            DeclaredResultType::int32(),
        );
        let stored = RetainedProgramValue::from(ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_built_root(&call).unwrap(),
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
