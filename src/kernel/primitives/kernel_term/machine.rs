//! Lossless machine-value boundary. Result type and operator format are
//! separate: a uint32 value can contain a sign-free int32 word operation.
use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::primitives::{TrailingLiteral, TrailingLiterals};

fn retained_machine_input(node: &KernelTermNode) -> Option<&OldMachineTerm> {
    match node {
        KernelTermNode::MachineObservationInput { observation, .. } => Some(observation.value()),
        KernelTermNode::WrittenMachine(value) => Some(value.value()),
        _ => None,
    }
}

impl KernelTerm {
    /// Borrow the selected producer behind an observation without asking for
    /// its written output. An observation that holds only a native input
    /// remains the selected operand.
    pub(in crate::kernel) fn retained_observation_producer(&self) -> &Self {
        let mut term = self;
        while let KernelTermNode::MachineObservationInput { observation, .. } = term.node()
            && let Some(producer) = observation.written_root()
        {
            term = producer;
        }
        term
    }

    /// Import one exact descriptor leaf without resolving a variable through
    /// the load registry or reinterpreting a literal at its enclosing carrier.
    pub(in crate::kernel) fn from_written_machine_leaf(
        carrier: MachineIntegerType,
        word: &OldMachineTerm,
    ) -> Option<Self> {
        if let OldMachineTerm::RetainedVariable(variable) = word {
            return Some(variable.root().with_machine_observation_type(carrier));
        }
        let operand = MachineOperandView::from(word);
        if let MachineOperandView::Shared(root) = operand {
            return Some(root.with_machine_observation_type(carrier));
        }
        Self::from_written_leaf(carrier, operand.written_leaf()?)
    }

    pub(in crate::kernel) fn from_written_leaf(
        carrier: MachineIntegerType,
        leaf: WrittenMachineLeaf,
    ) -> Option<Self> {
        let node = match leaf {
            WrittenMachineLeaf::Literal(format, bits) => {
                if bits > format.format().mask() {
                    return None;
                }
                KernelTermNode::MachineLiteral(KernelMachineLiteral::from_term_bits(format, bits))
            }
            WrittenMachineLeaf::Variable(variable) => KernelTermNode::Variable(variable),
            WrittenMachineLeaf::ThreadHandle(id) => KernelTermNode::ThreadHandle(id),
        };
        Some(Self::intern(
            KernelType::Program(carrier.program_type()),
            node,
        ))
    }

    pub(crate) fn thread_handle(id: ThreadHandleId) -> Self {
        Self::intern(
            KernelType::Program(ProgramType::UInt64),
            KernelTermNode::ThreadHandle(id),
        )
    }

    pub(crate) fn application_count(application: &SharedPureApplication) -> Self {
        Self::count_for_observation(MachineIntegerType::UInt64, application, false)
    }

    pub(in crate::kernel::primitives) fn count_for_observation(
        format: MachineIntegerType,
        application: &SharedPureApplication,
        observed: bool,
    ) -> Self {
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::ApplicationCount(KernelApplicationCount {
                application: application.clone(),
                observed,
            }),
        )
    }

    /// Preserve this producer's typed root through a still-native field.
    pub(crate) fn retained_machine_leaf(&self) -> Option<OldMachineTerm> {
        match self.node() {
            KernelTermNode::MachineLiteral(_) => Some(OldMachineTerm::RetainedLiteral(
                SharedMachineLeaf(self.clone()),
            )),
            KernelTermNode::ThreadHandle(_) => {
                Some(OldMachineTerm::SharedLeaf(SharedMachineLeaf(self.clone())))
            }
            KernelTermNode::Variable(_) if self.is_machine_variable() => Some(
                OldMachineTerm::RetainedVariable(RetainedMachineVariable(self.clone())),
            ),
            _ => None,
        }
    }

    pub(crate) fn is_machine_variable(&self) -> bool {
        matches!(self.node(), KernelTermNode::Variable(_))
            && matches!(self.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some())
    }

    /// The low bits of an arithmetic result at its written machine format.
    pub(in crate::kernel) fn machine_word(format: MachineIntegerType, bits: u128) -> Self {
        let bits = bits & format.format().mask();
        KernelMachineLiteral::constant_term(MachineIntegerConstant::from_term_bits(
            format.format(),
            bits,
        ))
    }

    /// Preserve the supplied bits of an unsized word argument. A computed
    /// machine word has already been reduced to the result width.
    pub(crate) fn written_machine_literal(format: MachineIntegerType, bits: u128) -> Self {
        // Zero is a recurring operand in arithmetic and proof construction.
        // Keep the two immutable roots so reading either spelling skips the
        // allocation and lookup of another interner key.
        static SIGNED_ZERO: std::sync::OnceLock<KernelTerm> = std::sync::OnceLock::new();
        static UNSIGNED_ZERO: std::sync::OnceLock<KernelTerm> = std::sync::OnceLock::new();
        let zero = match (format, bits) {
            (MachineIntegerType::Int32, 0) => Some((&SIGNED_ZERO, KernelMachineLiteral::Word32(0))),
            (MachineIntegerType::UInt32, 0) => {
                Some((&UNSIGNED_ZERO, KernelMachineLiteral::UInt32(0)))
            }
            _ => None,
        };
        if let Some((root, literal)) = zero {
            return root
                .get_or_init(|| {
                    Self::intern_node(
                        KernelType::Program(format.program_type()),
                        KernelTermNode::MachineLiteral(literal),
                    )
                })
                .clone();
        }
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineLiteral(KernelMachineLiteral::from_term_bits(format, bits)),
        )
    }

    pub(crate) fn int32_literal(bits: u32) -> Self {
        Self::intern(
            KernelType::Program(ProgramType::Int32),
            KernelTermNode::MachineLiteral(KernelMachineLiteral::Word32(bits)),
        )
    }

    /// Evaluate two written literals at a 32-bit operator. Mixed-width
    /// identities select an original operand; a refused shift keeps its
    /// count. Only words of the operator's width adopt its signedness.
    pub(in crate::kernel) fn checked_word32_literal_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        (left, a): (&Self, &KernelMachineLiteral),
        (right, b): (&Self, &KernelMachineLiteral),
    ) -> Self {
        use MachineBinaryOp as Op;
        debug_assert!(matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ));
        if let Some(bits) = a.logical_result(format, op, b) {
            return Self::machine_word(format, bits);
        }
        let (x, y) = (a.word32(), b.word32());
        let word = |root: &Self, bits: Option<u32>| match bits {
            Some(bits) => Self::machine_word(format, bits.into()),
            None => root.clone(),
        };
        let mut left = word(left, x);
        let mut right = word(right, y);
        let same = a.written_bits() == b.written_bits();
        let zero = || Self::machine_word(format, 0);
        match op {
            Op::Multiply | Op::BitwiseAnd if x == Some(0) || y == Some(0) => return zero(),
            Op::BitwiseOr if x == Some(u32::MAX) || y == Some(u32::MAX) => {
                return Self::machine_word(format, u32::MAX.into());
            }
            Op::Subtract | Op::BitwiseXor if same => return zero(),
            Op::BitwiseOr | Op::BitwiseAnd if same => {
                return left.with_machine_observation_type(format);
            }
            Op::Multiply | Op::Divide if y == Some(1) => {
                return left.with_machine_observation_type(format);
            }
            Op::Multiply if x == Some(1) => return right.with_machine_observation_type(format),
            Op::BitwiseAnd if y == Some(u32::MAX) => {
                return left.with_machine_observation_type(format);
            }
            Op::BitwiseAnd if x == Some(u32::MAX) => {
                return right.with_machine_observation_type(format);
            }
            Op::Add | Op::Subtract | Op::BitwiseOr | Op::BitwiseXor | Op::ShiftRight
                if y == Some(0) =>
            {
                return left.with_machine_observation_type(format);
            }
            Op::ShiftLeft if y == Some(0) && format == MachineIntegerType::UInt32 => {
                return left.with_machine_observation_type(format);
            }
            Op::Add | Op::BitwiseOr | Op::BitwiseXor if x == Some(0) => {
                return right.with_machine_observation_type(format);
            }
            Op::BitwiseXor
                if crate::kernel::machine_operand_syntax_cmp(
                    MachineOperandView::Shared(&left),
                    MachineOperandView::Shared(&right),
                )
                .is_gt() =>
            {
                std::mem::swap(&mut left, &mut right);
            }
            _ => {}
        }
        Self::machine_binary_shared(format, op, [left, right])
    }

    /// The checking constructor for a 64-bit operation with two written
    /// literals. An identity preserves the selected spelling. A refused signed
    /// operation keeps the signed operands it read and a shift keeps its count.
    pub(in crate::kernel) fn checked_wide_literal_binary(
        format: MachineIntegerType,
        op: MachineBinaryOp,
        (left, a): (&Self, &KernelMachineLiteral),
        (right, b): (&Self, &KernelMachineLiteral),
    ) -> Self {
        use MachineBinaryOp as Op;
        let signed = format == MachineIntegerType::Int64;
        let read = |literal: &KernelMachineLiteral| {
            if signed {
                literal.signed64().map(|value| value as u64)
            } else {
                literal.unsigned64()
            }
        };
        let (x, y) = (read(a), read(b));
        let word = |bits: u64| Self::machine_word(format, u128::from(bits));
        match op {
            Op::Multiply if y == Some(1) => return left.with_machine_observation_type(format),
            Op::Multiply if x == Some(1) => return right.with_machine_observation_type(format),
            Op::Multiply if x == Some(0) || y == Some(0) => return word(0),
            Op::Subtract if signed && a.written_bits() == b.written_bits() => return word(0),
            Op::Add | Op::Subtract | Op::BitwiseOr if !signed && y == Some(0) => {
                return left.with_machine_observation_type(format);
            }
            Op::Add | Op::BitwiseOr if !signed && x == Some(0) => {
                return right.with_machine_observation_type(format);
            }
            Op::BitwiseAnd if !signed && (x == Some(0) || y == Some(0)) => return word(0),
            _ => {}
        }
        if let Some(bits) = a.logical_result(format, op, b) {
            return Self::machine_word(format, bits);
        }
        let mut operands = [left.with_machine_observation_type(format), right.clone()];
        if signed {
            match (op, a.signed64(), b.signed64()) {
                (Op::ShiftLeft, Some(x), _)
                    if x >= 0 && b.shift_count().is_some_and(|n| n < 64) =>
                {
                    operands[0] = word(x as u64);
                }
                (op, Some(x), Some(y)) if !op.is_shift() => {
                    operands = [word(x as u64), word(y as u64)];
                }
                _ => {}
            }
        }
        Self::machine_binary_shared(format, op, operands)
    }

    /// Wide shifts accept a literal count at either word width.
    pub(super) fn literal_shift_count(&self) -> Option<u32> {
        self.machine_literal()?.shift_count()
    }

    /// Read only literal roots, including a selected native compatibility input.
    pub(in crate::kernel) fn machine_literal(&self) -> Option<KernelMachineLiteral> {
        if let Some(producer) = self.written_machine_slot()
            && producer.program_type() == ProgramType::UInt64
        {
            let operand = producer.retained_uint64_operand()?;
            return MachineOperandView::Shared(&operand).written_literal();
        }
        match self.node() {
            KernelTermNode::MachineLiteral(_) => MachineOperandView::Shared(self).written_literal(),
            node if node.written_word_slot().is_some() => {
                MachineOperandView::Shared(self).written_literal()
            }
            node if node.written_word_slots().is_some() => None,
            _ => {
                let word = self
                    .retained_non_call_input()
                    .or_else(|| self.written_machine_input())?;
                MachineOperandView::from(word).written_literal()
            }
        }
    }

    /// Borrow a selected operand already owned by its machine input.
    pub(crate) fn retained_machine_input(&self) -> Option<&OldMachineTerm> {
        retained_machine_input(self.node())
    }

    pub(crate) fn has_retained_machine_call_input(&self) -> bool {
        self.node().written_word_slots().is_some()
            || matches!(
                self.node().written_word_slot(),
                Some(WrittenWordSlot::MixedCall(_))
            )
            || matches!(self.node(), KernelTermNode::MachineObservationInput { observation, .. }
                if observation.captured_machine_application().is_some()
                    || observation.written_call_parts().is_some())
    }

    /// Inspect an operand whose shape cannot be a retained call. Call readers
    /// borrow the application or its written slots separately.
    pub(crate) fn retained_non_call_input(&self) -> Option<&OldMachineTerm> {
        if self.has_retained_machine_call_input() {
            return None;
        }
        self.retained_machine_input()
    }

    /// Borrow a machine operand inside a generic scalar or argument descriptor.
    pub(crate) fn written_machine_input(&self) -> Option<&OldMachineTerm> {
        if let KernelTermNode::ImportedScalar(input) = self.node() {
            MachineIntegerType::from_program_type(input.carrier())?;
            return Some(input.value());
        }
        if self
            .written_machine_slot()
            .is_some_and(|value| value.program_type() == ProgramType::UInt64)
        {
            return None;
        }
        let PureFunctionArgument::Value(value) = self.written_argument()? else {
            return None;
        };
        match value.written_integer_operand()?.1 {
            MachineOperandView::Old(word) => Some(word),
            MachineOperandView::Shared(_) => None,
        }
    }

    pub(crate) fn machine_if_shared(format: MachineIntegerType, arguments: [Self; 3]) -> Self {
        debug_assert_eq!(arguments[0].ty(), &KernelType::Bool);
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineIf { arguments },
        )
    }
    /// Certificate source matching reads typed machine arguments directly.
    /// Other argument domains retain the written compatibility policy.
    pub(in crate::kernel) fn machine_call_identity(
        &self,
    ) -> Option<std::sync::Arc<PureApplicationIdentity>> {
        let KernelTermNode::Call { name, arguments } = self.node() else {
            return None;
        };
        match self.0.machine_leaf.0.get() {
            Some(MachineLeaf::Application(application)) => return Some(application.identity()),
            Some(MachineLeaf::BooleanApplication(_) | MachineLeaf::PredicateOperands(..)) => {
                return None;
            }
            Some(MachineLeaf::Old(_)) => {}
            None => {
                if let Some(identity) =
                    SharedPureApplication::identity_for_machine_roots(name, arguments)
                {
                    return Some(identity);
                }
            }
        }
        let OldMachineTerm::ClickFunctionApplication { name, arguments } =
            self.machine_conversion_leaf()?
        else {
            return None;
        };
        Some(SharedPureApplication::identity_for(name, arguments))
    }

    /// The machine output spelling of one Boolean conversion retains its
    /// original guard without traversing it.
    pub(super) fn written_bool_cast(&self) -> Option<OldMachineTerm> {
        let KernelTermNode::BoolCast {
            destination,
            operand,
        } = self.node()
        else {
            return None;
        };
        Some(OldMachineTerm::BoolCast {
            to: *destination,
            value: StoredConditionTerm::from_root(operand.clone())?,
        })
    }

    /// An explicitly retained native leaf or the compatibility reading of a
    /// mathematical integer conversion. The surrounding machine DAG is never
    /// exported; conversion Integer payloads stay shared.
    pub(crate) fn machine_conversion_leaf(&self) -> Option<&OldMachineTerm> {
        if let KernelTermNode::ApplicationCount(count) = self.node() {
            return Some(
                self.0.machine_leaf.get_or_init(|| {
                    OldMachineTerm::PureApplicationCount(count.application.clone())
                }),
            );
        }
        if let KernelTermNode::IntegerAddress {
            address,
            object_class,
            ..
        } = self.node()
        {
            return Some(self.0.machine_leaf.get_or_init(|| {
                OldMachineTerm::IntegerAddress(
                    Box::new(address.export().expect("address observation")),
                    AddressObjectClass::new(object_class.clone()),
                )
            }));
        }
        if let Some(operand) = self.retained_machine_input() {
            return Some(operand);
        }
        if let KernelTermNode::Call { name, arguments } = self.node()
            && matches!(self.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some())
        {
            // A bounded compatibility reading of this root. Machine arguments
            // keep their shared handles; no surrounding prefix is exported.
            return Some(self.0.machine_leaf.get_or_init(|| {
                crate::instrumentation::record_deterministic_work(name.len() + arguments.len() + 1);
                OldMachineTerm::ClickFunctionApplication {
                    name: name.clone(),
                    arguments: KernelTermExport::default().machine_call_arguments(arguments),
                }
            }));
        }
        if matches!(self.node(), KernelTermNode::BoolCast { .. }) {
            return Some(
                self.0
                    .machine_leaf
                    .get_or_init(|| self.written_bool_cast().expect("Boolean cast")),
            );
        }
        let KernelTermNode::IntegerToMachine {
            destination,
            operand,
        } = self.node()
        else {
            return None;
        };
        Some(self.0.machine_leaf.get_or_init(|| {
            OldMachineTerm::IntegerToMachine {
                destination: *destination,
                value: KernelTermExport::default()
                    .integer(operand)
                    .expect("Integer conversion operand"),
            }
        }))
    }

    /// Retain a legacy machine operator over shared children without folding.
    /// Child interpretation is supplied by the caller, as in the legacy node.
    pub(crate) fn machine_binary_shared(
        format: MachineIntegerType,
        operator: MachineBinaryOp,
        arguments: [Self; 2],
    ) -> Self {
        Self::machine_binary_shared_as(format, format, operator, arguments)
    }

    /// A checking word reading can have a different result interpretation from
    /// its operator format. Build that root directly, without an intermediate
    /// node followed by `with_machine_observation_type`.
    pub(crate) fn machine_binary_shared_as(
        result: MachineIntegerType,
        format: MachineIntegerType,
        operator: MachineBinaryOp,
        arguments: [Self; 2],
    ) -> Self {
        Self::intern(
            KernelType::Program(result.program_type()),
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            },
        )
    }

    pub(crate) fn machine_unary_shared(
        format: MachineIntegerType,
        operator: MachineUnaryOp,
        operand: Self,
    ) -> Self {
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineUnary {
                format,
                operator,
                operand,
            },
        )
    }

    pub(crate) fn machine_cast_shared(
        encoding: MachineCastSpelling,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        operand: Self,
    ) -> Self {
        Self::intern(
            KernelType::Program(destination.program_type()),
            KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            },
        )
    }

    /// Admit a plain arithmetic operator by its written shape to the
    /// sign-independent word equality index. Subsequent numeric readers can
    /// reuse this exact root without importing the same operator again.
    pub(in crate::kernel) fn plain_word32_evidence(&self) -> Option<SharedMachineIntegerTerm> {
        let KernelType::Program(program) = self.ty() else {
            return None;
        };
        let source = MachineIntegerType::from_program_type(*program)?;
        if source.format().bits() != 32 || self.plain_word_depth()? <= 1 {
            return None;
        }
        let format = MachineIntegerType::Int32;
        let root = Self::intern(
            KernelType::Program(format.program_type()),
            self.node().clone(),
        );
        if source != format {
            MACHINE_OBSERVATION_READINGS.with(|cache| {
                let mut cache = cache.borrow_mut();
                cache.insert((self.id(), format), root.clone());
                cache.insert((root.id(), source), self.clone());
            });
        }
        SharedMachineIntegerTerm::arithmetic_observation(format, root)
    }

    /// Change only the observation's numeric interpretation. The underlying
    /// word node and its format-tagged operations remain exactly as written.
    /// This literal as a value of the type its payload was written at, when
    /// a comparison filed it at a type that cannot read it (`0u64` as an
    /// operand of a sign-agnostic 64-bit equality). A raised value is read
    /// at its own type, so it must be one that reads the literal.
    pub(crate) fn machine_literal_at_written_type(&self) -> Option<Self> {
        let KernelTermNode::MachineLiteral(literal) = self.node() else {
            return None;
        };
        let KernelType::Program(program) = self.ty() else {
            return None;
        };
        let filed = MachineIntegerType::from_program_type(*program)?;
        if literal.constant_at(filed).is_some() {
            return None;
        }
        let written = literal.written_type()?;
        Some(KernelTerm::intern(
            KernelType::Program(written.program_type()),
            KernelTermNode::MachineLiteral(literal.clone()),
        ))
    }

    pub(crate) fn with_machine_observation_type(&self, format: MachineIntegerType) -> Self {
        if self.ty() == &KernelType::Program(format.program_type()) {
            return self.clone();
        }
        // The two signednesses of a plain word have identical syntax. Keep both
        // directions so a numeric index can recover the original producer when
        // it reads an unsigned operand as a signed word (or vice versa).
        if format.format().bits() == 32
            && self.plain_word_depth().is_some_and(|depth| depth > 1)
            && let KernelType::Program(program) = self.ty()
            && let Some(source) = MachineIntegerType::from_program_type(*program)
            && source.format().width() == format.format().width()
        {
            return MACHINE_OBSERVATION_READINGS.with(|cache| {
                let mut cache = cache.borrow_mut();
                let key = (self.id(), format);
                if let Some(value) = cache.get(&key) {
                    return value.clone();
                }
                let value = Self::intern(
                    KernelType::Program(format.program_type()),
                    self.node().clone(),
                );
                cache.insert((value.id(), source), self.clone());
                cache.insert(key, value.clone());
                value
            });
        }
        if !matches!(
            self.node(),
            KernelTermNode::MachineIf { .. } | KernelTermNode::Match(_)
        ) {
            return Self::intern(
                KernelType::Program(format.program_type()),
                self.node().clone(),
            );
        }
        // A conditional's arms have its observation type, unlike an arithmetic
        // operator whose own format determines its operands. Reinterpret the
        // selected word at every conditional arm, exactly as native import
        // does. Memoize DAG nodes so repeated signed/unsigned key readings do
        // not expand shared branches or revisit an already read suffix.
        MACHINE_OBSERVATION_READINGS.with(|cache| {
            let mut cache = cache.borrow_mut();
            let mut pending = vec![(self, false)];
            while let Some((term, finish)) = pending.pop() {
                let key = (term.id(), format);
                if cache.contains_key(&key) {
                    continue;
                }
                crate::instrumentation::record_deterministic_work(1);
                if term.ty() == &KernelType::Program(format.program_type()) {
                    cache.insert(key, term.clone());
                    continue;
                }
                let value = if let KernelTermNode::MachineIf { arguments } = term.node() {
                    if !finish {
                        pending.push((term, true));
                        pending.extend(arguments[1..].iter().map(|arm| (arm, false)));
                        continue;
                    }
                    Self::machine_if_shared(
                        format,
                        [
                            arguments[0].clone(),
                            cache[&(arguments[1].id(), format)].clone(),
                            cache[&(arguments[2].id(), format)].clone(),
                        ],
                    )
                } else if let KernelTermNode::Match(matched) = term.node() {
                    if !finish {
                        pending.push((term, true));
                        pending.extend(matched.arguments[1..].iter().map(|arm| (arm, false)));
                        continue;
                    }
                    let mut matched = matched.clone();
                    matched.result_type = KernelType::Program(format.program_type());
                    for body in &mut matched.arguments[1..] {
                        *body = cache[&(body.id(), format)].clone();
                    }
                    matched.into_term()
                } else {
                    Self::intern(
                        KernelType::Program(format.program_type()),
                        term.node().clone(),
                    )
                };
                cache.insert(key, value);
            }
            cache[&(self.id(), format)].clone()
        })
    }

    /// Construct one arithmetic operation structurally from shared children.
    /// Signed definedness belongs to the evaluator's separate obligations.
    #[cfg(test)]
    pub(crate) fn arithmetic_binary(
        format: MachineIntegerType,
        operator: MachineBinaryOp,
        arguments: [Self; 2],
    ) -> Result<Self, &'static str> {
        if !matches!(
            format,
            MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64
        ) || !matches!(
            operator,
            MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply
        ) || arguments
            .iter()
            .any(|arg| arg.ty() != &KernelType::Program(format.program_type()))
        {
            return Err("arithmetic requires matching 32-bit or 64-bit integer operands");
        }
        Ok(Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            },
        ))
    }
}

/// Exact legacy literal form, including the uint32-at-rest tag. Converting
/// through a mathematical value would erase that structural distinction.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum KernelMachineLiteral {
    Word32(u32),
    UInt32(u32),
    Int64(i64),
    UInt64(u64),
    Wide(MachineIntegerConstant),
    /// An unsized input can carry more bits than the format it names.
    Unmasked(MachineIntegerType, u128),
}

impl KernelMachineLiteral {
    /// A typed literal reading admits either 32-bit carrier at either
    /// 32-bit format. Every other width retains its written signedness.
    pub(crate) fn constant_at(&self, ty: MachineIntegerType) -> Option<MachineIntegerConstant> {
        let bits = match (self, ty) {
            (Self::Unmasked(..), _) => return None,
            (_, MachineIntegerType::Int32 | MachineIntegerType::UInt32) => {
                u128::from(self.word32()?)
            }
            (Self::Int64(value), MachineIntegerType::Int64) => u128::from(*value as u64),
            (Self::UInt64(value), MachineIntegerType::UInt64) => u128::from(*value),
            (Self::Wide(value), _) if value.format() == ty.format() => return Some(*value),
            _ => return None,
        };
        Some(MachineIntegerConstant::from_term_bits(ty.format(), bits))
    }

    fn converted_term(
        &self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
    ) -> Option<KernelTerm> {
        let value = self
            .constant_at(source)?
            .convert_modulo(destination.format());
        Some(Self::constant_term(value))
    }

    /// A signed 64-bit operation can read either 64-bit spelling. Narrow
    /// complements read an operand at its own format.
    pub(in crate::kernel) fn complement_at(&self, format: MachineIntegerType) -> Option<u128> {
        let bits = if format == MachineIntegerType::Int64 {
            u128::from(self.signed64()? as u64)
        } else {
            self.constant_at(format)?.bits()
        };
        Some(!bits & format.format().mask())
    }

    /// Fold a written operator over two literal roots. Signed left shift
    /// retains the operation when its result is outside the signed range,
    /// even though its cached low-word reading can still compute those bits.
    pub(in crate::kernel) fn logical_result(
        &self,
        format: MachineIntegerType,
        op: MachineBinaryOp,
        right: &Self,
    ) -> Option<u128> {
        match format {
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                let (left, right) = (self.word32()?, right.word32()?);
                let result =
                    if format == MachineIntegerType::Int32 && op == MachineBinaryOp::ShiftLeft {
                        super::super::term_operations::checked_signed_shift_left_const(left, right)?
                    } else {
                        op.evaluate_word32(format, left, right)?
                    };
                Some(result.into())
            }
            MachineIntegerType::Int64 => {
                let count = if op.is_shift() {
                    i64::from(right.shift_count()?)
                } else {
                    right.signed64()?
                };
                Some(u128::from(
                    op.evaluate_int64(self.signed64()?, count)? as u64
                ))
            }
            MachineIntegerType::UInt64 => {
                let count = if op.is_shift() {
                    u64::from(right.shift_count()?)
                } else {
                    right.unsigned64()?
                };
                Some(op.evaluate_uint64(self.unsigned64()?, count)?.into())
            }
            MachineIntegerType::Int8
            | MachineIntegerType::UInt8
            | MachineIntegerType::Int16
            | MachineIntegerType::UInt16 => {
                let a = self.constant_at(format)?.bits();
                let b = if op == MachineBinaryOp::ShiftLeft && right.word32().is_some() {
                    u128::from(right.word32()?)
                } else {
                    right.constant_at(format)?.bits()
                };
                op.evaluate_narrow(format, a, b)
            }
            _ => None,
        }
    }

    pub(in crate::kernel) fn shift_count(&self) -> Option<u32> {
        self.word32()
            .or_else(|| u32::try_from(self.signed64()?).ok())
    }

    pub(in crate::kernel) fn from_term_bits(format: MachineIntegerType, bits: u128) -> Self {
        if bits > format.format().mask() {
            return Self::Unmasked(format, bits);
        }
        match format {
            MachineIntegerType::Int32 => Self::Word32(bits as u32),
            MachineIntegerType::UInt32 => Self::UInt32(bits as u32),
            MachineIntegerType::Int64 => Self::Int64(bits as i64),
            MachineIntegerType::UInt64 => Self::UInt64(bits as u64),
            _ => Self::Wide(MachineIntegerConstant::from_term_bits(
                format.format(),
                bits,
            )),
        }
    }

    fn from_constant(value: MachineIntegerConstant) -> Self {
        Self::from_term_bits(MachineIntegerType::of_format(value.format()), value.bits())
    }

    /// The format a 64-bit or wide literal was written at. Either 32-bit
    /// format reads a 32-bit literal, so it names none.
    fn written_type(&self) -> Option<MachineIntegerType> {
        match self {
            Self::Int64(_) => Some(MachineIntegerType::Int64),
            Self::UInt64(_) => Some(MachineIntegerType::UInt64),
            Self::Wide(value) => Some(MachineIntegerType::of_format(value.format())),
            Self::Word32(_) | Self::UInt32(_) | Self::Unmasked(..) => None,
        }
    }

    pub(in crate::kernel) fn constant_term(value: MachineIntegerConstant) -> KernelTerm {
        let destination = MachineIntegerType::of_format(value.format());
        KernelTerm::intern(
            KernelType::Program(destination.program_type()),
            KernelTermNode::MachineLiteral(Self::from_constant(value)),
        )
    }

    /// Comparison and overflow constructors read a 32-bit literal as its word.
    pub(super) fn guard_operand(&self, format: MachineIntegerType) -> KernelTerm {
        let literal = if format.format().bits() == 32
            && let Some(bits) = self.word32()
        {
            Self::Word32(bits)
        } else if let Self::Wide(value) = self {
            Self::from_constant(*value)
        } else {
            self.clone()
        };
        KernelTerm::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineLiteral(literal),
        )
    }

    pub(crate) fn word32(&self) -> Option<u32> {
        match self {
            Self::Word32(bits) | Self::UInt32(bits) => Some(*bits),
            Self::Wide(value) if value.format().bits() == 32 => Some(value.bits() as u32),
            _ => None,
        }
    }

    pub(crate) fn unsigned64(&self) -> Option<u64> {
        match self {
            Self::UInt64(bits) => Some(*bits),
            Self::Wide(value) if value.format() == MachineIntegerType::UInt64.format() => {
                Some(value.bits() as u64)
            }
            _ => None,
        }
    }

    /// The signed reader also accepts unsigned 64-bit words by their bits.
    pub(crate) fn signed64(&self) -> Option<i64> {
        match self {
            Self::Int64(value) => Some(*value),
            Self::Wide(value) if value.format() == MachineIntegerType::Int64.format() => {
                Some(value.bits() as i64)
            }
            _ => self.unsigned64().map(|bits| bits as i64),
        }
    }

    pub(crate) fn written_bits(&self) -> (MachineIntegerType, u128) {
        use MachineIntegerType as T;
        match self {
            Self::Word32(v) => (T::Int32, u128::from(*v)),
            Self::UInt32(v) => (T::UInt32, u128::from(*v)),
            Self::Int64(v) => (T::Int64, u128::from(*v as u64)),
            Self::UInt64(v) => (T::UInt64, u128::from(*v)),
            Self::Wide(v) => (T::of_format(v.format()), v.bits()),
            Self::Unmasked(format, bits) => (*format, *bits),
        }
    }

    /// An atomic literal output, preserving its written carrier exactly.
    pub(crate) fn value_at(&self, format: MachineIntegerType) -> Option<ProgramValue> {
        wrap_exact(format, self.old_term())
    }

    pub(crate) fn old_term(&self) -> OldMachineTerm {
        let (format, bits) = self.written_bits();
        OldMachineTerm::literal_word(format, bits)
    }
}

impl KernelTerm {
    /// Arithmetic on an explicitly written word reads its low bits. An
    /// oversized literal still has no checked literal reading on its own.
    pub(in crate::kernel) fn written_arithmetic_reading(&self) -> Option<KernelMachineLiteral> {
        if let KernelTermNode::MachineLiteral(KernelMachineLiteral::Unmasked(format, bits)) =
            self.node()
        {
            return Some(match format {
                MachineIntegerType::Int32 => KernelMachineLiteral::Word32(*bits as u32),
                MachineIntegerType::UInt32 => KernelMachineLiteral::UInt32(*bits as u32),
                MachineIntegerType::Int64 => KernelMachineLiteral::Int64(*bits as i64),
                MachineIntegerType::UInt64 => KernelMachineLiteral::UInt64(*bits as u64),
                _ => return None,
            });
        }
        self.machine_constant_reading().cloned()
    }
}

pub(super) fn native_constant_reading(operand: &OldMachineTerm) -> Option<KernelMachineLiteral> {
    operand
        .uint64_as_const()
        .map(KernelMachineLiteral::UInt64)
        .or_else(|| operand.int64_as_const().map(KernelMachineLiteral::Int64))
        .or_else(|| operand.as_const().map(KernelMachineLiteral::Word32))
}

/// Cached checking metadata, never a replacement for the structural node.
/// Apply the existing constant readers to one operator over literal children;
/// signed overflow and undefined division/shift readings remain absent.
pub(super) fn constant_reading(node: &KernelTermNode) -> Option<KernelMachineLiteral> {
    match node {
        KernelTermNode::MachineLiteral(KernelMachineLiteral::Unmasked(..)) => None,
        KernelTermNode::MachineLiteral(value) => Some(value.clone()),
        // The native word reader recognizes the exact null address. Keep
        // the written zero offset distinct from an expression that evaluates to zero.
        KernelTermNode::IntegerAddress { address, .. }
            if matches!(address.atom(), AddressBase::Concrete(name) if name == "null")
                && matches!(address.offset().node(), KernelAddressOffset::Constant(0)) =>
        {
            Some(KernelMachineLiteral::UInt64(0))
        }
        KernelTermNode::MachineIf { arguments } => {
            let KernelTermNode::BoolLiteral(value) = arguments[0].node() else {
                return None;
            };
            let value = arguments[if *value { 1 } else { 2 }].machine_constant_reading()?;
            value
                .word32()
                .map(KernelMachineLiteral::Word32)
                .or_else(|| value.unsigned64().map(KernelMachineLiteral::UInt64))
                .or_else(|| value.signed64().map(KernelMachineLiteral::Int64))
        }
        KernelTermNode::MachineObservationInput { observation, .. }
            if observation.captured_machine_application().is_some()
                || observation.written_call_parts().is_some() =>
        {
            None
        }
        KernelTermNode::MachineObservationInput { observation, .. }
            if observation.written_root().is_some_and(|producer| {
                matches!(
                    producer.retained_observation_producer().node(),
                    KernelTermNode::Fold(_)
                        | KernelTermNode::ApplicationCount(_)
                        | KernelTermNode::MemoryLoad { .. }
                )
            }) =>
        {
            // These written forms never have a literal reading. A range fold
            // may reduce explicitly, but its unreduced spelling stays symbolic.
            None
        }
        KernelTermNode::MachineObservationInput { .. } | KernelTermNode::WrittenMachine(_) => {
            // Read the selected native leaf once, on introduction. Shared
            // parents reuse this metadata, including a literal-conditioned
            // native `If`, instead of exporting the enclosing DAG to read it.
            native_constant_reading(retained_machine_input(node)?)
        }
        KernelTermNode::MachineBinary {
            format: format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
            operator,
            arguments: [left, right],
        } => {
            let bits = operator.evaluate_word32(
                *format,
                left.written_arithmetic_reading()?.word32()?,
                right.written_arithmetic_reading()?.word32()?,
            )?;
            Some(if *format == MachineIntegerType::Int32 {
                KernelMachineLiteral::Word32(bits)
            } else {
                KernelMachineLiteral::UInt32(bits)
            })
        }
        KernelTermNode::MachineBinary {
            format,
            operator,
            arguments: [left, right],
        } => {
            let left = left.written_arithmetic_reading()?;
            let rhs = right.written_arithmetic_reading()?;
            Some(match format {
                MachineIntegerType::Int64 => {
                    let right = if operator.is_shift() {
                        i64::from(right.literal_shift_count()?)
                    } else {
                        rhs.signed64()?
                    };
                    KernelMachineLiteral::Int64(operator.evaluate_int64(left.signed64()?, right)?)
                }
                MachineIntegerType::UInt64 => {
                    let right = if operator.is_shift() {
                        u64::from(right.literal_shift_count()?)
                    } else {
                        rhs.unsigned64()?
                    };
                    KernelMachineLiteral::UInt64(
                        operator.evaluate_uint64(left.unsigned64()?, right)?,
                    )
                }
                _ => return None,
            })
        }
        KernelTermNode::MachineUnary {
            format,
            operator: MachineUnaryOp::BitwiseNot,
            operand,
        } => {
            let literal = operand.written_arithmetic_reading()?;
            Some(match format {
                MachineIntegerType::Int32 => KernelMachineLiteral::Word32(!literal.word32()?),
                MachineIntegerType::UInt32 => KernelMachineLiteral::UInt32(!literal.word32()?),
                MachineIntegerType::Int64 => KernelMachineLiteral::Int64(!literal.signed64()?),
                MachineIntegerType::UInt64 => KernelMachineLiteral::UInt64(!literal.unsigned64()?),
                _ => return None,
            })
        }
        KernelTermNode::MachineCast {
            encoding, operand, ..
        } => {
            use MachineCastSpelling as Cast;
            let reading = operand.machine_constant_reading()?;
            // Extensions accept narrow constants only at a literal root.
            // Computed operands must already have a readable wide value.
            let literal = operand.machine_literal();
            let word = literal.as_ref().and_then(KernelMachineLiteral::word32);
            Some(match encoding {
                Cast::Generic | Cast::UInt32From64 => return None,
                Cast::Int64From32 | Cast::Int64FromUInt32 => {
                    let value = match word {
                        Some(bits) if *encoding == Cast::Int64From32 => i64::from(bits as i32),
                        Some(bits) => i64::from(bits),
                        None => reading.signed64()?,
                    };
                    KernelMachineLiteral::Int64(value)
                }
                Cast::UInt64From32 | Cast::UInt64FromInt32 => {
                    let bits = match word {
                        Some(bits) if *encoding == Cast::UInt64FromInt32 => {
                            i64::from(bits as i32) as u64
                        }
                        Some(bits) => u64::from(bits),
                        None => reading.unsigned64()?,
                    };
                    KernelMachineLiteral::UInt64(bits)
                }
                Cast::UInt64FromInt64 => {
                    let bits = if literal.is_some() {
                        reading.signed64()? as u64
                    } else {
                        reading.unsigned64()?
                    };
                    KernelMachineLiteral::UInt64(bits)
                }
            })
        }
        _ => None,
    }
}

/// The kernel reads a conversion's spelling as the term does: its
/// `MachineCast` node keeps the [`MachineCastSpelling`], so an
/// import/export round trip preserves the exact constructor.
impl MachineCastSpelling {
    pub(crate) fn of_unary(
        op: BitvectorUnaryOp,
    ) -> Option<(Self, MachineIntegerType, MachineIntegerType)> {
        match op {
            BitvectorUnaryOp::Cast { spelling, from, to } => Some((spelling, from, to)),
            _ => None,
        }
    }

    pub(crate) fn unary(
        self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
    ) -> BitvectorUnaryOp {
        let (from, to) = self.legacy_formats().unwrap_or((source, destination));
        BitvectorUnaryOp::Cast {
            spelling: self,
            from,
            to,
        }
    }
}

pub(in crate::kernel) fn wrap_exact(
    format: MachineIntegerType,
    term: OldMachineTerm,
) -> Option<ProgramValue> {
    // value_from_term applies the word-format convention. This adapter must
    // preserve the payload exactly, including constants inside operations.
    Some(match format {
        MachineIntegerType::Int8 => ProgramValue::Int8(term),
        MachineIntegerType::UInt8 => ProgramValue::UInt8(term),
        MachineIntegerType::Int16 => ProgramValue::Int16(term),
        MachineIntegerType::UInt16 => ProgramValue::UInt16(term),
        MachineIntegerType::Int32 => ProgramValue::Int32(term),
        MachineIntegerType::UInt32 => ProgramValue::UInt32(term),
        MachineIntegerType::Int64 => ProgramValue::Int64(term),
        MachineIntegerType::UInt64 => {
            ProgramValue::UInt64(super::super::RetainedUInt64::from_exact_word(term)?)
        }
        MachineIntegerType::Int128 => ProgramValue::Int128(term),
        MachineIntegerType::UInt128 => ProgramValue::UInt128(term),
    })
}

impl KernelTermImport {
    /// Old bitvector calls carry no signature. Only import a generic call
    /// structurally when every operand supplies its own machine format.
    /// In particular, a bare variable does not inherit the result format.
    fn machine_word_call(
        &mut self,
        result: MachineIntegerType,
        name: &str,
        words: &[OldMachineTerm],
    ) -> Option<KernelTerm> {
        if crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)
            .is_some()
        {
            return None;
        }
        let arguments = words
            .iter()
            .map(|word| {
                let (format, operand) = MachineOperandView::Old(word).word_argument();
                if let MachineOperandView::Shared(root) = operand {
                    return Some(root.with_machine_observation_type(format?));
                }
                if let OldMachineTerm::PureApplicationCount(application) = word {
                    return Some(KernelTerm::application_count(application));
                }
                let format = format?;
                // Certification of opaque pointer indices distinguishes unsupported
                // conversions, including those nested inside a word argument.
                self.machine_arithmetic(format, word)
                    .filter(|argument| !argument.has_machine_conversions())
            })
            .collect::<Option<_>>()?;
        Some(KernelTerm::machine_word_call(
            result,
            name.into(),
            arguments,
        ))
    }

    /// Import arithmetic and typed Integer conversion leaves. Bool, pointer,
    /// and other opaque payloads retain their existing compatibility boundary.
    pub(crate) fn machine_arithmetic(
        &mut self,
        result: MachineIntegerType,
        term: &OldMachineTerm,
    ) -> Option<KernelTerm> {
        use OldMachineTerm as Old;
        if let Old::RetainedLiteral(leaf) | Old::SharedLeaf(leaf) = term {
            return Some(leaf.root().with_machine_observation_type(result));
        }
        if matches!(term, Old::MemoryLoad(..))
            || term.written_variable().is_some_and(|variable| {
                crate::kernel::registered_load_kind_for_variable(variable).is_some()
            })
        {
            return self.scalar_read(result, term);
        }
        if let Some(root) = self.float_to_machine(result, term) {
            return Some(root);
        }
        let node = match term {
            Old::PureFunctionApplication { name, arguments } => {
                return self.machine_word_call(result, name, arguments);
            }
            Old::AlgebraicMatch { .. } => {
                return Some(KernelMatch::import_machine(self, result, term)?.into_term());
            }
            Old::RangeFold { .. } => {
                return Some(
                    KernelFold::import_machine_in(self, term)?
                        .into_term()
                        .with_machine_observation_type(result),
                );
            }
            Old::If {
                condition,
                then_term,
                else_term,
            } => KernelTermNode::MachineIf {
                arguments: [
                    self.stored_condition(condition),
                    self.machine_arithmetic(result, then_term)?,
                    self.machine_arithmetic(result, else_term)?,
                ],
            },
            Old::BoolCast { to, value } => KernelTermNode::BoolCast {
                destination: *to,
                operand: self.stored_condition(value),
            },
            Old::IntegerToMachine { value, destination } => {
                let operand = self.integer(value);
                if operand.has_opaque_observation_boundary() {
                    return None;
                }
                KernelTermNode::IntegerToMachine {
                    destination: *destination,
                    operand,
                }
            }
            Old::RetainedBinary {
                format,
                op,
                left,
                right,
            } => {
                let root = KernelTerm::machine_binary_shared_as(
                    result,
                    *format,
                    *op,
                    [left.root().clone(), right.root().clone()],
                );
                return self.import_written_operator(
                    &root,
                    result,
                    written_unary::WrittenOperatorImport::Arithmetic,
                );
            }
            Old::RetainedUnary(unary) => {
                return self.import_written_operator(
                    &unary.root(),
                    result,
                    written_unary::WrittenOperatorImport::Arithmetic,
                );
            }
            value
                if value
                    .as_unary()
                    .and_then(|(op, _)| MachineCastSpelling::of_unary(op))
                    .is_some() =>
            {
                let (op, operand) = value.as_unary()?;
                let (encoding, source, destination) = MachineCastSpelling::of_unary(op)?;
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand: self.machine_arithmetic(source, operand)?,
                }
            }
            Old::PureApplicationCount(application) => {
                return Some(
                    KernelTerm::application_count(application)
                        .with_machine_observation_type(result),
                );
            }
            Old::RetainedVariable(variable) => KernelTermNode::Variable(*variable.variable()),
            _ => return None,
        };
        // Interning charges the one selected source node; no other bridge
        // or evaluator is invoked for these literal/variable leaves.
        Some(KernelTerm::intern(
            KernelType::Program(result.program_type()),
            node,
        ))
    }

    /// Construct a common machine call root. Numeric children retain their
    /// structure; opaque argument
    /// descriptors retain this producer's exact payload, not a semantic alias.
    pub(crate) fn machine_call(
        &mut self,
        result: MachineIntegerType,
        application: &SharedPureApplication,
    ) -> KernelTerm {
        let arguments = (0..application.arity())
            .map(|index| {
                if let Some(root) = application.retained_compound_machine_argument(index) {
                    return root.clone();
                }
                if self.exact_field_inputs {
                    let argument = application.argument(index);
                    if matches!(argument, PureFunctionArgument::SharedMachine(_)) {
                        // This is a typed input descriptor, not a boxed value
                        // argument. Keep its existing shared operand and exact
                        // envelope through native field storage/output.
                        KernelTerm::written_call_argument(application, index)
                    } else {
                        self.structural_argument(argument).unwrap_or_else(|| {
                            KernelTerm::written_call_argument(application, index)
                        })
                    }
                } else if let Some(root) = application.common_argument(index) {
                    root
                } else {
                    KernelTerm::written_call_argument(application, index)
                }
            })
            .collect();
        let root = KernelTerm::checked_call(
            KernelType::Program(result.program_type()),
            application.name().into(),
            arguments,
        );
        // Boxed numeric inputs have just been imported as shared children.
        // Their compatibility reading must use those handles, even if a later
        // producer reuses this root with an already-shared argument. Opaque
        // descriptors and shared numeric inputs can borrow the original call.
        if !application.has_written_machine_arguments() {
            root.0.machine_leaf.retain_application(application);
        }
        root
    }

    pub(crate) fn machine(
        &mut self,
        result: MachineIntegerType,
        term: &OldMachineTerm,
    ) -> KernelTerm {
        use KernelTermNode as Node;
        use OldMachineTerm as Old;
        crate::instrumentation::record_deterministic_work(1);
        if matches!(
            result,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) && let Old::IntegerAddress(address, object_class) = term
        {
            return KernelTerm::numeric_address_term(result, address, object_class.clone());
        }
        if let Some(read) = self.scalar_read(result, term) {
            return read;
        }
        if let Some(conversion) = self.float_to_machine(result, term) {
            return conversion;
        }
        let node = match term {
            Old::PureFunctionApplication { name, arguments } => {
                return self
                    .machine_word_call(result, name, arguments)
                    .unwrap_or_else(|| KernelTerm::imported_scalar(result.program_type(), term));
            }
            Old::PureApplicationCount(application) => {
                return KernelTerm::application_count(application)
                    .with_machine_observation_type(result);
            }
            Old::RetainedLiteral(leaf) | Old::SharedLeaf(leaf) => {
                return leaf.root().with_machine_observation_type(result);
            }
            Old::AlgebraicMatch { .. } => {
                return KernelMatch::import_machine(self, result, term)
                    .expect("machine match")
                    .into_term();
            }
            Old::RangeFold { .. } => {
                return KernelFold::import_machine_in(self, term)
                    .expect("machine fold")
                    .into_term()
                    .with_machine_observation_type(result);
            }
            Old::ClickFunctionApplication { name, arguments } => {
                return self.machine_call(
                    result,
                    &SharedPureApplication::intern(name.clone(), arguments.clone()),
                );
            }
            Old::If {
                condition,
                then_term,
                else_term,
            } => Node::MachineIf {
                arguments: [
                    self.stored_condition(condition),
                    self.machine(result, then_term),
                    self.machine(result, else_term),
                ],
            },
            Old::RetainedVariable(variable) => Node::Variable(*variable.variable()),
            Old::BoolCast { to, value } => Node::BoolCast {
                destination: *to,
                operand: self.stored_condition(value),
            },
            Old::IntegerToMachine { value, destination } => Node::IntegerToMachine {
                destination: *destination,
                operand: self.integer(value),
            },
            Old::RetainedBinary {
                format,
                op,
                left,
                right,
            } => {
                let root = KernelTerm::machine_binary_shared_as(
                    result,
                    *format,
                    *op,
                    [left.root().clone(), right.root().clone()],
                );
                return self
                    .import_written_operator(
                        &root,
                        result,
                        written_unary::WrittenOperatorImport::Machine,
                    )
                    .expect("written binary operator");
            }
            Old::RetainedUnary(unary) => {
                return self
                    .import_written_operator(
                        &unary.root(),
                        result,
                        written_unary::WrittenOperatorImport::Machine,
                    )
                    .expect("written machine operator");
            }
            // A legacy spelling's formats are fixed: the low word reads its
            // operand as `uint64` bits, not as its source C type.
            Old::Cast {
                spelling,
                value,
                from,
                to,
            } => Node::MachineCast {
                encoding: *spelling,
                source: *from,
                destination: *to,
                operand: self.machine(*from, value),
            },
            // Unrecognized untyped intrinsics, wrong-sort float inputs and
            // read/address descriptors not admitted above keep exact payloads.
            Old::FloatArithmetic(_) | Old::MemoryLoad(..) | Old::IntegerAddress(..) => {
                return KernelTerm::imported_scalar(result.program_type(), term);
            }
        };
        KernelTerm::intern(KernelType::Program(result.program_type()), node)
    }
}

#[cfg(test)]
mod word_call_tests {
    use super::*;

    #[test]
    fn pure_word_calls_preserve_written_formats_and_replay_as_the_same_producer() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let source = OldMachineTerm::var(Variable(1_006_321));
        let handle = KernelTerm::thread_handle(ThreadHandleId(17));
        let slice = SharedPureApplication::intern(
            "slice".into(),
            vec![PureFunctionArgument::Value(ProgramValue::Int32(
                source.clone(),
            ))],
        );
        let literal = KernelTerm::machine_word(MachineIntegerType::UInt32, 5);
        let words = vec![
            literal
                .with_machine_observation_type(format)
                .retained_machine_leaf()
                .unwrap(),
            OldMachineTerm::add(source.clone(), OldMachineTerm::constant(1)),
            handle.retained_machine_leaf().unwrap(),
            OldMachineTerm::PureApplicationCount(slice.clone()),
        ];
        let native = OldMachineTerm::PureFunctionApplication {
            name: "sample".into(),
            arguments: words.clone(),
        };
        let mut import = KernelTermImport::default();
        let root = import.machine(format, &native);
        let KernelTermNode::MachineWordCall { arguments, .. } = root.node() else {
            panic!("pure word call")
        };
        assert_eq!(arguments[0], literal);
        assert_eq!(arguments[0].ty(), &KernelType::Program(ProgramType::UInt32));
        assert_eq!(arguments[1].ty(), &KernelType::Program(ProgramType::Int32));
        assert_eq!(arguments[2], handle);
        assert_eq!(arguments[3], KernelTerm::application_count(&slice));
        let mixed = KernelTerm::checked_call(root.ty().clone(), "sample".into(), arguments.clone());
        assert_ne!(mixed, root);
        assert_eq!(KernelTermExport::machine(&root).unwrap(), native);
        assert!(
            crate::kernel::machine_operand_syntax_cmp(
                MachineOperandView::Shared(&root),
                MachineOperandView::Old(&native)
            )
            .is_eq()
        );
        let mut rewrite =
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(&source, &words[0]);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(matches!(
            result.node(),
            KernelTermNode::MachineWordCall { .. }
        ));
        assert_eq!(
            KernelTermExport::machine(&result).unwrap(),
            rewrite.bits(&native)
        );
        let ambiguous = OldMachineTerm::PureFunctionApplication {
            name: "sample".into(),
            arguments: vec![source.clone()],
        };
        assert!(matches!(
            import.machine(format, &ambiguous).node(),
            KernelTermNode::ImportedScalar(_)
        ));
    }
}

#[cfg(test)]
thread_local! {
    static MACHINE_EXPORT_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl KernelTermExport {
    /// Keep a typed call's original scalar producers for an argument consumer
    /// that still reads non-machine inputs as written descriptors.
    pub(in crate::kernel) fn machine_call_arguments(
        &mut self,
        arguments: &[KernelTerm],
    ) -> Vec<PureFunctionArgument> {
        arguments
            .iter()
            .map(|argument| {
                if let KernelType::Program(ty) = argument.ty()
                    && let Some(format) = MachineIntegerType::from_program_type(*ty)
                    && let Some(value) =
                        SharedMachineIntegerTerm::from_shared(format, argument.clone())
                {
                    PureFunctionArgument::SharedMachine(value)
                } else {
                    self.argument(argument).expect("typed call argument")
                }
            })
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn machine_export_count() -> usize {
        MACHINE_EXPORT_COUNT.with(std::cell::Cell::get)
    }

    pub(crate) fn machine(term: &KernelTerm) -> Result<OldMachineTerm, &'static str> {
        use KernelTermNode as Node;
        use OldMachineTerm as Old;
        #[cfg(test)]
        MACHINE_EXPORT_COUNT.with(|count| count.set(count.get() + 1));
        crate::instrumentation::record_deterministic_work(1);
        Ok(match term.node() {
            Node::FloatConvert { .. } => Self::float_to_machine(term)?,
            Node::Fold(fold) => fold.export_machine()?,
            Node::Match(matched) => matched.export_machine(&mut KernelTermExport::default())?,
            Node::MachineWordCall { name, arguments } => Old::PureFunctionApplication {
                name: name.clone(),
                arguments: arguments
                    .iter()
                    .map(Self::machine)
                    .collect::<Result<_, _>>()?,
            },
            Node::Call { name, arguments } if matches!(term.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some()) =>
            {
                let mut export = Self::default();
                Old::ClickFunctionApplication {
                    name: name.clone(),
                    arguments: arguments
                        .iter()
                        .map(|arg| export.argument(arg))
                        .collect::<Result<_, _>>()?,
                }
            }
            Node::MachineIf { arguments } => Old::If {
                condition: StoredConditionTerm::from_root(arguments[0].clone())
                    .ok_or("machine conditional guard")?,
                then_term: Box::new(Self::machine(&arguments[1])?),
                else_term: Box::new(Self::machine(&arguments[2])?),
            },
            Node::IntegerAddress {
                address,
                object_class,
                ..
            } => Old::IntegerAddress(
                Box::new(address.export()?),
                AddressObjectClass::new(object_class.clone()),
            ),
            Node::ApplicationCount(count) => Old::PureApplicationCount(count.application.clone()),
            Node::ThreadHandle(_) | Node::MachineLiteral(_) => {
                term.retained_machine_leaf().expect("typed leaf")
            }
            Node::Variable(_) if term.is_machine_variable() => {
                term.retained_machine_leaf().expect("machine variable")
            }
            Node::Variable(variable) => Old::var(*variable),
            Node::MemoryLoad {
                point,
                address,
                kind,
                ..
            } => {
                if let Some(MachineLeaf::Old(value)) = term.0.machine_leaf.0.get() {
                    value.clone()
                } else {
                    Old::read_named(point.clone(), address.export()?, *kind)
                }
            }
            Node::BoolCast { .. } => term.written_bool_cast().ok_or("Boolean cast operand")?,
            Node::IntegerToMachine {
                destination,
                operand,
            } => Old::IntegerToMachine {
                value: Self::default().integer(operand)?,
                destination: *destination,
            },
            Node::MachineBinary { .. } | Node::MachineUnary { .. } => {
                Self::check_written_operator(term)?;
                term.written_operator().expect("machine operator")
            }
            Node::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => Old::cast_node(*encoding, *source, *destination, Self::machine(operand)?),
            Node::MachineObservationInput { observation, .. } => observation.value().clone(),
            Node::WrittenMachine(value) => value.value().clone(),
            Node::ImportedScalar(_) | Node::ObservedArgument(_) | Node::CallArgument(_) => term
                .written_machine_input()
                .ok_or("expected a machine integer payload")?
                .clone(),
            _ => return Err("expected a machine kernel term"),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn integer_conversion_preserves_destination_and_operand_without_folding() {
        for destination in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt128,
        ] {
            let operand: SharedIntegerTerm = IntegerTerm::Add(
                IntegerTerm::constant_i64(1).into(),
                IntegerTerm::constant_i64(2).into(),
            )
            .into();
            let source = PureFunctionArgument::Value(wrap_exact(
                destination,
                OldMachineTerm::IntegerToMachine {
                    value: operand,
                    destination,
                },
            ));
            let common = KernelTermImport::default().argument(&source);
            assert!(
                matches!(common.node(), KernelTermNode::IntegerToMachine { destination: actual, .. } if *actual == destination)
            );
            assert_eq!(common.children()[0].ty(), &KernelType::Integer);
            assert!(matches!(
                common.children()[0].node(),
                KernelTermNode::IntegerOperation { .. }
            ));
            assert_eq!(
                KernelTermExport::default().argument(&common).unwrap(),
                source
            );
            drop(source);
            let restored = KernelTermExport::default().argument(&common).unwrap();
            assert_eq!(KernelTermImport::default().argument(&restored), common);
        }
    }

    #[test]
    fn only_the_exact_null_address_has_a_constant_word_reading() {
        let zero = KernelAddressOffset::Constant(0).into_shared().unwrap();
        let sum = KernelAddressOffset::Add([zero.clone(), zero])
            .into_shared()
            .unwrap();
        let null = Address::null();
        for (address, expected) in [
            (null.clone(), Some(0)),
            (null.offset_by_bytes(1), None),
            (
                null.with_offset(AddressOffset::try_from_shared(sum).unwrap()),
                None,
            ),
            (Address::symbolic(Variable(982815)), None),
        ] {
            let native =
                OldMachineTerm::IntegerAddress(Box::new(address), AddressObjectClass::NONE);
            assert_eq!(native.bitvector64_as_const(), expected);
            let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &native);
            assert_eq!(
                MachineOperandView::Shared(&root).uint64_constant(),
                expected
            );
        }
    }

    #[test]
    fn machine_bridge_preserves_formats_payloads_and_structure() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let constant = match format {
                MachineIntegerType::Int32 => OldMachineTerm::constant(u32::MAX),
                MachineIntegerType::UInt32 => OldMachineTerm::uint32_constant(u32::MAX),
                MachineIntegerType::Int64 => OldMachineTerm::int64_constant(i64::MIN),
                _ => OldMachineTerm::uint64_constant(u64::MAX),
            };
            for operator in [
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
            ] {
                let bits = OldMachineTerm::written_binary(
                    format,
                    operator,
                    OldMachineTerm::var(Variable(991100)),
                    constant.clone(),
                );
                let source = PureFunctionArgument::Value(wrap_exact(format, bits));
                let common = KernelTermImport::default().argument(&source);
                assert_eq!(common.ty(), &KernelType::Program(format.program_type()));
                assert_eq!(common.children().len(), 2);
                assert_eq!(
                    KernelTermExport::default().argument(&common).unwrap(),
                    source
                );
                assert_eq!(KernelTermImport::default().argument(&source), common);
            }
        }
        // The result's unsigned type does not retag a sign-free word node,
        // or change the exact constant representation used by its operand.
        let source =
            PureFunctionArgument::Value(ProgramValue::UInt32(OldMachineTerm::written_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                OldMachineTerm::constant(1),
                OldMachineTerm::uint32_constant(1),
            )));
        let term = KernelTermImport::default().argument(&source);
        assert_ne!(term.children()[0], term.children()[1]);
        assert_eq!(KernelTermExport::default().argument(&term).unwrap(), source);
    }

    #[test]
    fn specialized_casts_share_typed_nodes_without_losing_their_encoding() {
        use MachineCastSpelling as S;
        use MachineIntegerType as Ty;
        use OldMachineTerm as Old;
        let casts = [
            (S::Int64From32, Ty::Int32, Ty::Int64),
            (S::UInt64From32, Ty::UInt32, Ty::UInt64),
            (S::UInt32From64, Ty::UInt64, Ty::UInt32),
            (S::Int64FromUInt32, Ty::UInt32, Ty::Int64),
            (S::UInt64FromInt32, Ty::Int32, Ty::UInt64),
            (S::UInt64FromInt64, Ty::Int64, Ty::UInt64),
        ];
        for (spelling, source, destination) in casts {
            let constructor = |value| Old::legacy_cast(spelling, value);
            let operand = Old::var(Variable(991103));
            let value = PureFunctionArgument::Value(wrap_exact(
                destination,
                constructor(Box::new(operand.clone())),
            ));
            let common = KernelTermImport::default().argument(&value);
            assert!(matches!(common.node(), KernelTermNode::MachineCast { .. }));
            assert_eq!(
                common.children()[0].ty(),
                &KernelType::Program(source.program_type())
            );
            assert!(matches!(
                common.children()[0].node(),
                KernelTermNode::Variable(_)
            ));
            assert_eq!(
                common.ty(),
                &KernelType::Program(destination.program_type())
            );
            assert_eq!(
                KernelTermExport::default().argument(&common).unwrap(),
                value
            );
            assert_eq!(KernelTermImport::default().argument(&value), common);
            let generic = PureFunctionArgument::Value(wrap_exact(
                destination,
                Old::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                    value: Box::new(operand),
                },
            ));
            assert_ne!(KernelTermImport::default().argument(&generic), common);
        }
    }

    #[test]
    fn machine_import_keeps_complete_pointer_integer_metadata() {
        let value = ProgramValue::UInt64(OldMachineTerm::var(Variable(991101)))
            .complete_word(Address::symbolic(Variable(991102)));
        let source = PureFunctionArgument::Value(value);
        let term = KernelTermImport::default().argument(&source);
        assert!(matches!(term.node(), KernelTermNode::NativeDescriptor(_)));
        assert_eq!(KernelTermExport::default().argument(&term).unwrap(), source);
    }

    #[test]
    fn machine_cast_bridge_keeps_source_and_destination_without_evaluation() {
        let source = PureFunctionArgument::Value(ProgramValue::UInt64(OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::Int32,
            to: MachineIntegerType::UInt64,
            value: Box::new(OldMachineTerm::constant(u32::MAX)),
        }));
        let term = KernelTermImport::default().argument(&source);
        assert_eq!(
            term.children()[0].ty(),
            &KernelType::Program(ProgramType::Int32)
        );
        assert_eq!(term.ty(), &KernelType::Program(ProgramType::UInt64));
        assert!(matches!(term.node(), KernelTermNode::MachineCast { .. }));
        assert_eq!(KernelTermExport::default().argument(&term).unwrap(), source);
    }
}

thread_local! {
    static MACHINE_OBSERVATION_READINGS: std::cell::RefCell<std::collections::HashMap<(u64, MachineIntegerType), KernelTerm>> = Default::default();
    static CHECKED_CASTS: std::cell::RefCell<std::collections::HashMap<(u64, MachineIntegerType, MachineIntegerType, bool), KernelTerm>> = Default::default();
}

impl KernelTerm {
    /// Checking-only reconstruction of a generic cast over the shared arithmetic
    /// fragment. Children stay shared; literal folding matches the old checker.
    pub(crate) fn clear_cast_checks() {
        CHECKED_CASTS.with(|cache| cache.borrow_mut().clear());
        MACHINE_OBSERVATION_READINGS.with(|cache| cache.borrow_mut().clear());
    }

    /// C integer promotion of an 8- or 16-bit read folds a typed literal
    /// and otherwise keeps the source as the operand of a written widening.
    pub(crate) fn promote_narrow_to_int32(self, source: MachineIntegerType) -> Self {
        let destination = MachineIntegerType::Int32;
        debug_assert!(crate::kernel::is_narrow_widening32(source, destination));
        if let Some(value) = self
            .machine_literal()
            .and_then(|literal| literal.converted_term(source, destination))
        {
            return value;
        }
        Self::machine_cast_shared(MachineCastSpelling::Generic, source, destination, self)
    }

    pub(crate) fn checking_machine_cast(
        &self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
    ) -> Self {
        self.checking_machine_cast_with_policy(source, destination, false)
    }

    /// Generated premises preserve the native constructor's written inverse
    /// sign-cast pair; comparison readings may compose that pair instead.
    pub(crate) fn checking_machine_cast_preserving_sign_pairs(
        &self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
    ) -> Self {
        self.checking_machine_cast_with_policy(source, destination, true)
    }

    fn checking_machine_cast_with_policy(
        &self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        preserve_sign_pairs: bool,
    ) -> Self {
        assert!(self.is_shared_machine_operand());
        // A 32-to-64-bit extension has the one typed spelling lowering builds.
        if crate::kernel::machine_integer::conversion::extension_encoding(source, destination)
            .is_some()
        {
            return self.checking_legacy_machine_conversion(source, destination);
        }
        CHECKED_CASTS.with(|cache| {
            let mut cache = cache.borrow_mut();
            let mut term = self.clone();
            let mut source = source;
            let mut path = Vec::new();
            let result = loop {
                crate::instrumentation::record_deterministic_work(1);
                let key = (term.id(), source, destination, preserve_sign_pairs);
                if let Some(result) = cache.get(&key) {
                    break result.clone();
                }
                path.push(key);
                if source == destination {
                    break term.with_machine_observation_type(destination);
                }
                if let KernelTermNode::MachineLiteral(literal) = term.node()
                    && let Some(result) = literal.converted_term(source, destination)
                {
                    break result;
                }
                if let KernelTermNode::MachineCast {
                    encoding: MachineCastSpelling::Generic,
                    source: original,
                    destination: intermediate,
                    operand,
                } = term.node()
                    && original.carrier_bytes() == 4
                    && source.carrier_bytes() == 4
                    && destination.carrier_bytes() == 4
                    && *intermediate == source
                    && destination.format().bits() <= intermediate.format().bits()
                    && !(preserve_sign_pairs
                        && *original == destination
                        && crate::kernel::is_sign_cast32(*original, *intermediate))
                {
                    source = *original;
                    term = operand.clone();
                    continue;
                }
                break Self::checking_cast_node(
                    term,
                    source,
                    destination,
                    MachineCastSpelling::Generic,
                );
            };
            for key in path {
                cache.insert(key, result.clone());
            }
            result
        })
    }

    fn checking_cast_node(
        operand: Self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        encoding: MachineCastSpelling,
    ) -> Self {
        Self::machine_cast_shared(
            encoding,
            source,
            destination,
            operand.with_machine_observation_type(source),
        )
    }

    /// The low-word constructor's root arithmetic policy, without exporting
    /// either child. This is used by checking, never Surface lowering.
    pub(crate) fn checking_low_word(&self) -> Self {
        assert!(self.is_shared_machine_operand());
        use KernelMachineLiteral as L;
        use MachineIntegerType as Ty;
        let root = |value: &Self| match value.node() {
            KernelTermNode::MachineLiteral(L::Int64(bits)) => Self::int32_literal(*bits as u32),
            KernelTermNode::MachineLiteral(L::UInt64(bits)) => Self::int32_literal(*bits as u32),
            KernelTermNode::MachineCast {
                encoding:
                    MachineCastSpelling::Int64From32
                    | MachineCastSpelling::UInt64From32
                    | MachineCastSpelling::Int64FromUInt32
                    | MachineCastSpelling::UInt64FromInt32,
                operand,
                ..
            } => operand.with_machine_observation_type(Ty::Int32),
            _ => Self::checking_cast_node(
                value.clone(),
                Ty::UInt64,
                Ty::UInt32,
                MachineCastSpelling::UInt32From64,
            )
            .with_machine_observation_type(Ty::Int32),
        };
        // Peel every `± literal` of the trailing chain, not only the root's:
        // the result must be a fixed point, since lowering its raised form
        // runs this constructor again on the cast's operand.
        let mut operand = self;
        let mut peeled = TrailingLiterals::default();
        while let KernelTermNode::MachineBinary {
            format: Ty::UInt64,
            operator: op @ (MachineBinaryOp::Add | MachineBinaryOp::Subtract),
            arguments: [a, b],
        } = operand.node()
        {
            let (piece, rest) = match (a.node(), b.node()) {
                (_, KernelTermNode::MachineLiteral(L::UInt64(bits))) => {
                    (TrailingLiteral::Right(*op, *bits as u32), a)
                }
                (KernelTermNode::MachineLiteral(L::UInt64(bits)), _)
                    if *op == MachineBinaryOp::Add =>
                {
                    (TrailingLiteral::Left(*bits as u32), b)
                }
                _ => break,
            };
            peeled.push(piece);
            operand = rest;
        }
        let (operator, a, b) = match peeled.single() {
            Some(TrailingLiteral::Right(op, low)) => (op, root(operand), Self::int32_literal(low)),
            Some(TrailingLiteral::Left(low)) => (
                MachineBinaryOp::Add,
                Self::int32_literal(low),
                root(operand),
            ),
            None if peeled.count == 0 => return root(self),
            None => (
                MachineBinaryOp::Add,
                root(operand),
                Self::int32_literal(peeled.offset),
            ),
        };
        let bits = |value: &Self| match value.node() {
            KernelTermNode::MachineLiteral(L::Word32(bits) | L::UInt32(bits)) => Some(*bits),
            _ => None,
        };
        if let (Some(a), Some(b)) = (bits(&a), bits(&b)) {
            return Self::int32_literal(if operator == MachineBinaryOp::Add {
                a.wrapping_add(b)
            } else {
                a.wrapping_sub(b)
            });
        }
        if bits(&b) == Some(0) {
            return a;
        }
        if operator == MachineBinaryOp::Add && bits(&a) == Some(0) {
            return b;
        }
        Self::intern(
            KernelType::Program(Ty::Int32.program_type()),
            KernelTermNode::MachineBinary {
                format: Ty::Int32,
                operator,
                arguments: [a, b],
            },
        )
    }

    pub(crate) fn checking_legacy_machine_conversion(
        &self,
        source: MachineIntegerType,
        destination: MachineIntegerType,
    ) -> Self {
        use crate::kernel::machine_integer::conversion::{
            ConversionLowering as C, ConversionPolicy, convert_value, lower,
        };
        use MachineCastSpelling as E;
        assert!(self.is_shared_machine_operand());
        if let KernelTermNode::MachineLiteral(literal) = self.node() {
            if let Some(result) = literal.converted_term(source, destination) {
                return result;
            }
            // A literal can be observed through a different carrier. Lower
            // those conversions with the existing wrapper normalization.
            let value = convert_value(
                source
                    .value_from_term(self.retained_machine_leaf().expect("literal"))
                    .expect("supported legacy literal carrier"),
                destination,
            )
            .expect("integer conversion");
            return KernelTermImport::default().argument(&PureFunctionArgument::Value(value));
        }
        let value = match lower(source, destination, ConversionPolicy::Modular).lowering {
            C::Identity => self.clone(),
            C::Cast | C::SignCast => self.checking_machine_cast(source, destination),
            C::LowWord => self.checking_low_word(),
            C::Reinterpret64 if destination.format().is_signed() => self.clone(),
            C::Reinterpret64 => match self.node() {
                KernelTermNode::MachineCast {
                    encoding: E::Generic,
                    source: MachineIntegerType::UInt64,
                    destination: MachineIntegerType::Int64,
                    operand,
                } => operand.clone(),
                KernelTermNode::MachineCast {
                    encoding: E::UInt64FromInt64,
                    ..
                } => self.clone(),
                _ => {
                    Self::checking_cast_node(self.clone(), source, destination, E::UInt64FromInt64)
                }
            },
            C::Extend64 => {
                let encoding = match (
                    source.format().is_signed(),
                    destination.format().is_signed(),
                ) {
                    (true, true) => E::Int64From32,
                    (false, true) => E::Int64FromUInt32,
                    (true, false) => E::UInt64FromInt32,
                    (false, false) => E::UInt64From32,
                };
                if matches!(self.node(), KernelTermNode::MachineCast {encoding: actual, ..} if *actual == encoding)
                {
                    self.clone()
                } else {
                    Self::checking_cast_node(self.clone(), source, destination, encoding)
                }
            }
        };
        if let Some(word) = value.retained_machine_leaf()
            && matches!(value.node(), KernelTermNode::MachineLiteral(_))
        {
            return KernelTermImport::default().machine(
                destination,
                &word.in_format32(destination).in_narrow_format(destination),
            );
        }
        value.with_machine_observation_type(destination)
    }
}

#[cfg(test)]
mod call_tests {
    include!("machine_call_tests.rs");
}
