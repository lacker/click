use super::diagnostics::{
    NullLiteralSourceScope, aligned_sugar, describe_code_region_ref, describe_contract_expression,
    describe_contract_segment, describe_program_expression, describe_program_point_ref,
    describe_program_point_selector, describe_resource_subject, object_at_address,
    program_point_aligned_sugar,
};
use super::*;

thread_local! {
    static CONTRACT_VALUE_PARAMETERS: std::cell::RefCell<Option<std::sync::Arc<ContractValueParameters>>> =
        const { std::cell::RefCell::new(None) };
}

use super::proof::program_termination::TerminationSourceNames;

struct TerminationSpelling {
    names: std::sync::Arc<TerminationSourceNames>,
    missing: Option<String>,
}

thread_local! {
    static TERMINATION_SPELLING: std::cell::RefCell<Option<TerminationSpelling>> =
        const { std::cell::RefCell::new(None) };
}

fn termination_function_source(function: &str) -> String {
    TERMINATION_SPELLING.with(|slot| {
        let mut slot = slot.borrow_mut();
        if let Some(spelling) = slot.as_mut() {
            match spelling.names.spelling(function) {
                Ok(Some(written)) => return written.to_owned(),
                Ok(None) => {}
                Err(path) => {
                    spelling.missing.get_or_insert(path);
                }
            }
        }
        format!("{function:?}")
    })
}

pub(super) fn format_termination_certificate(
    certificate: &ProofCertificate,
    names: std::sync::Arc<TerminationSourceNames>,
) -> Result<String, ClickError> {
    struct Restore(Option<TerminationSpelling>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TERMINATION_SPELLING.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _restore = Restore(TERMINATION_SPELLING.with(|slot| {
        slot.replace(Some(TerminationSpelling {
            names,
            missing: None,
        }))
    }));
    let output = format_proof_certificate(certificate);
    if let Some(path) = TERMINATION_SPELLING.with(|slot| {
        slot.borrow_mut()
            .as_mut()
            .and_then(|spelling| spelling.missing.take())
    }) {
        return Err(ClickError::new(format!(
            "cannot expand termination for `{path}` without a unique C++ declaration signature. Refresh older captures with `click capture`"
        )));
    }
    Ok(output)
}

pub(super) const CLOSE_CALL: &str = "close();";

/// The contract declaration names available while writing a checked proof.
pub(super) struct ContractValueParameterScope(Option<std::sync::Arc<ContractValueParameters>>);

impl ContractValueParameterScope {
    pub(super) fn enter(parameters: &std::sync::Arc<ContractValueParameters>) -> Self {
        Self(CONTRACT_VALUE_PARAMETERS.with(|slot| slot.replace(Some(parameters.clone()))))
    }

    pub(super) fn for_file(file: &ClickFile) -> Option<Self> {
        contract_value_parameter_names(file.contract_definitions())
            .as_ref()
            .map(Self::enter)
    }
}

/// The contract value-parameter names in force, kept with a failure so its
/// lazily rendered report spells contract facts as written.
pub(super) fn contract_value_parameters_in_scope() -> Option<std::sync::Arc<ContractValueParameters>>
{
    CONTRACT_VALUE_PARAMETERS.with(|slot| slot.borrow().clone())
}

/// The value parameters of the named contract `name` in force, if any.
pub(super) fn contract_value_parameters_of(name: &str) -> Option<Vec<String>> {
    CONTRACT_VALUE_PARAMETERS.with(|slot| slot.borrow().as_ref()?.get(name).cloned())
}

impl Drop for ContractValueParameterScope {
    fn drop(&mut self) {
        CONTRACT_VALUE_PARAMETERS.with(|slot| slot.replace(self.0.take()));
    }
}

fn source_contract_application(name: &str, arguments: &[SyntaxTerm]) -> Option<String> {
    CONTRACT_VALUE_PARAMETERS.with(|slot| {
        let scope = slot.borrow();
        let parameters = scope.as_ref()?.get(name)?;
        let (function, values) = arguments.split_first()?;
        if values.len() != parameters.len() {
            return None;
        }
        let bindings = parameters
            .iter()
            .zip(values)
            .map(|(parameter, value)| {
                format!("{parameter}: {}", describe_contract_expression(value))
            })
            .collect::<Vec<_>>()
            .join(", ");
        let function = describe_contract_expression(function);
        Some(format!("{name}({function}, {{ {bindings} }})"))
    })
}

/// Diagnostic spelling for a kernel conjunction without complete Surface labels.
pub(super) const UNRAISED_CONJUNCT: &str = "<unraised conjunct>";

/// Click source that parses back. The caller supplies the spelling.
pub(in crate::surface) fn source_click_proposition(proposition: &SyntaxProposition) -> String {
    with_lexical_binder_names(|| identity_click_proposition(proposition))
}

/// Internal comparison spelling that preserves generated binder identities.
pub(in crate::surface) fn identity_click_proposition(proposition: &SyntaxProposition) -> String {
    let _null_literals = NullLiteralSourceScope::enter();
    print_proposition(proposition, PropositionSpelling::Source)
}

// The checker retains equality evidence internally. The Surface operation
// states its directed endpoints separately, preserving the same source type
// barriers as an equality comparison.
fn source_rewrite_arguments(equality: &SyntaxProposition) -> String {
    fn operands(equality: &SyntaxProposition, positive: bool) -> (String, String) {
        match equality {
            SyntaxProposition::Comparison {
                left,
                operator,
                right,
            } if (*operator == ComparisonOperator::Equal && positive)
                || (*operator == ComparisonOperator::NotEqual && !positive) =>
            {
                (
                    comparison_operand(left, right, PropositionSpelling::Source),
                    comparison_operand(right, left, PropositionSpelling::Source),
                )
            }
            SyntaxProposition::At {
                selector,
                proposition,
            } => {
                let (left, right) = operands(proposition, positive);
                let selector = describe_program_point_selector(selector);
                (
                    format!("at({selector}, {left})"),
                    format!("at({selector}, {right})"),
                )
            }
            SyntaxProposition::Not(inner) => operands(inner, !positive),
            _ => unreachable!("a checked rewrite must carry equality evidence"),
        }
    }
    let (left, right) = operands(equality, true);
    format!("{left}, {right}")
}

// Preserve retains its exact separation evidence internally. Its public
// arguments select the kept resource and the transition independently.
fn source_preserve_arguments(separation: &SyntaxProposition) -> String {
    fn operands(separation: &SyntaxProposition) -> (String, String) {
        match separation {
            SyntaxProposition::Separate { left, right } => {
                let (region, resource) = match (left, right) {
                    (ResourceSubject::Footprint(region), resource)
                    | (resource, ResourceSubject::Footprint(region)) => (region, resource),
                    _ => unreachable!("a checked preserve must cite a region footprint"),
                };
                (
                    describe_resource_subject(resource),
                    describe_code_region_ref(region),
                )
            }
            SyntaxProposition::At {
                selector,
                proposition,
            } => {
                let (resource, region) = operands(proposition);
                (
                    format!(
                        "at({}, {resource})",
                        describe_program_point_selector(selector)
                    ),
                    region,
                )
            }
            _ => unreachable!("a checked preserve must carry separation evidence"),
        }
    }
    let (resource, region) = operands(separation);
    format!("{resource}, {region}")
}

/// A proposition spelled for a refusal a person reads. It may print a term
/// as what it means, such as an unsigned order, in a form that is not Click
/// source, so it never reaches generated source.
pub(in crate::surface) fn refusal_click_proposition(proposition: &SyntaxProposition) -> String {
    print_proposition(proposition, PropositionSpelling::Refusal)
}

// Diagnostic quotations retain the declaration's spelling; certificate-only
// type barriers must not change messages about an authored proposition.
pub(in crate::surface) fn authored_click_proposition(proposition: &SyntaxProposition) -> String {
    print_proposition(proposition, PropositionSpelling::Authored)
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum PropositionSpelling {
    Source,
    Authored,
    Diagnostic,
    Refusal,
}

// Population counts are int32 values. An unobserved machine comparison
// must keep that type when reparsed: Integer specification arithmetic
// otherwise promotes a comparison containing `count(...)`.
fn comparison_operand(
    expression: &SyntaxTerm,
    other: &SyntaxTerm,
    mode: PropositionSpelling,
) -> String {
    // A pointer comparison supplies the type of the null pointer constant.
    // The diagnostic spelling `NULL` requires a C macro that Click source
    // cannot assume.
    if mode == PropositionSpelling::Source
        && let Some(pointer) = expression.pointer_literal()
        && pointer.is_null()
    {
        return "0".into();
    }
    fn typed_count_reference(expression: &SyntaxTerm) -> Option<String> {
        match expression {
            SyntaxTerm::ResourceCount(_) => Some(format!(
                "({})",
                crate::surface::diagnostics::click_cast(
                    &describe_contract_expression(expression),
                    "int32"
                )
            )),
            SyntaxTerm::Old(inner) => Some(format!("old({})", typed_count_reference(inner)?)),
            SyntaxTerm::At {
                selector,
                expression,
            } => Some(format!(
                "at({}, {})",
                describe_program_point_selector(selector),
                typed_count_reference(expression)?,
            )),
            _ => None,
        }
    }
    if mode == PropositionSpelling::Source
        && let Some(rendered) = typed_count_reference(expression)
    {
        return rendered;
    }
    // Generated machine arithmetic must retain its type when reparsed as
    // specification syntax, including arithmetic outside a state.
    if mode == PropositionSpelling::Source
        && let Some(machine_type) = machine_arithmetic(expression, integer_comparison_type(other))
    {
        return crate::surface::diagnostics::click_cast(
            &describe_contract_expression(expression),
            machine_type,
        );
    }
    describe_contract_expression(expression)
}

/// The integer type a comparison operand fixes for the comparison: a typed
/// machine constant, or arithmetic the barrier below already types. An
/// `int32` zero is not one, since it also spells the null pointer. A
/// comparison with such an operand compares integer words, so its other
/// operand's `+` or `-` is word arithmetic, never pointer arithmetic.
fn integer_comparison_type(other: &SyntaxTerm) -> Option<&'static str> {
    let mut inner = other;
    while let SyntaxTerm::Old(next)
    | SyntaxTerm::At {
        expression: next, ..
    } = inner
    {
        inner = next;
    }
    match inner {
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
            match value.program_type() {
                ProgramType::UInt32 => Some("uint32"),
                ProgramType::Int64 => Some("int64"),
                ProgramType::UInt64 => Some("uint64"),
                ProgramType::Int32
                    if value
                        .int32_word()?
                        .written_input_view()
                        .written_word32()
                        .is_some_and(|n| n != 0) =>
                {
                    Some("int32")
                }
                _ => None,
            }
        }
        _ => machine_arithmetic(other, None),
    }
}

/// Preserve the existing machine-arithmetic type barrier both at states
/// and in current-state comparison operands. Mathematical Integer operands
/// do not receive a machine cast. `comparison` is the integer type the
/// comparison's other operand fixes, if it fixes one: then a current-state
/// `+` or `-` is word arithmetic too, and receives the barrier, since the
/// parser reads a comparison operand that does arithmetic as an Integer.
fn machine_arithmetic(
    expression: &SyntaxTerm,
    comparison: Option<&'static str>,
) -> Option<&'static str> {
    let mut inner = expression;
    let mut retained_state = false;
    while let SyntaxTerm::Old(next)
    | SyntaxTerm::At {
        expression: next, ..
    } = inner
    {
        retained_state = true;
        inner = next;
    }
    // A negative literal prints with a unary minus. Specification parsing
    // reads that as Integer arithmetic, so retain its machine type explicitly.
    if matches!(inner.machine_word(crate::kernel::MachineIntegerType::Int64).and_then(|word| word.written_literal_bits()), Some((crate::kernel::MachineIntegerType::Int64, bits)) if crate::kernel::constant_i64(bits) < 0)
    {
        return Some("int64");
    }
    // Surface addition/subtraction may be pointer arithmetic. A typed
    // literal nested inside it does not determine the result type, even
    // under a state selector: `at(point, p + 1u64)` can be a pointer.
    // Generated C arithmetic still receives the machine barrier below.
    if comparison.is_none() && matches!(inner, SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..)) {
        return None;
    }
    fn c_arithmetic(expression: &ProgramExpression) -> bool {
        matches!(
            expression,
            ProgramExpression::Add(..)
                | ProgramExpression::Subtract(..)
                | ProgramExpression::Multiply(..)
                | ProgramExpression::Divide(..)
                | ProgramExpression::Remainder(..)
                | ProgramExpression::ShiftLeft(..)
                | ProgramExpression::RustShiftLeft(..)
                | ProgramExpression::ShiftRight(..)
                | ProgramExpression::RustShiftRight(..)
                | ProgramExpression::BitwiseAnd(..)
                | ProgramExpression::BitwiseOr(..)
                | ProgramExpression::BitwiseXor(..)
                | ProgramExpression::BitwiseNot(..)
        )
    }
    // The operation's operands, read under the same state.
    let mut machine = false;
    let mut interface_types = Vec::new();
    let mut contract_pending = vec![inner];
    let mut c_pending = Vec::new();
    let mut top = true;
    let mut opaque = false;
    while let Some(expression) = contract_pending.pop() {
        match expression {
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right)
            | SyntaxTerm::Divide(left, right)
            | SyntaxTerm::Remainder(left, right)
            | SyntaxTerm::ShiftLeft(left, right)
            | SyntaxTerm::RustShiftLeft(left, right)
            | SyntaxTerm::ShiftRight(left, right)
            | SyntaxTerm::RustShiftRight(left, right)
            | SyntaxTerm::BitwiseAnd(left, right)
            | SyntaxTerm::BitwiseOr(left, right)
            | SyntaxTerm::BitwiseXor(left, right) => {
                contract_pending.push(left);
                contract_pending.push(right);
            }
            SyntaxTerm::Negate(operand) | SyntaxTerm::BitwiseNot(operand) => {
                contract_pending.push(operand)
            }
            SyntaxTerm::IntegerLiteral(_) => return None,
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) if !top => {
                machine = true;
                interface_types.push(value.clone());
            }
            SyntaxTerm::ProgramExpression(fragment) => {
                if top && !c_arithmetic(fragment) {
                    return None;
                }
                machine |= top;
                c_pending.push(fragment);
            }
            _ if top => return None,
            _ => opaque = true,
        }
        top = false;
    }
    // Arithmetic over C operands alone, in a comparison of integer words,
    // is word arithmetic even with no typed operand of its own.
    if !machine && (comparison.is_none() || opaque || c_pending.is_empty()) {
        return None;
    }
    while let Some(expression) = c_pending.pop() {
        match expression {
            ProgramExpression::Value(value) => interface_types.push(value.clone()),
            ProgramExpression::Add(left, right)
            | ProgramExpression::Subtract(left, right)
            | ProgramExpression::Multiply(left, right)
            | ProgramExpression::Divide(left, right)
            | ProgramExpression::Remainder(left, right)
            | ProgramExpression::ShiftLeft(left, right)
            | ProgramExpression::RustShiftLeft(left, right)
            | ProgramExpression::ShiftRight(left, right)
            | ProgramExpression::RustShiftRight(left, right)
            | ProgramExpression::BitwiseAnd(left, right)
            | ProgramExpression::BitwiseOr(left, right)
            | ProgramExpression::BitwiseXor(left, right) => {
                c_pending.push(left);
                c_pending.push(right);
            }
            ProgramExpression::BitwiseNot(operand) => c_pending.push(operand),
            _ => {}
        }
    }
    // Current-state expressions without typed operands need their type
    // retained by the producer; do not infer it from variable spellings.
    if !retained_state && interface_types.is_empty() {
        return comparison;
    }
    let mut machine_type = "int32";
    for value in interface_types {
        machine_type = match value.program_type() {
            ProgramType::Int32 => continue,
            ProgramType::UInt32 => "uint32",
            ProgramType::Int64 => "int64",
            ProgramType::UInt64 => "uint64",
            _ => return None,
        };
    }
    Some(machine_type)
}

/// `value` cast to its direct part `direct_part`, `(b as *mut u32)`: a
/// cast of a value read in another state is written inside that state,
/// `old(b as *mut u32)`, as the parser reads a cast.
fn direct_part_operand(value: &SyntaxTerm, direct_part: &str) -> String {
    match value {
        SyntaxTerm::Old(inner) => format!(
            "old({} as {direct_part})",
            describe_contract_expression(inner)
        ),
        SyntaxTerm::At {
            selector,
            expression,
        } => format!(
            "at({}, {} as {direct_part})",
            describe_program_point_selector(selector),
            describe_contract_expression(expression)
        ),
        _ => format!("({} as {direct_part})", describe_contract_expression(value)),
    }
}

/// The two values `proposition` states equal, when it is the conjunction
/// the parser reads `left == right` as for two values whose type owns a cell
/// through itself: their direct parts' comparison and their cells'
/// equality, each cell read in its value's state. `left == right` lowers to
/// the same conjunction and is printed for it.
fn value_equality(proposition: &SyntaxProposition) -> Option<(&SyntaxTerm, &SyntaxTerm)> {
    let SyntaxProposition::And(direct, cells) = proposition else {
        return None;
    };
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = direct.as_ref()
    else {
        return None;
    };
    if !super::diagnostics::compares_owned_cells(left, right) {
        return None;
    }
    let (cell_left, cell_right) = match cells.as_ref() {
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } => (left, right),
        nested => value_equality(nested)?,
    };
    let cell = |value: &SyntaxTerm| match value {
        SyntaxTerm::Old(inner) => format!("old(*{})", describe_contract_expression(inner)),
        SyntaxTerm::At {
            selector,
            expression,
        } => format!(
            "at({}, *{})",
            describe_program_point_selector(selector),
            describe_contract_expression(expression)
        ),
        _ if crate::surface::parser::names_parameter(value) => {
            format!("old(*{})", describe_contract_expression(value))
        }
        _ => format!("*{}", describe_contract_expression(value)),
    };
    (describe_contract_expression(cell_left) == cell(left)
        && describe_contract_expression(cell_right) == cell(right))
    .then_some((left, right))
}

pub(super) fn print_proposition(
    proposition: &SyntaxProposition,
    mode: PropositionSpelling,
) -> String {
    if let Some((pointer, alignment)) = aligned_sugar(proposition) {
        return format!(
            "aligned({}, {alignment})",
            describe_program_expression(pointer)
        );
    }
    if let Some((selector, pointer, alignment)) = program_point_aligned_sugar(proposition) {
        return format!(
            "at({}, aligned({}, {alignment}))",
            describe_program_point_selector(selector),
            describe_program_expression(pointer)
        );
    }
    match proposition {
        SyntaxProposition::Value(expression) => describe_contract_expression(expression),
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => {
            // Two values whose type owns a cell through itself, compared
            // by their direct parts alone: `left` is cast to that part, so
            // the comparison reads back as itself.
            let left_operand = match matches!(
                operator,
                ComparisonOperator::Equal | ComparisonOperator::NotEqual
            )
            .then(|| super::diagnostics::direct_part_cast(left, right))
            .flatten()
            {
                Some(direct_part) => direct_part_operand(left, &direct_part),
                None => comparison_operand(left, right, mode),
            };
            format!(
                "{left_operand} {operator} {}",
                comparison_operand(right, left, mode)
            )
        }
        SyntaxProposition::FloatClassification {
            expression,
            classification,
        } => format!(
            "{}({})",
            match classification {
                syntax::CFloatClassification::Finite => "isfinite",
                syntax::CFloatClassification::Infinite => "isinf",
                syntax::CFloatClassification::Zero => "iszero",
                syntax::CFloatClassification::Subnormal => "issubnormal",
                syntax::CFloatClassification::Nan => "isnan",
            },
            describe_contract_expression(expression)
        ),
        SyntaxProposition::Separate { left, right } => format!(
            "separate({}, {})",
            describe_resource_subject(left),
            describe_resource_subject(right)
        ),
        SyntaxProposition::Contains { parent, child } => format!(
            "contains({}, {})",
            describe_resource_subject(parent),
            describe_resource_subject(child)
        ),
        SyntaxProposition::ResourceViewable { resource } => {
            format!("viewable({})", describe_resource_subject(resource))
        }
        SyntaxProposition::Loadable { segment } => {
            format!("viewable({})", describe_contract_segment(segment))
        }
        SyntaxProposition::IsA { class, pointer } => format!(
            "is_a<{}>({})",
            crate::kernel::object_class_spelling(class),
            describe_contract_expression(pointer)
        ),
        SyntaxProposition::Defined { expression } => {
            // Keep the indexed read when its base is an object address.
            // A bare local can lower to a held value and lose the typed
            // read-definedness fact that this proposition establishes.
            let indexed = match expression {
                SyntaxTerm::Index(base, index) => Some((
                    describe_contract_expression(base),
                    describe_contract_expression(index),
                )),
                SyntaxTerm::ProgramExpression(ProgramExpression::Index(base, index)) => Some((
                    describe_program_expression(base),
                    describe_program_expression(index),
                )),
                _ => None,
            };
            if let Some((base, index)) = indexed
                && index == "0"
                && object_at_address(&base).is_some()
            {
                return format!("defined(({base})[0])");
            }
            format!("defined({})", describe_contract_expression(expression))
        }
        SyntaxProposition::At {
            selector,
            proposition,
        } => format!(
            "at({}, {})",
            describe_program_point_selector(selector),
            print_proposition(proposition, mode)
        ),
        // Connectives print as the sidecar writes them, with only the
        // parentheses Click's precedence needs (`docs/reference/language/
        // grammar.md`): `implies` binds loosest and to the right, then `or`,
        // `and`, and prefix `not`.
        SyntaxProposition::And(..) if let Some((left, right)) = value_equality(proposition) => {
            format!(
                "{} == {}",
                comparison_operand(left, right, mode),
                comparison_operand(right, left, mode)
            )
        }
        SyntaxProposition::Not(inner) if let Some((left, right)) = value_equality(inner) => {
            format!(
                "{} != {}",
                comparison_operand(left, right, mode),
                comparison_operand(right, left, mode)
            )
        }
        SyntaxProposition::And(left, right) => format!(
            "{} and {}",
            proposition_operand(left, CONNECTIVE_AND, mode),
            proposition_operand(right, CONNECTIVE_NOT, mode)
        ),
        SyntaxProposition::Or(left, right) => format!(
            "{} or {}",
            proposition_operand(left, CONNECTIVE_OR, mode),
            proposition_operand(right, CONNECTIVE_AND, mode)
        ),
        SyntaxProposition::Not(proposition) => {
            format!(
                "not {}",
                proposition_operand(proposition, CONNECTIVE_NOT, mode)
            )
        }
        SyntaxProposition::Implies(left, right) => format!(
            "{} implies {}",
            proposition_operand(left, CONNECTIVE_OR, mode),
            proposition_operand(right, CONNECTIVE_IMPLIES, mode)
        ),
        SyntaxProposition::ForAll {
            click_type,
            name,
            body,
            ..
        } => format!(
            "forall ({name}: {}) {{ {} }}",
            validation::describe_click_type(click_type),
            print_proposition(body, mode)
        ),
        SyntaxProposition::Exists {
            click_type,
            name,
            body,
            ..
        } => format!(
            "exists ({name}: {}) {{ {} }}",
            validation::describe_click_type(click_type),
            print_proposition(body, mode)
        ),
        SyntaxProposition::RangeAll { start, end, .. }
        | SyntaxProposition::RangeAny { start, end, .. }
            if let Some(predicate) = lambdas::range_predicate(proposition) =>
        {
            let method = if matches!(proposition, SyntaxProposition::RangeAll { .. }) {
                "all"
            } else {
                "any"
            };
            format!(
                "({}..{}).{method}({})",
                describe_contract_expression(start),
                describe_contract_expression(end),
                describe_contract_expression(predicate)
            )
        }
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            body,
            ..
        } => {
            let body = print_proposition(body, mode);
            let (start, end) = (
                describe_contract_expression(start),
                describe_contract_expression(end),
            );
            if matches!(
                mode,
                PropositionSpelling::Source | PropositionSpelling::Authored
            ) {
                format!("({start}..{end}).all(|{item}| {{ {body} }})")
            } else {
                format!("({start}..{end}).all({item} => {body})")
            }
        }
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            body,
            ..
        } => {
            let body = print_proposition(body, mode);
            let (start, end) = (
                describe_contract_expression(start),
                describe_contract_expression(end),
            );
            if matches!(
                mode,
                PropositionSpelling::Source | PropositionSpelling::Authored
            ) {
                format!("({start}..{end}).any(|{item}| {{ {body} }})")
            } else {
                format!("({start}..{end}).any({item} => {body})")
            }
        }
        SyntaxProposition::PredicateCall { name, arguments }
            if crate::kernel::TerminationAtomKind::from_spelling(name).is_some() =>
        {
            let arguments = arguments
                .iter()
                .map(|argument| {
                    let SyntaxTerm::Binding(name) = argument else {
                        unreachable!("termination labels are quoted names")
                    };
                    termination_function_source(name)
                })
                .collect::<Vec<_>>()
                .join(", ");
            format!("{name}({arguments})")
        }
        SyntaxProposition::PredicateCall { name, arguments } => {
            if mode == PropositionSpelling::Source
                && let Some(application) = source_contract_application(name, arguments)
            {
                return application;
            }
            format!(
                "{name}({})",
                arguments
                    .iter()
                    .map(describe_contract_expression)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
    }
}

const CONNECTIVE_IMPLIES: u8 = 1;
const CONNECTIVE_OR: u8 = 2;
const CONNECTIVE_AND: u8 = 3;
const CONNECTIVE_NOT: u8 = 4;

/// A proposition as an operand of a connective that needs at least
/// `minimum` precedence there, parenthesized when it binds more loosely.
fn proposition_operand(
    proposition: &SyntaxProposition,
    minimum: u8,
    mode: PropositionSpelling,
) -> String {
    let precedence = match proposition {
        SyntaxProposition::Implies(..) => CONNECTIVE_IMPLIES,
        SyntaxProposition::Or(..) => CONNECTIVE_OR,
        SyntaxProposition::And(..) => CONNECTIVE_AND,
        SyntaxProposition::Not(..) => CONNECTIVE_NOT,
        _ => u8::MAX,
    };
    let text = print_proposition(proposition, mode);
    if precedence < minimum {
        format!("({text})")
    } else {
        text
    }
}

pub fn format_proof_tactics(tactics: &[ProofTactic]) -> Result<String, CertificateError> {
    let certificate = ProofCertificate::from_proof_tactics(tactics)?;
    Ok(format_proof_certificate(&certificate))
}

#[derive(Default)]
struct CertificateBinderNames {
    reserved: BTreeSet<String>,
    names: BTreeMap<crate::kernel::GeneratedBinderId, std::rc::Rc<str>>,
    next: usize,
}

impl CertificateBinderNames {
    fn reserve_source(&mut self, source: &str) {
        for word in source.split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '_') {
            if word.starts_with(|ch: char| ch.is_ascii_alphabetic() || ch == '_') {
                self.reserved.insert(word.to_owned());
            }
        }
    }

    fn assign(&mut self, id: crate::kernel::GeneratedBinderId) {
        if self.names.contains_key(&id) {
            return;
        }
        loop {
            self.next += 1;
            let candidate = if self.next == 1 {
                "x".to_string()
            } else {
                format!("x{}", self.next)
            };
            if self.reserved.insert(candidate.clone()) {
                self.names.insert(id, candidate.into());
                return;
            }
        }
    }
}

type SharedCertificateBinderNames = std::rc::Rc<std::cell::RefCell<CertificateBinderNames>>;

thread_local! {
    static CERTIFICATE_BINDER_NAMES: std::cell::RefCell<Option<SharedCertificateBinderNames>> =
        const { std::cell::RefCell::new(None) };
}

/// Share spellings between edits of one source and reserve surrounding
/// specification names and the program names its parser protects.
pub(super) struct CertificateBinderScope(Option<SharedCertificateBinderNames>);

impl CertificateBinderScope {
    pub(super) fn enter<'a>(
        source: &str,
        blocks: impl IntoIterator<Item = &'a FunctionBlock>,
    ) -> Self {
        let mut names = CertificateBinderNames::default();
        names.reserve_source(source);
        for block in blocks {
            names
                .reserved
                .extend(block.program_object_names.iter().cloned());
            names.reserved.extend(
                block
                    .signature()
                    .parameters()
                    .iter()
                    .map(|parameter| parameter.name().to_owned()),
            );
        }
        Self(
            CERTIFICATE_BINDER_NAMES
                .with(|slot| slot.replace(Some(std::rc::Rc::new(std::cell::RefCell::new(names))))),
        )
    }
}

impl Drop for CertificateBinderScope {
    fn drop(&mut self) {
        CERTIFICATE_BINDER_NAMES.with(|slot| slot.replace(self.0.take()));
    }
}

fn with_lexical_binder_names(render: impl Fn() -> String) -> String {
    use crate::kernel::GeneratedBinderSpellingScope;
    if GeneratedBinderSpellingScope::is_active() {
        return render();
    }
    let encountered = std::rc::Rc::new(std::cell::RefCell::new((BTreeSet::new(), Vec::new())));
    let observed = encountered.clone();
    let draft = {
        let _spelling = GeneratedBinderSpellingScope::enter(move |id| {
            let mut observed = observed.borrow_mut();
            if observed.0.insert(id) {
                observed.1.push(id);
            }
            None
        });
        render()
    };
    let encountered = encountered.borrow();
    if encountered.1.is_empty() {
        return draft;
    }
    let names = CERTIFICATE_BINDER_NAMES
        .with(|slot| slot.borrow().clone())
        .unwrap_or_default();
    {
        let mut names = names.borrow_mut();
        names.reserve_source(&draft);
        for &id in &encountered.1 {
            names.assign(id);
        }
    }
    let _spelling =
        GeneratedBinderSpellingScope::enter(move |id| names.borrow().names.get(&id).cloned());
    render()
}

pub(super) fn format_partial_tactic_sequence(tactics: &[ProofTactic]) -> String {
    with_lexical_binder_names(|| {
        let _null_literals = NullLiteralSourceScope::enter();
        let mut output = String::new();
        write_tactics(&mut output, tactics, 0);
        output.pop();
        output
    })
}

pub fn format_proof_certificate(certificate: &ProofCertificate) -> String {
    format_proof_block(&certificate.to_proof_tactics())
}

/// A whole proof block holding `tactics`, as [`format_proof_certificate`]
/// writes a certificate's.
pub(in crate::surface) fn format_proof_block(tactics: &[ProofTactic]) -> String {
    with_lexical_binder_names(|| {
        let _null_literals = NullLiteralSourceScope::enter();
        let mut output = String::from("by {\n");
        write_tactics(&mut output, tactics, 1);
        output.push('}');
        output
    })
}

/// The assertions of a join's `ensuring` block, one per line.
fn write_join_interface(output: &mut String, assertions: &[ProofAssertion], indent: usize) {
    let prefix = "    ".repeat(indent);
    for assertion in assertions {
        let text = match assertion {
            ProofAssertion::Fact(fact) => format!("fact {};", source_click_proposition(fact)),
            ProofAssertion::Resource(resource) => format!(
                "{} {};",
                match resource_access(resource) {
                    ResourceAccessMode::Own => "owns",
                    ResourceAccessMode::View => "views",
                },
                format_resource_target(resource)
            ),
        };
        line(output, &prefix, &text);
    }
}

fn write_tactics(output: &mut String, tactics: &[ProofTactic], indent: usize) {
    for (index, tactic) in tactics.iter().enumerate() {
        write_tactic(output, tactic, indent, index + 1 < tactics.len());
    }
}

fn write_tactic(output: &mut String, tactic: &ProofTactic, indent: usize, followed: bool) {
    let prefix = "    ".repeat(indent);
    match tactic {
        // A synthetic tactic was never written; it prints as what it wraps.
        ProofTactic::Synthetic(inner) => write_tactic(output, inner, indent, followed),
        ProofTactic::PointLet { name, point } => line(
            output,
            &prefix,
            &format!("let {name} = {};", describe_program_point_ref(point)),
        ),
        ProofTactic::Sorry => line(output, &prefix, "sorry();"),
        ProofTactic::Step
        | ProofTactic::StepContract(_)
        | ProofTactic::StepBind(_)
        | ProofTactic::StepCall(_) => {
            line(output, &prefix, &format!("{};", step_head_spelling(tactic)))
        }
        ProofTactic::StepProved { step, proof } => {
            let (head, record) = if matches!(
                step.as_ref(),
                ProofTactic::FoldResource(_)
                    | ProofTactic::CreateResource(_)
                    | ProofTactic::UserTactic(_)
            ) {
                let mut written = String::new();
                write_tactic(&mut written, step, 0, false);
                let written = written.trim_end();
                // The standalone fold's own suffix is a line comment. Put
                // the proof opener before it, so the comment cannot swallow
                // `by {` or the opening brace of `requires` entries.
                match written.rsplit_once("; // record ") {
                    Some((head, record)) => (head.to_owned(), format!(" // record {record}")),
                    None => (written.trim_end_matches(';').to_owned(), String::new()),
                }
            } else {
                (step_head_spelling(step), String::new())
            };
            match proof {
                StepProof::By(body) => {
                    line(output, &prefix, &format!("{head} by {{{record}"));
                    write_tactics(output, body, indent + 1);
                    line(output, &prefix, "}");
                }
                StepProof::Requires(entries) => {
                    line(output, &prefix, &format!("{head} {{{record}"));
                    let entry_prefix = "    ".repeat(indent + 1);
                    for entry in entries {
                        output.push_str(&entry_prefix);
                        output.push_str("requires ");
                        if let Some(label) = &entry.label {
                            output.push_str(label);
                            output.push_str(": ");
                        }
                        output.push_str(&source_click_proposition(&entry.have.proposition));
                        output.push(' ');
                        write_proof(output, &entry.have.proof, indent + 1);
                        output.push('\n');
                    }
                    line(output, &prefix, "}");
                }
            }
        }
        ProofTactic::UserTactic(application) => line(
            output,
            &prefix,
            &format!("{};", application.tactic_spelling()),
        ),
        ProofTactic::ReleaseView(resource) => line(
            output,
            &prefix,
            &format!("release_view({});", format_resource_target(resource)),
        ),
        ProofTactic::Reveal(target) => line(
            output,
            &prefix,
            &format!("reveal({});", source_click_proposition(target)),
        ),
        ProofTactic::UnfoldResource(resource @ ResourceClause::Named { binding, .. })
            if binding.child_bindings.is_some() =>
        {
            let children = binding
                .child_bindings
                .as_ref()
                .unwrap()
                .iter()
                .map(|(slot, name, _)| format!("{slot}: {name}"))
                .collect::<Vec<_>>()
                .join(", ");
            line(
                output,
                &prefix,
                &format!(
                    "let {{ {children} }} = unfold({});",
                    format_resource_call(resource)
                ),
            );
        }
        ProofTactic::UnfoldWitnesses { resource, names } => line(
            output,
            &prefix,
            &format!(
                "let {{ {} }} = unfold({});",
                names
                    .iter()
                    .map(|(slot, name)| format!("{slot}: {name}"))
                    .chain(
                        match resource {
                            ResourceClause::Named { binding, .. } =>
                                binding.child_bindings.as_deref().unwrap_or(&[]),
                            _ => &[],
                        }
                        .iter()
                        .map(|(slot, name, _)| format!("{slot}: {name}"))
                    )
                    .collect::<Vec<_>>()
                    .join(", "),
                format_resource_call(resource)
            ),
        ),
        ProofTactic::UnfoldResource(resource) | ProofTactic::DestroyResource(resource) => line(
            output,
            &prefix,
            &format!(
                "{}({});",
                if matches!(tactic, ProofTactic::DestroyResource(_)) {
                    "destroy"
                } else {
                    "unfold"
                },
                if matches!(resource, ResourceClause::Named { .. }) {
                    format_resource_call(resource)
                } else {
                    format_resource_target(resource)
                }
            ),
        ),
        ProofTactic::FoldResource(ResourceClause::Named { binding, resource })
        | ProofTactic::CreateResource(ResourceClause::Named { binding, resource })
            if binding.fold_fields.is_some() =>
        {
            // Hidden record fields are reconstructed from the child map by
            // the parser. Their dotted internal names are not field labels.
            let fields = binding.fold_fields.as_ref().unwrap();
            let only_hidden =
                !fields.is_empty() && fields.iter().all(|(name, _)| name.contains('.'));
            let inputs = fields
                .iter()
                .filter(|(name, _)| !name.contains('.'))
                .map(|(name, value)| format!("{name}: {}", describe_contract_expression(value)))
                .chain(
                    binding
                        .child_bindings
                        .iter()
                        .flat_map(|children| children.iter())
                        .map(|(slot, name, _)| format!("{slot}: {name}")),
                )
                .collect::<Vec<_>>()
                .join(", ");
            let result = if binding.unnamed {
                String::new()
            } else {
                format!("let {} = ", binding.name)
            };
            // The hidden record this fold sets has no source syntax, so it
            // is shown as a trailing comment the parser ignores, in the
            // `record { first.v: c.v }` spelling diagnostics use.
            let record = if only_hidden {
                format!(
                    " // record {{ {} }}",
                    fields
                        .iter()
                        .map(|(name, value)| format!(
                            "{name}: {}",
                            describe_contract_expression(value)
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            } else {
                String::new()
            };
            line(
                output,
                &prefix,
                &format!(
                    "{result}{}({}, {{ {inputs} }});{record}",
                    if matches!(tactic, ProofTactic::CreateResource(_)) {
                        "create"
                    } else {
                        "fold"
                    },
                    format_resource_target(resource)
                ),
            );
        }
        ProofTactic::FoldResource(resource) | ProofTactic::CreateResource(resource) => line(
            output,
            &prefix,
            &format!(
                "{}({});",
                if matches!(tactic, ProofTactic::CreateResource(_)) {
                    "create"
                } else {
                    "fold"
                },
                if matches!(resource, ResourceClause::Named { .. }) {
                    format_resource_call(resource)
                } else {
                    format_resource_target(resource)
                }
            ),
        ),
        ProofTactic::Induct {
            parameter,
            hypothesis,
        } => line(
            output,
            &prefix,
            &format!("let {hypothesis} = induct({parameter});"),
        ),
        ProofTactic::Match(proof_match) => {
            let scrutinee = describe_contract_expression(&proof_match.scrutinee);
            if let Some(assertions) = &proof_match.ensuring {
                line(output, &prefix, &format!("match {scrutinee} ensuring {{"));
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} {");
            } else {
                line(output, &prefix, &format!("match {scrutinee} {{"));
            }
            for arm in &proof_match.arms {
                let pattern = if tuples::arity(&arm.type_name).is_some() {
                    tuples::spell(&arm.bindings)
                } else {
                    let arguments = if arm.bindings.is_empty() {
                        String::new()
                    } else {
                        format!("({})", arm.bindings.join(", "))
                    };
                    format!("{}::{}{arguments}", arm.type_name, arm.variant)
                };
                line(
                    output,
                    &format!("{prefix}    "),
                    &format!("{pattern} => {{"),
                );
                write_tactics(output, &arm.tactics, indent + 2);
                line(output, &format!("{prefix}    "), "}");
            }
            line(output, &prefix, "}");
        }
        ProofTactic::ApplyInduction {
            hypothesis,
            arguments,
        } => line(
            output,
            &prefix,
            &format!(
                "apply({hypothesis}({}));",
                describe_induction_arguments(arguments)
            ),
        ),
        ProofTactic::ApplyTheorem(application) => line(
            output,
            &prefix,
            &format!("apply({});", format_theorem_application(application)),
        ),
        ProofTactic::PlannedStep(step) => {
            let super::proof_certificate::ProofStep::ApplyPlannedTheorem { application, .. } =
                step.as_ref()
            else {
                unreachable!("only planned theorem applications appear in generated scripts");
            };
            line(
                output,
                &prefix,
                &format!("apply({});", format_theorem_application(application)),
            );
        }
        ProofTactic::Have(have) => {
            output.push_str(&prefix);
            output.push_str("have ");
            output.push_str(&source_click_proposition(&have.proposition));
            output.push(' ');
            write_proof(output, &have.proof, indent);
            output.push('\n');
        }
        ProofTactic::Open(open) => {
            line(
                output,
                &prefix,
                &format!("with({}) {{", format_open_target(&open.resource)),
            );
            write_tactics(output, &open.tactics, indent + 1);
            line(output, &prefix, "}");
        }
        ProofTactic::If(proof_if) => {
            output.push_str(&prefix);
            output.push_str("if ");
            {
                // A flattened C branch with a continuation replays by exact
                // guard spelling. Keep the typed loads the C check raises.
                let _places = (followed
                    && proof_if.ensuring.is_none()
                    && matches!(
                        super::proof::surface_program_point_selector(&proof_if.condition),
                        Some(ProgramPointSelector::ProgramPoint(ProgramPointRef {
                            region: CodeRegionRef::Region(_),
                            kind: ProgramPointKind::Entry,
                        }))
                    ))
                .then(super::diagnostics::ParameterPlaceScope::without_places);
                output.push_str(&source_click_proposition(&proof_if.condition));
            }
            if let Some(assertions) = &proof_if.ensuring {
                output.push_str(" ensuring {\n");
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} then {");
            } else {
                output.push_str(" {\n");
            }
            write_tactics(output, &proof_if.then_tactics, indent + 1);
            line(output, &prefix, "} else {");
            write_tactics(output, &proof_if.else_tactics, indent + 1);
            line(output, &prefix, "}");
        }
        ProofTactic::All(all) => {
            line(output, &prefix, "all {");
            let arm_prefix = "    ".repeat(indent + 1);
            for arm in &all.arms {
                line(
                    output,
                    &arm_prefix,
                    &format!("{} => {{", source_click_proposition(&arm.proposition)),
                );
                write_tactics(output, &arm.tactics, indent + 2);
                line(output, &arm_prefix, "}");
            }
            line(output, &prefix, "}");
        }
        ProofTactic::Both(_) => line(output, &prefix, UNRAISED_CONJUNCT),
        ProofTactic::Cases(proof_cases) => {
            if let Some(assertions) = &proof_cases.ensuring {
                line(output, &prefix, "cases ensuring {");
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} {");
            } else {
                line(output, &prefix, "cases {");
            }
            let arm_prefix = "    ".repeat(indent + 1);
            for arm in proof_cases.arms() {
                line(
                    output,
                    &arm_prefix,
                    &format!("{} => {{", source_click_proposition(arm.assumption())),
                );
                write_tactics(output, arm.tactics(), indent + 2);
                line(output, &arm_prefix, "}");
            }
            line(output, &prefix, "}");
        }
        ProofTactic::SwitchBranch(branch) => {
            if let Some(assertions) = &branch.ensuring {
                line(output, &prefix, "branch ensuring {");
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} {");
            } else {
                line(output, &prefix, "branch {");
            }
            let arm_prefix = "    ".repeat(indent + 1);
            for arm in &branch.arms {
                let label = arm
                    .label
                    .map_or_else(|| "default".to_string(), |value| value.to_string());
                line(output, &arm_prefix, &format!("{label} => {{"));
                write_tactics(output, &arm.tactics, indent + 2);
                line(output, &arm_prefix, "}");
            }
            line(output, &prefix, "}");
        }
        ProofTactic::Branch(proof_branch) => {
            if let Some(assertions) = &proof_branch.ensuring {
                line(output, &prefix, "branch ensuring {");
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} {");
            } else {
                line(output, &prefix, "branch {");
            }
            let arm_prefix = "    ".repeat(indent + 1);
            line(output, &arm_prefix, "true => {");
            write_tactics(output, &proof_branch.then_tactics, indent + 2);
            line(output, &arm_prefix, "}");
            line(output, &arm_prefix, "false => {");
            write_tactics(output, &proof_branch.else_tactics, indent + 2);
            line(output, &arm_prefix, "}");
            line(output, &prefix, "}");
        }
        ProofTactic::CallOutcomes(outcomes) => {
            let arm_prefix = "    ".repeat(indent + 1);
            if let Some(assertions) = &outcomes.ensuring {
                line(output, &prefix, "outcomes ensuring {");
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} {");
            } else {
                line(output, &prefix, "outcomes {");
            }
            for ((label, tactics), binding) in [
                ("returned", &outcomes.returned_tactics),
                ("threw", &outcomes.threw_tactics),
            ]
            .into_iter()
            .zip(&outcomes.payload_bindings)
            {
                let payload = binding
                    .as_ref()
                    .map(|name| format!("({name})"))
                    .unwrap_or_default();
                line(output, &arm_prefix, &format!("{label}{payload} => {{"));
                write_tactics(output, tactics, indent + 2);
                line(output, &arm_prefix, "}");
            }
            line(output, &prefix, "}");
        }
        ProofTactic::Loop(loop_clause) => {
            let label = loop_clause
                .label()
                .map(|label| format!(" {label}"))
                .unwrap_or_default();
            let diverges = if loop_clause.diverges() {
                " diverges"
            } else {
                ""
            };
            let head = format!("loop{label}{diverges}");
            if let Some(assertions) = &loop_clause.ensuring {
                line(output, &prefix, &format!("{head} ensuring {{"));
                write_join_interface(output, assertions, indent + 1);
                line(output, &prefix, "} {");
            } else {
                line(output, &prefix, &format!("{head} {{"));
            }
            let body_prefix = "    ".repeat(indent + 1);
            if let Some(decreases) = loop_clause.decreases() {
                let components = decreases
                    .components()
                    .iter()
                    .map(describe_contract_expression)
                    .collect::<Vec<_>>();
                let rendered = if components.len() == 1 {
                    components[0].clone()
                } else {
                    format!("({})", components.join(", "))
                };
                line(output, &body_prefix, &format!("decreases {rendered};"));
            }
            for resource in loop_clause.resources() {
                if matches!(resource, ResourceClause::Conditional { .. }) {
                    line(output, &body_prefix, &format_resource_target(resource));
                    continue;
                }
                let keyword = match resource_access(resource) {
                    ResourceAccessMode::Own => "owns",
                    ResourceAccessMode::View => "views",
                };
                line(
                    output,
                    &body_prefix,
                    &format!("{keyword} {};", format_resource_target(resource)),
                );
            }
            for item in loop_clause.items() {
                output.push_str(&body_prefix);
                output.push_str("invariant");
                output.push(' ');
                output.push_str(&source_click_proposition(item.proposition()));
                output.push_str(";\n");
            }
            if let Some(proof) = loop_clause.initialize_proof() {
                output.push_str(&body_prefix);
                output.push_str("initialize ");
                write_proof(output, proof, indent + 1);
                output.push('\n');
            }
            if let Some(proof) = loop_clause.preserve_proof() {
                output.push_str(&body_prefix);
                output.push_str("maintain ");
                write_proof(output, proof, indent + 1);
                output.push('\n');
            }
            if let Some(tactics) = loop_clause.otherwise_proof().and_then(SourceProof::tactics) {
                line(output, &body_prefix, "otherwise {");
                write_tactics(output, tactics, indent + 2);
                line(output, &body_prefix, "}");
            }
            line(output, &prefix, "}");
        }
        ProofTactic::ObserveSubject(resource) => line(
            output,
            &prefix,
            &format!("observe({});", describe_resource_subject(resource)),
        ),
        ProofTactic::ObserveResource(resource) => line(
            output,
            &prefix,
            &format!(
                "observe({});",
                if matches!(resource, ResourceClause::Named { .. }) {
                    format_resource_call(resource)
                } else {
                    format_resource_target(resource)
                }
            ),
        ),
        ProofTactic::Iterated(tactic) => line(
            output,
            &prefix,
            &format!("{};", describe_iterated_tactic(tactic)),
        ),
        ProofTactic::Witness(witness) => line(
            output,
            &prefix,
            &format!(
                "witness({});",
                witness
                    .values()
                    .map(describe_contract_expression)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ),
        ProofTactic::Choose(choice) => line(
            output,
            &prefix,
            &format!(
                "choose({} from {});",
                choice.name,
                format_fact_source(&choice.source)
            ),
        ),
        ProofTactic::LetSatisfy(binding) => {
            let names = binding
                .bindings
                .iter()
                .map(|(name, _)| name.as_str())
                .collect::<Vec<_>>();
            let pattern = match names.as_slice() {
                [name] => name.to_string(),
                _ => format!("({})", names.join(", ")),
            };
            let source = source_click_proposition(&binding.proposition);
            line(
                output,
                &prefix,
                &format!("let {pattern} = obtain({source});"),
            );
        }
        ProofTactic::CheckTerminationLocal(function) => line(
            output,
            &prefix,
            &format!(
                "check_termination_local({});",
                termination_function_source(function)
            ),
        ),
        ProofTactic::CheckTerminationComponent { function, strict } => line(
            output,
            &prefix,
            &format!(
                "check_termination_component({}, {});",
                termination_function_source(function),
                if *strict { "strict" } else { "normal" }
            ),
        ),
        ProofTactic::CheckTerminationCallbacks => {
            line(output, &prefix, "check_termination_callbacks();")
        }
        ProofTactic::ApplyFact(fact) | ProofTactic::ApplyFactUsing { fact, .. } => line(
            output,
            &prefix,
            &format!("apply({});", source_click_proposition(fact)),
        ),
        ProofTactic::Finish => line(output, &prefix, "finish();"),
        ProofTactic::Close | ProofTactic::CloseUnreachable | ProofTactic::CloseByFact => {
            line(output, &prefix, CLOSE_CALL)
        }
        ProofTactic::ArithmeticUsing(premises) => write_deduce(output, premises, indent),
        ProofTactic::IntroBlock { binder, body } => {
            let name = binder.as_ref().map(ToString::to_string).unwrap_or_default();
            line(output, &prefix, &format!("intro({name}) {{"));
            write_tactics(output, body, indent + 1);
            line(output, &prefix, "}");
        }
        ProofTactic::Intro => line(output, &prefix, "intro();"),
        ProofTactic::IntroAs(name) => line(output, &prefix, &format!("let {name} = intro();")),
        ProofTactic::IntroBinder(name) => line(output, &prefix, &format!("let {name} = intro();")),
        ProofTactic::Enumerate => line(output, &prefix, "enumerate();"),
        ProofTactic::Deduce(deduce) => write_deduce(output, &deduce.premises, indent),

        ProofTactic::CloseInvariants => line(output, &prefix, "close_invariants();"),
        ProofTactic::CloseInvariantsBy(body) => {
            line(output, &prefix, "close_invariants() by {");
            write_tactics(output, body, indent + 1);
            line(output, &prefix, "}");
        }
        ProofTactic::Preserve(separation) => line(
            output,
            &prefix,
            &format!("preserve({});", source_preserve_arguments(separation)),
        ),
        ProofTactic::Rewrite(equality) => line(
            output,
            &prefix,
            &format!("rewrite({});", source_rewrite_arguments(equality)),
        ),
        ProofTactic::Instantiate {
            quantified,
            arguments,
        } => {
            line(
                output,
                &prefix,
                &format!(
                    "instantiate({}, {});",
                    source_click_proposition(quantified),
                    arguments
                        .iter()
                        .map(describe_contract_expression)
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            );
        }
        ProofTactic::SmartExecute
        | ProofTactic::ExecuteUntil(_)
        | ProofTactic::Solve
        | ProofTactic::ImplicitSolve => {
            unreachable!("certificate validation rejects this tactic")
        }
    }
}

/// The Click spelling of an integer type in certificate text.
pub(in crate::surface) fn machine_integer_type_name(
    ty: crate::kernel::MachineIntegerType,
) -> &'static str {
    use crate::kernel::MachineIntegerType as Ty;
    match ty {
        Ty::Int8 => "int8",
        Ty::UInt8 => "uint8",
        Ty::Int16 => "int16",
        Ty::UInt16 => "uint16",
        Ty::Int32 => "int32",
        Ty::UInt32 => "uint32",
        Ty::Int64 => "int64",
        Ty::UInt64 => "uint64",
        Ty::Int128 => "int128",
        Ty::UInt128 => "uint128",
    }
}

/// The spelling of a `step` or `fold` form without its terminating `;`.
fn step_head_spelling(step: &ProofTactic) -> String {
    match step {
        ProofTactic::Step => "step()".to_string(),
        ProofTactic::StepContract(name) => format!("step({name})"),
        ProofTactic::StepBind(name) => format!("let {{ result: {name} }} = step()"),
        ProofTactic::StepCall(transport) => transport.to_string(),
        // A `fold` prints as it does alone, without its `;`.
        ProofTactic::FoldResource(_) | ProofTactic::CreateResource(_) => {
            let mut written = String::new();
            write_tactic(&mut written, step, 0, false);
            written.trim_end().trim_end_matches(';').to_string()
        }
        _ => unreachable!("a step proof wraps a `step` or `fold` form"),
    }
}

fn write_proof(output: &mut String, proof: &SourceProof, indent: usize) {
    let SourceProof::Script(tactics) = proof else {
        unreachable!("certificate validation requires an explicit proof script")
    };
    output.push_str("by {\n");
    if tactics.is_empty() {
        // A `by` block must hold a tactic. A generated proof with no step,
        // such as the `initialize` phase of a loop with no invariant, keeps
        // `close();`, the step a phase with nothing to prove is
        // checked by.
        line(output, &"    ".repeat(indent + 1), CLOSE_CALL);
    }
    write_tactics(output, tactics, indent + 1);
    output.push_str(&"    ".repeat(indent));
    output.push('}');
}

fn write_deduce(output: &mut String, premises: &[SyntaxProposition], indent: usize) {
    let arguments = premises
        .iter()
        .map(source_click_proposition)
        .collect::<Vec<_>>()
        .join(", ");
    wrapped_line(
        output,
        &"    ".repeat(indent),
        &format!("deduce({arguments});"),
    );
}

pub(in crate::surface) fn format_resource_call(resource: &ResourceClause) -> String {
    if let ResourceClause::Named { binding, resource } = resource {
        return if binding.unnamed {
            format_resource_call(resource)
        } else {
            binding.name.clone()
        };
    }
    let ResourceClause::Declared {
        name,
        arguments,
        type_schema: _,
        resource_type_arguments,
        resource_arguments,
        ..
    } = resource
    else {
        unreachable!("fold, unfold, and observe use declared resources")
    };
    // A resource instance at Rust types, as the sidecar writes it.
    let name = crate::languages::rust::names::resource_instance_display(name)
        .unwrap_or_else(|| name.clone());
    format!(
        "{name}({})",
        arguments
            .iter()
            .map(describe_contract_expression)
            .chain(
                resource_arguments
                    .iter()
                    .map(|reference| reference.name.clone())
            )
            .chain(resource_type_arguments.iter().map(format_resource_call))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// Write one iterated-ownership tactic.
pub(in crate::surface) fn describe_iterated_tactic(tactic: &IteratedTactic) -> String {
    let target = match tactic {
        IteratedTactic::Unfold(target) | IteratedTactic::Fold(target) => target,
    };
    format!("{}({})", tactic.name(), format_iterated_target(target))
}

pub(in crate::surface) fn format_open_target(target: &OpenTarget) -> String {
    match target {
        OpenTarget::Composite(resource) => format_resource_call(resource),
        OpenTarget::Iterated(target) => format_iterated_target(target),
    }
}

fn format_iterated_target(target: &IteratedTarget) -> String {
    let resource = format_resource_call(&target.resource);
    let selection = match &target.point {
        Some(point) => format!("at({}, {resource})", describe_program_point_selector(point)),
        None => resource,
    };
    let index = target
        .index
        .as_ref()
        .map_or_else(|| "..".to_string(), describe_contract_expression);
    format!("{selection}[{index}]")
}

pub(in crate::surface) fn format_resource_target(resource: &ResourceClause) -> String {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => format!(
            "if {} {{ {} {}; }}",
            source_click_proposition(condition),
            if resource_access(resource) == ResourceAccessMode::Own {
                "owns"
            } else {
                "views"
            },
            format_resource_target(resource)
        ),
        ResourceClause::Named { binding, resource } => {
            if binding.unnamed {
                format_resource_target(resource)
            } else if binding.from_call {
                // A step's produced instance is written by its binder alone.
                binding.name.clone()
            } else {
                format!("{}: {}", binding.name, format_resource_target(resource))
            }
        }
        ResourceClause::Quantified { quantity, resource } => format!(
            "{} of {}",
            describe_contract_expression(quantity),
            format_resource_target(resource)
        ),
        ResourceClause::ViewMemory(segment) | ResourceClause::OwnMemory(segment) => {
            describe_contract_segment(segment)
        }
        ResourceClause::MemoryAggregate { segments, .. } => format!(
            "aggregate {{{}}}",
            segments
                .iter()
                .map(describe_contract_segment)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ResourceClause::Declared { .. } => format_resource_call(resource),
        ResourceClause::Iterated(clause) => {
            crate::surface::lowering::describe_iterated_clause(clause)
        }
    }
}

fn resource_access(resource: &ResourceClause) -> ResourceAccessMode {
    match resource {
        ResourceClause::Conditional { resource, .. } => resource_access(resource),
        ResourceClause::Named { .. } => ResourceAccessMode::Own,
        ResourceClause::Quantified { resource, .. } => resource_access(resource),
        ResourceClause::ViewMemory(_) => ResourceAccessMode::View,
        ResourceClause::OwnMemory(_) => ResourceAccessMode::Own,
        ResourceClause::MemoryAggregate { access, .. } => *access,
        ResourceClause::Declared { access, .. } => *access,
        ResourceClause::Iterated(_) => ResourceAccessMode::Own,
    }
}

/// An induction hypothesis is applied at the theorem's parameter list, so its
/// arguments print exactly like an ordinary theorem application's.
fn describe_induction_arguments(arguments: &[SyntaxTerm]) -> String {
    arguments
        .iter()
        .map(describe_contract_expression)
        .collect::<Vec<_>>()
        .join(", ")
}

fn format_theorem_application(application: &TheoremApplication) -> String {
    format!(
        "{}({})",
        application.name,
        application
            .arguments
            .iter()
            .map(describe_contract_expression)
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn format_fact_source(source: &ProofFactSource) -> String {
    match source {
        ProofFactSource::Requirement(index) => format!("requirement {index}"),
    }
}

/// Wrap certificate entries and premises without splitting tokens or literals.
fn wrapped_line(output: &mut String, prefix: &str, text: &str) {
    const WIDTH: usize = 100;
    if prefix.len() + text.len() <= WIDTH {
        line(output, prefix, text);
        return;
    }
    let mut quote = None;
    let mut escaped = false;
    let mut start = 0;
    let mut words = Vec::new();
    for (offset, ch) in text.char_indices() {
        if escaped {
            escaped = false;
        } else if let Some(delimiter) = quote {
            if ch == '\\' {
                escaped = true;
            } else if ch == delimiter {
                quote = None;
            }
        } else if ch == '\'' || ch == '"' {
            quote = Some(ch);
        } else if ch.is_whitespace() {
            if start < offset {
                words.push(&text[start..offset]);
            }
            start = offset + ch.len_utf8();
        }
    }
    if start < text.len() {
        words.push(&text[start..]);
    }
    output.push_str(prefix);
    let mut column = prefix.len();
    let mut has_word = false;
    for word in words {
        if has_word && column + 1 + word.len() > WIDTH {
            output.push('\n');
            output.push_str(prefix);
            output.push_str("    ");
            column = prefix.len() + 4;
        } else if has_word {
            output.push(' ');
            column += 1;
        }
        output.push_str(word);
        column += word.len();
        has_word = true;
    }
    output.push('\n');
}

fn line(output: &mut String, prefix: &str, text: &str) {
    output.push_str(prefix);
    output.push_str(text);
    output.push('\n');
}

/// Spell canonical references with the file's import bindings. Token spans
/// ensure a path inside a literal or comment is never rewritten.
fn spell_names(symbols: &names::SymbolTable, source: &str) -> Result<String, ClickError> {
    let tokens = parser::source_tokens(source)?;
    let mut output = String::with_capacity(source.len());
    let mut copied = 0;
    let mut index = 0;
    while index < tokens.len() {
        if tokens[index].text != "click" {
            index += 1;
            continue;
        }
        let start = index;
        let mut path = String::from("click");
        while tokens
            .get(index + 1)
            .is_some_and(|token| token.text == "::")
        {
            let Some(next) = tokens.get(index + 2) else {
                break;
            };
            if !next
                .text
                .chars()
                .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
            {
                break;
            }
            path.push_str("::");
            path.push_str(&next.text);
            index += 2;
        }
        if index > start {
            output.push_str(&source[copied..tokens[start].span.start]);
            output.push_str(&symbols.spelling(&path));
            copied = tokens[index].span.end;
        }
        index += 1;
    }
    output.push_str(&source[copied..]);
    Ok(output)
}

pub(super) fn spell_source_names(context: &str, source: &str) -> String {
    names::SymbolTable::for_source(context)
        .and_then(|symbols| spell_names(&symbols, source))
        .unwrap_or_else(|_| source.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn typed_let_source_preserves_right_associated_sums() {
        let source = "theorem grouping(a:Integer,b:Integer,c:Integer) { requires (let value:Integer=a+(b+c);value)==a+(b+c); ensures true; }";
        let parsed = parser::parse(source).unwrap();
        let Requirement::Proposition(original) = &parsed.theorem_definitions()[0].requires()[0]
        else {
            panic!("expected a requirement");
        };
        let written = source_click_proposition(original);
        let reparsed = parser::parse(&format!(
            "theorem grouping(a:Integer,b:Integer,c:Integer) {{ requires {written}; ensures true; }}"
        ))
        .unwrap();
        let Requirement::Proposition(roundtrip) = &reparsed.theorem_definitions()[0].requires()[0]
        else {
            panic!("expected a requirement");
        };
        assert_eq!(original, roundtrip, "{written}");
    }

    #[test]
    fn negative_int64_source_barrier_does_not_change_diagnostic_spelling() {
        let word = |n| {
            SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_test_word(
                    crate::kernel::OldMachineTerm::int64_constant(n),
                ),
            )))
        };
        let proposition = SyntaxProposition::Comparison {
            left: word(-9),
            operator: ComparisonOperator::LessEqual,
            right: word(100),
        };
        assert_eq!(
            source_click_proposition(&proposition),
            "-9i64 as int64 <= 100i64"
        );
        for mode in [
            PropositionSpelling::Authored,
            PropositionSpelling::Diagnostic,
            PropositionSpelling::Refusal,
        ] {
            assert_eq!(print_proposition(&proposition, mode), "-9i64 <= 100i64");
        }
    }

    #[test]
    fn nested_null_pointer_constants_reparse_in_generated_propositions() {
        let parsed = parser::parse(
            "void f(int32* p) { requires aligned(p, 8); requires address(p) == 0u64; ensures true; }",
        )
        .unwrap();
        let mut requirements = parsed.function_blocks()[0].requires().to_vec();
        for (requirement, expected_source) in requirements.iter_mut().zip([
            "aligned((0u64 as (int32 *)), 8)",
            "address((0u64 as (int32 *))) == 0u64",
        ]) {
            let Requirement::Proposition(proposition) = requirement else {
                panic!("expected a proposition");
            };
            let SyntaxProposition::Comparison { left, .. } = proposition else {
                panic!("expected an address comparison");
            };
            let address = match left {
                SyntaxTerm::BitwiseAnd(address, _) => address.as_mut(),
                address => address,
            };
            let SyntaxTerm::ProgramExpression(ProgramExpression::Cast { expression, .. }) = address
            else {
                panic!("expected a pointer-to-address cast");
            };
            **expression = ProgramExpression::value(ProgramValue::typed_pointer(
                Address::null(),
                ProgramType::Int32Pointer,
            ));

            let source = source_click_proposition(proposition);
            assert_eq!(source, expected_source);
            assert!(authored_click_proposition(proposition).contains("NULL"));
            let sidecar = format!(
                r#"verifying "null.c"; void f() {{
                    ensures {source};
                }} by {{ step_until(function.exit); close(); }}"#
            );
            verify_c_sources(&sidecar, &[("null.c", "void f(void) {}")])
                .expect("the generated proposition should prove a fact about the null address");
        }
    }

    #[test]
    fn population_count_comparisons_preserve_their_numeric_type_when_reparsed() {
        fn requirement(source: &str) -> SyntaxProposition {
            let parsed = parser::parse(source).unwrap();
            let Requirement::Proposition(proposition) = &parsed.function_blocks()[0].requires()[0]
            else {
                panic!("expected a comparison requirement");
            };
            proposition.clone()
        }
        for count in [
            "count(token())",
            "old(count(token()))",
            "at(function.entry, count(token()))",
        ] {
            let original = requirement(&format!(
                "authorized resource token() {{}} void f(int32 value) {{ requires value == {count}; ensures value == value; }}"
            ));
            let rendered = source_click_proposition(&original);
            let reparsed = requirement(&format!(
                "authorized resource token() {{}} void f(int32 value) {{ requires {rendered}; ensures value == value; }}"
            ));
            let (
                SyntaxProposition::Comparison { left: original, .. },
                SyntaxProposition::Comparison { left: reparsed, .. },
            ) = (original, reparsed)
            else {
                panic!("expected comparisons before and after printing");
            };
            assert_eq!(original, reparsed, "{rendered}");
        }
    }

    // A word's `+` or `-` compared with a typed word prints with its type
    // barrier, so it reparses as the word operation: bare, `n - 1u64 != 0u64`
    // reparses as the Integer comparison `to_integer(n) - 1 != 0`. The store
    // search spells its `size_t` index fact this way
    // (`mdtests/a_size_t_store_search_miss_names_the_word_fact.md`).
    #[test]
    fn word_arithmetic_compared_with_a_typed_word_reparses_as_the_word() {
        fn requirement(source: &str) -> SyntaxProposition {
            let parsed = parser::parse(source).unwrap();
            let Requirement::Proposition(proposition) = &parsed.function_blocks()[0].requires()[0]
            else {
                panic!("expected a comparison requirement");
            };
            proposition.clone()
        }
        let word = |value: u64| {
            SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::uint64_literal(
                value,
            )))
        };
        let n = || SyntaxTerm::ProgramExpression(ProgramExpression::Variable("n".into()));
        for (arithmetic, spelled, bare) in [
            (
                SyntaxTerm::Subtract(Box::new(n()), Box::new(word(1))),
                "(n - 1u64) as uint64 != 0u64",
                "n - 1u64 != 0u64",
            ),
            (
                SyntaxTerm::Add(Box::new(n()), Box::new(n())),
                "(n + n) as uint64 != 0u64",
                "n + n != 0u64",
            ),
        ] {
            let synthesized = SyntaxProposition::Comparison {
                left: arithmetic,
                operator: ComparisonOperator::NotEqual,
                right: word(0),
            };
            let rendered = source_click_proposition(&synthesized);
            assert_eq!(rendered, spelled);
            let context =
                |text: &str| format!("void f(uint64 n) {{ requires {text}; ensures n == n; }}");
            let reparsed = requirement(&context(&rendered));
            let bare = requirement(&context(bare));
            assert!(
                !format!("{reparsed:?}").contains("to_integer"),
                "{rendered} reparsed as an Integer comparison: {reparsed:?}"
            );
            assert!(
                format!("{bare:?}").contains("to_integer"),
                "the bare spelling no longer reads as an Integer comparison: {bare:?}"
            );
            // The reparsed cast is the parser's own `as` form; it prints
            // and reparses to itself.
            let again = requirement(&context(&source_click_proposition(&reparsed)));
            assert_eq!(again, reparsed, "{rendered}");
        }
    }

    #[test]
    fn recorded_pointer_arithmetic_expands_and_replays() {
        let c = [("pointer.c", "int32 same_byte(uint8 *p) { return 0; }")];
        for (left, right) in [
            ("at(second, &p[1])", "at(first, p + 1u64)"),
            ("at(second, p + 1u64)", "old(p + 1u64)"),
        ] {
            let source = format!(
                r#"verifying "pointer.c";
                int32 same_byte(uint8* p) {{
                    requires viewable(p[0u64..2u64]);
                    ensures result == 0;
                }} by {{
                    let first = region(0).entry;
                    let second = function.entry;
                    have {left} == {right} by close();
                    step();
                    close();
                }}"#
            );
            let label = "let first = region(0).entry;";
            let selected_claim = crate::surface::claim_labels::claim(&source, &c, label);
            let expanded = super::super::expansion::expand_c_claim_source_by_label(
                &source,
                &c,
                &selected_claim,
            )
            .unwrap_or_else(|error| panic!("{}", error.report()));
            assert!(!expanded.contains("as uint64"), "{expanded}");
            super::super::check_audit_claim(&selected_claim, true, || {
                verify_c_sources(&expanded, &c).map_err(|error| error.report())
            })
            .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
        }
    }

    #[test]
    fn wrapping_keeps_quoted_literals_and_long_tokens_intact() {
        let literal = r#""spaces, \"quoted\" text and é stay together""#;
        let text = format!("{} == {literal} and ' ' == ' ';", "expression ".repeat(12));
        let mut output = String::new();
        wrapped_line(&mut output, "    ", &text);
        assert!(output.lines().count() > 1);
        assert!(output.contains(literal));
        assert!(output.contains("' ' == ' ';"));
        assert!(output.lines().all(|line| line.len() <= 100));
        let long_name = "identifier".repeat(20);
        output.clear();
        wrapped_line(&mut output, "", &format!("{long_name} == 0;"));
        assert!(output.contains(&long_name));
    }

    #[test]
    fn a_read_through_a_checked_object_address_spells_the_original_place() {
        let address = ProgramExpression::CheckedObjectAddress(Box::new(
            ProgramExpression::Variable("value".into()),
        ));
        let zero = ProgramExpression::value(crate::kernel::test_terms::int32_literal_value(0));
        // Call substitution retains a Surface index; lowered C expressions
        // can also carry the read. Both must print the original lvalue.
        for read in [
            SyntaxTerm::Index(
                Box::new(SyntaxTerm::ProgramExpression(address.clone())),
                Box::new(SyntaxTerm::ProgramExpression(zero.clone())),
            ),
            SyntaxTerm::ProgramExpression(ProgramExpression::Index(
                Box::new(address),
                Box::new(zero),
            )),
        ] {
            let proposition = SyntaxProposition::Comparison {
                left: read,
                operator: ComparisonOperator::LessEqual,
                right: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    crate::kernel::test_terms::int32_literal_value(10),
                )),
            };
            let source = source_click_proposition(&proposition);
            assert_eq!(source, "value <= 10");
            let parsed = parser::parse(&format!(
                "void f(int32 value) {{ requires {source}; ensures true; }}"
            ))
            .unwrap();
            let Requirement::Proposition(proposition) = &parsed.function_blocks()[0].requires()[0]
            else {
                panic!("expected the read comparison requirement");
            };
            assert_eq!(source_click_proposition(proposition), source);
        }
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.7s in the parallel gate"]
    fn array_field_read_through_an_erased_pointer_keeps_its_element_type() {
        let read = SyntaxTerm::Index(
            Box::new(SyntaxTerm::Field {
                pointee_struct: None,
                base: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    "p".into(),
                ))),
                field: "items".into(),
                field_type: None,
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(ProgramExpression::PointerOffsetBytes {
                        pointer: Box::new(ProgramExpression::Variable("p".into())),
                        bytes: 4.into(),
                    }),
                    value_type: ProgramType::UInt32Array(3),
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: 4.into(),
            }),
            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                "index".into(),
            ))),
        );
        let goal = SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable("result".into())),
            operator: ComparisonOperator::Equal,
            right: read,
        };
        let printed = source_click_proposition(&goal);
        let sidecar = format!(
            r#"
            verifying "read.c";
            uint32 read(uint32* p, int32 index) {{
                requires 0 <= index;
                requires index < 3;
                requires index == 1;
                views p[0..4];
                ensures {printed};
            }} by {{ step_until(function.exit); rewrite(index, 1); close(); }}
        "#
        );
        let sources = [(
            "read.c",
            "uint32 read(uint32* p, int32 index) { return p[index + 1]; }",
        )];
        verify_c_sources(&sidecar, &sources)
            .expect("the printed read must preserve its offset, width and unsigned type");
        let false_claim = sidecar.replace("ensures result ==", "ensures result + 1u32 ==");
        assert!(verify_c_sources(&false_claim, &sources).is_err());
        assert!(verify_c_sources(&sidecar.replace("views p[0..4];", ""), &sources).is_err());
    }

    #[test]
    fn marked_conjunction_uses_parseable_click_connectives() {
        let equality = |name: &str| SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                (name.to_string()).into(),
            )),
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                (name.to_string()).into(),
            )),
        };
        let proposition = SyntaxProposition::At {
            selector: ProgramPointSelector::test_entry("checkpoint".to_string()),
            proposition: Box::new(SyntaxProposition::And(
                Box::new(equality("left")),
                Box::new(equality("right")),
            )),
        };

        assert_eq!(
            source_click_proposition(&proposition),
            "at(checkpoint.entry, left == left and right == right)"
        );
    }
}
