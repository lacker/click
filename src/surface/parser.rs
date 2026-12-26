use crate::languages::c::address_taken::mentioned_names;
use crate::languages::c::syntax::offset_field_pointer as offset_c_field_pointer;
pub(in crate::surface) mod transfers;
use crate::languages::interface::row_major_index_path;
mod bound_items;
mod cpp_class_objects;
mod cpp_generic_templates;
mod cpp_model;
mod cpp_syntax;
mod float_bits;
mod generic_resources;
mod name_table;
mod object_model;
mod packages;
mod result_binders;
mod rust_generic_functions;
mod rust_generic_states;
mod rust_generic_traits;
mod rust_literals;
mod rust_reference_authority;
pub(in crate::surface) use rust_reference_authority::{
    DeclaredRustType, declared_owning_comparison, names_parameter,
};
mod rust_type_resources;
use super::names;
use crate::kernel::constant_u32;
mod rust_syntax;
mod rust_trait_objects;
mod spec_arithmetic;
pub(in crate::surface) use spec_arithmetic::mixed_narrow_arithmetic_message;
pub(super) use spec_arithmetic::{SignaturePositions, written_signature_positions};
pub(in crate::surface) use spec_arithmetic::{
    has_arithmetic_spine, has_narrow_arithmetic_spine, is_narrow_arithmetic, wide_literal_results,
};
pub(super) mod tokenizer;
use cpp_model::rewrite_model_accessors;
use name_table::{NameKind, NameScope, NameTable, ResourceTargets, ShadowRestore};
use rust_syntax::rust_signature_hint;

use crate::languages::SourceLanguage;
use crate::languages::interface::StorageDeclaration;
use tokenizer::tokenize;

struct CheckedExpansionClosers {
    source: String,
    positions: Vec<SourcePosition>,
}

thread_local! {
    static CHECKED_EXPANSION_CLOSERS: std::cell::RefCell<Option<CheckedExpansionClosers>> =
        const { std::cell::RefCell::new(None) };
}

pub(super) fn with_checked_expansion_closers<R>(
    source: &str,
    regions: &[std::ops::Range<usize>],
    operation: impl FnOnce() -> R,
) -> Result<R, ClickError> {
    struct Restore(Option<CheckedExpansionClosers>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CHECKED_EXPANSION_CLOSERS.with(|slot| *slot.borrow_mut() = self.0.take());
        }
    }

    let (tokens, positions, spans) = tokenizer::tokenize_with_spans(source, None)?;
    let positions = tokens
        .into_iter()
        .zip(spans)
        .zip(positions)
        .filter_map(|((token, span), position)| {
            let region = regions.partition_point(|region| region.end <= span.start);
            (matches!(token, Token::Ident(name) if name == "close")
                && regions
                    .get(region)
                    .is_some_and(|region| region.contains(&span.start)))
            .then_some(position)
        })
        .collect();
    let _restore = Restore(CHECKED_EXPANSION_CLOSERS.with(|slot| {
        slot.replace(Some(CheckedExpansionClosers {
            source: source.to_owned(),
            positions,
        }))
    }));
    Ok(operation())
}

/// A written parser token and its exact source span. Source tools retain the
/// original spelling rather than reconstructing literals from their values.
#[derive(Clone, Debug)]
pub(in crate::surface) struct SourceToken {
    pub text: String,
    pub span: std::ops::Range<usize>,
    /// Where the token starts, as the parser numbers source positions.
    pub start: SourcePosition,
}

pub(in crate::surface) fn source_tokens(source: &str) -> Result<Vec<SourceToken>, ClickError> {
    source_tokens_in_container(source, None)
}

pub(in crate::surface) fn source_tokens_in_container(
    source: &str,
    container: Option<&crate::source::SourceContainer>,
) -> Result<Vec<SourceToken>, ClickError> {
    let (_, positions, spans) = tokenizer::tokenize_with_spans(source, container)
        .map_err(|error| error.with_kind(ClickErrorKind::Syntax))?;
    Ok(spans
        .into_iter()
        .zip(positions)
        .map(|(span, start)| SourceToken {
            text: source[span.clone()].to_string(),
            span,
            start,
        })
        .collect())
}

// Compiler layouts aren't available yet. Read just the top-level item
// headers as hints. Verification requires a resolved interface for every
// skipped body, even if the prepared import came from another sidecar.
impl ClickProject {
    pub fn interface_candidates(&self) -> BTreeSet<String> {
        fn headers(source: &str, mut visit: impl FnMut(&[Token])) {
            let Ok((tokens, _)) = tokenizer::tokenize(source, None) else {
                return;
            };
            let mut depth = 0usize;
            let mut start = 0;
            for (i, token) in tokens.iter().enumerate() {
                match token {
                    Token::LBrace => {
                        if depth == 0 {
                            visit(&tokens[start..i]);
                        }
                        depth += 1;
                    }
                    Token::RBrace => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            start = i + 1;
                        }
                    }
                    Token::Semicolon if depth == 0 => {
                        visit(&tokens[start..i]);
                        start = i + 1;
                    }
                    _ => {}
                }
            }
        }
        fn path(tokens: &[Token]) -> Option<String> {
            let [Token::Ident(first), rest @ ..] = tokens else {
                return None;
            };
            let mut name = first.clone();
            let mut rest = rest;
            while let [Token::ColonColon, Token::Ident(part), tail @ ..] = rest {
                name.push_str("::");
                name.push_str(part);
                rest = tail;
            }
            rest.is_empty().then_some(name)
        }
        let mut names = BTreeSet::new();
        for module in self
            .modules()
            .iter()
            .filter(|m| m.identity().ends_with(".interface.click"))
        {
            headers(module.source(), |head| {
                let Some(end) = head.iter().position(|t| *t == Token::LParen) else {
                    return;
                };
                if matches!(head.first(), Some(Token::Ident(word)) if matches!(word.as_str(),
                    "function" | "predicate" | "theorem" | "contract" | "resource" | "tactic" | "abstract" | "spec"))
                {
                    return;
                }
                let mut start = end.saturating_sub(1);
                while start >= 2 && head[start - 1] == Token::ColonColon {
                    start -= 2;
                }
                if start > 0
                    && let Some(name) = path(&head[start..end])
                {
                    names.insert(name);
                }
            });
        }
        if !names.is_empty()
            && let Some(source) = self.entry_source()
        {
            headers(source, |head| {
                if let [Token::Ident(word), rest @ ..] = head
                    && word == "verify"
                    && let Some(name) = path(rest)
                {
                    names.remove(&name);
                }
            });
        }
        names
    }
}

/// Smart search may synthesize kernel values that diagnostics can print but
/// source cannot name. Check the rendered candidate without resolving names
/// or scanning any ambient declarations. Quoted text remains ordinary syntax.
pub(super) fn has_valid_source_tokens(source: &str) -> bool {
    crate::instrumentation::record_deterministic_work(source.len());
    !crate::instrumentation::deadline_exceeded() && tokenize(source, None).is_ok()
}

use super::*;
use claim_labels::ClaimClauseKind;

/// Modules brought into scope by full library paths, before declaration
/// parsing. Expansion can replace a qualified resource with its bare name,
/// so it must preserve this part of the original file's library context.
pub(super) fn library_path_modules(source: &str) -> Result<BTreeSet<&'static str>, ClickError> {
    let (tokens, positions) = tokenizer::tokenize(source, None)?;
    names::resolve_library_paths(tokens, positions, None).map(|resolved| resolved.path_modules)
}

#[derive(Clone, Debug)]
pub(super) struct QualifiedCObject {
    pub expression: ProgramExpression,
    pub address: Option<ProgramExpression>,
    pub declaration: StorageDeclaration,
    pub ambiguous: bool,
}

impl QualifiedCObject {
    fn struct_name(&self) -> Option<&'static str> {
        let StorageDeclaration::Complete(ty) = self.declaration else {
            return None;
        };
        ty.array_leaf_type()
            .or_else(|| ty.pointee())
            .unwrap_or(ty)
            .struct_name()
    }
}

/// Click's recursive-descent proposition and contract-expression parsers use
/// the native stack once per syntactically nested parenthesis. Keep the
/// supported surface depth explicit and reject deeper input before recursive
/// parsing begins.
pub(super) const PARENTHESIS_NESTING_LIMIT: usize = 16;
pub(super) const MATCH_NESTING_LIMIT: usize = 16;
/// Braces and brackets also introduce recursive surface-parser frames. This
/// limit is deliberately separate from parentheses: a match expression is
/// already bounded independently, while nested theorem/proof blocks and
/// quantifier bodies share the ordinary structural budget.
pub(super) const STRUCTURAL_NESTING_LIMIT: usize = 32;
/// Conditional contract expressions recurse through both branch bodies. Keep
/// that expression-specific path on the same bounded structural budget as
/// quantifier and proof bodies instead of relying on the broad delimiter cap.
pub(super) const CONTRACT_IF_NESTING_LIMIT: usize = STRUCTURAL_NESTING_LIMIT;
/// Generic algebraic applications and datatype fields recurse through angle
/// brackets, which are not part of the delimiter preflight because they also
/// spell comparison operators. Keep that type-only recursion bounded here.
pub(super) const ALGEBRAIC_TYPE_NESTING_LIMIT: usize = STRUCTURAL_NESTING_LIMIT;
/// A final token-level backstop for delimiter nesting that is not owned by a
/// single recursive parser. The grammar-specific counters below use the
/// smaller structural limit; this larger bound keeps malformed or mixed
/// delimiter input from reaching an unguarded helper.
const DELIMITER_NESTING_LIMIT: usize = 128;
/// Operator chains create deeply nested boxed ASTs even though the precedence
/// loops themselves are iterative. Bound those chains before the first
/// over-deep node is constructed, keeping malformed source on a bounded-error
/// path and preserving the existing deep-certificate compatibility boundary.
pub(super) const EXPRESSION_CHAIN_LIMIT: usize = 512;
const UNARY_NESTING_LIMIT: usize = 64;
/// Sequential value bindings are parsed iteratively so this limit bounds the
/// resulting contract-expression chain without consuming parser stack.
pub(super) const CONTRACT_LET_CHAIN_LIMIT: usize = 128;
/// A value binding whose initializer contains another value binding remains
/// recursive, so keep that separate nesting path deliberately small.
const CONTRACT_LET_RECURSION_LIMIT: usize = 8;

/// `guarded_by` associated a resource with a mutex field by declaration. A
/// mutex's protected resource now comes from its checked initialization, so
/// the spelling is refused with that direction.
const RETIRED_CLOSE_INVARIANTS: &str = "`close_invariants` is retired: a `maintain` script closes the loop's invariants and `decreases` when it reaches the back edge, as a function proof closes its `ensures` at the exit, each by `close()`; prove one that needs help with `have <invariant> by { ... }` before the back edge";
const RETIRED_GUARDED_BY: &str = "`guarded_by` is retired: a mutex protects the resource its checked `pthread_mutex_init` step deposits, so remove the clause and pass the resource to that step";
/// The output pattern a call step may bind. The single-name form is kept as a
/// compatibility spelling for calls with exactly one produced instance or a
/// scalar result.
enum CallOutputPattern {
    Single(String),
    Named(Vec<(String, String)>),
}

/// [`parse_for_target`] under the default target, for tests.
#[cfg(test)]
pub(super) fn parse(source: &str) -> Result<ClickFile, ClickError> {
    parse_for_target(source, crate::languages::c::target::CTarget::SUPPORTED)
}

/// [`parse`] under a selected C target, which fixes plain `char`.
pub(super) fn parse_for_target(
    source: &str,
    target: crate::languages::c::target::CTarget,
) -> Result<ClickFile, ClickError> {
    let mut parser =
        Parser::new(source).map_err(|error| error.with_kind(ClickErrorKind::Syntax))?;
    parser.plain_char = Some(target.plain_char());
    parser.int64_t_rank = target.int64_t_rank();
    parser.parse_file()
}

/// Source-language metadata for one function: its execution identity and the
/// automatic-local layouts a sidecar cannot infer from its signature.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(in crate::surface) struct FunctionLocals {
    /// Exact C execution identity; absent when the source spelling is ambiguous.
    pub(in crate::surface) execution_name: Option<String>,
    /// The declared type, when all declarations with this spelling agree.
    pub(in crate::surface) types: std::sync::Arc<BTreeMap<String, InterfaceType>>,
    /// The locals of reference type, which a proof names by their referent
    /// as it names a reference parameter.
    pub(in crate::surface) references: std::sync::Arc<BTreeSet<String>>,
    /// For a Rust function, the iterator each loop advances, by loop index.
    pub(in crate::surface) loop_iterators:
        Vec<Option<crate::languages::interface::RustLoopIterator>>,
}

/// C declarations indexed from the selected source, independent of facts or execution.
#[derive(Clone, Default)]
pub(in crate::surface) struct SourceBindingIndex {
    declarations: BTreeMap<crate::kernel::LocalBindingId, SourceBindingInfo>,
    statics: BTreeMap<crate::kernel::StaticBindingId, SourceBindingInfo>,
    static_files: BTreeSet<Option<String>>,
    owners: BTreeMap<String, BTreeSet<Option<String>>>,
    sites: BTreeMap<(Option<String>, String, Vec<u32>, String), crate::kernel::LocalBindingId>,
    field_places: BTreeMap<String, BTreeMap<crate::kernel::BindingName, Vec<super::FieldPlace>>>,
}
impl SourceBindingIndex {
    fn info(&self, binding: &crate::kernel::BindingName) -> Option<&SourceBindingInfo> {
        match binding {
            crate::kernel::BindingName::ReferenceCarrier(referent) => self.info(referent),
            crate::kernel::BindingName::Local(id) => self.declarations.get(id),
            crate::kernel::BindingName::Static(id) => self.statics.get(id),
            crate::kernel::BindingName::Named(_)
            | crate::kernel::BindingName::ContractResult
            | crate::kernel::BindingName::ContractException
            | crate::kernel::BindingName::Generated(_) => None,
        }
    }
}

#[derive(Clone, Default)]
struct SourceBindingInfo {
    ty: Option<ProgramType>,
}

impl SourceBindingInfo {
    fn struct_name(&self) -> Option<&'static str> {
        let ty = self.ty?;
        ty.pointee()
            .or_else(|| ty.array_leaf_type())
            .unwrap_or(ty)
            .struct_name()
    }

    fn aggregate(&self) -> bool {
        self.ty.is_some_and(ProgramType::is_aggregate)
    }
}

/// A definition keeps its own signature even when the unqualified name is ambiguous.
#[derive(Clone)]
pub(in crate::surface) struct QualifiedFunction {
    pub(in crate::surface) execution: String,
    pub(in crate::surface) signature: Option<crate::kernel::CallbackSignature>,
}

/// The program facts a sidecar is parsed against: its struct and union
/// layouts, and by function, the objects a contract may name and the locals
/// that are memory-backed.
#[derive(Clone, Default)]
pub(in crate::surface) struct ProgramLayouts {
    pub(in crate::surface) rust_binding_conversions:
        std::sync::Arc<BTreeSet<crate::kernel::RustObjectConversion>>,
    pub(in crate::surface) cpp_binding_conversions:
        std::sync::Arc<BTreeSet<crate::kernel::CppObjectConversion>>,
    pub(in crate::surface) reference_binding_functions:
        BTreeMap<String, crate::languages::interface::ImportedFunction>,
    pub(in crate::surface) local_bindings: std::sync::Arc<SourceBindingIndex>,
    pub(in crate::surface) string_literal_values:
        std::sync::Arc<BTreeMap<crate::kernel::StringLiteralId, ProgramValue>>,
    pub(in crate::surface) string_literal_owners:
        std::sync::Arc<BTreeMap<String, BTreeSet<Option<String>>>>,
    /// A C definition's execution name, indexed by translation unit and source spelling.
    pub(in crate::surface) qualified_functions: BTreeMap<(String, String), QualifiedFunction>,
    /// By C source spelling, the function a contract's `&name` addresses:
    /// its execution name and declared signature. `None` where translation
    /// units declare the spelling differently, so `&name` names no one function.
    pub(in crate::surface) function_addresses:
        BTreeMap<String, Option<(String, crate::kernel::CallbackSignature)>>,
    pub(in crate::surface) program_object_names: BTreeMap<String, std::sync::Arc<BTreeSet<String>>>,
    /// By function, the block-scope locals among its program objects: names
    /// a contract clause reads only at a point of the body, under `at(...)`.
    pub(in crate::surface) local_object_names: BTreeMap<String, std::sync::Arc<BTreeSet<String>>>,
    pub(in crate::surface) c_library_names_by_function:
        BTreeMap<String, std::sync::Arc<BTreeSet<String>>>,
    /// Native declarations that can supply a const library value, with a
    /// stable symbol index for this set of translation units.
    pub(in crate::surface) c_library_globals:
        std::sync::Arc<BTreeMap<String, (syntax::CGlobal, u64)>>,
    /// The other members of each function's recursive C component, for the
    /// functions in a component of two or more. An expression `decreases`
    /// measure ranks calls to these functions too.
    pub(in crate::surface) recursion_peers: BTreeMap<String, Vec<String>>,
    pub(in crate::surface) struct_layouts:
        BTreeMap<String, crate::languages::interface::RecordLayout>,
    pub(in crate::surface) union_layouts: BTreeMap<String, syntax::CUnionLayout>,
    /// The `_Bool` globals each function's contract may name.
    pub(in crate::surface) boolean_objects: BTreeMap<String, BTreeSet<String>>,
    /// Declared record and array storage addressable in each function.
    pub(in crate::surface) object_declarations:
        BTreeMap<String, BTreeMap<String, StorageDeclaration>>,
    /// By translation unit, the globals and function statics a contract may
    /// name, `name` or `function::name`.
    pub(in crate::surface) qualified_objects:
        BTreeMap<String, BTreeMap<String, parser::QualifiedCObject>>,
    /// Each function's local declarations by source spelling.
    pub(in crate::surface) function_locals: BTreeMap<String, FunctionLocals>,
    /// The signedness the program's C target gives plain `char`. `None` for
    /// a program with no C target, where spelling plain `char` is refused.
    pub(in crate::surface) plain_char: Option<syntax::PlainChar>,
    /// The rank the program's C target gives `int64_t` and `uint64_t`;
    /// `None` reads them as `long`.
    pub(in crate::surface) int64_t_rank: Option<LongRank>,
    /// The language of a prepared program's import, which decides the
    /// sidecar's spelling where its `verifying` path does not: a C++ import
    /// may verify a `.h` header.
    pub(in crate::surface) language: Option<SourceLanguage>,
    /// The Click library modules the program's C declarations bring, such
    /// as `click::c::string` for a declared `memcpy`.
    pub(in crate::surface) library_modules: BTreeSet<&'static str>,
    /// The `extern` contracts the C front end writes for functions it
    /// introduces, such as the fixed-arity function of each `snprintf`
    /// format, parsed after the sidecar's own declarations.
    pub(in crate::surface) frontend_contracts: String,
    /// Each closure's captured variables, by the closure's function name.
    /// A sidecar head names only the closure's own parameters; the captures
    /// lead its signature, so its contract reads them by name.
    pub(in crate::surface) closure_captures: BTreeMap<String, Vec<FunctionParameter>>,
    /// Each C++ override with the virtual method it overrides, by their
    /// sidecar names: the override inherits that method's interface.
    pub(in crate::surface) virtual_overrides: Vec<(String, String)>,
    /// The Rust functions the import has bodies of, a trait's default methods
    /// among them.
    pub(in crate::surface) rust_bodies: BTreeSet<String>,
    /// Each verified definition returning a loan, with the library
    /// operation that specifies the resources of that loan.
    pub(in crate::surface) rust_returned_loans:
        BTreeMap<String, crate::languages::rust::LoanInterface>,
    /// Methods that a C++ call invokes through their virtual interface.
    pub(in crate::surface) virtual_dispatches: BTreeSet<String>,
    /// Each instance of a generic Rust function the import declares, with
    /// the generic function, the instance's parameter and result types, and
    /// its parameters' names as a head writes them: it has the generic
    /// function's contract at those types.
    pub(in crate::surface) rust_generic_instances: Vec<GenericInstance>,
    /// Concrete types whose compiler-provided destructor uses a generic contract.
    pub(in crate::surface) rust_destructor_instances:
        Vec<crate::languages::rust::names::RustDestructor>,
    /// The C++ declarations that share a path, as overloads do, by the
    /// importer name of that path: a head there selects one by signature.
    pub(in crate::surface) cpp_overloads: BTreeMap<String, Vec<CppOverload>>,
    pub(in crate::surface) cpp_signatures: cpp_syntax::DeclarationSignatures,
    /// The instances of each generic crate trait the import declares an
    /// interface of, by the trait's importer name.
    pub(in crate::surface) rust_trait_instances: BTreeMap<String, BTreeSet<Vec<String>>>,
    /// The type of each crate enum a Rust import's signatures take or
    /// return, by its name: a sidecar signature names it as Rust does.
    pub(in crate::surface) rust_enums: crate::languages::rust::EnumInstances,
    /// The type parameters each imported Rust function bounds by `Copy`.
    pub(in crate::surface) rust_copy_parameters: BTreeMap<String, BTreeSet<String>>,
    pub(in crate::surface) rust_enum_types: BTreeMap<String, crate::kernel::TypeParameterName>,
    /// Each C++ function's calls of methods on a receiver that may be an
    /// object of a derived class, by sidecar names: the function called, and
    /// the reference parameter the receiver is, or `None` for `this`.
    pub(in crate::surface) receiver_calls:
        BTreeMap<String, Vec<crate::languages::interface::CppReceiverCall>>,
    /// The layout name of each C++ record a head spells otherwise, by that
    /// spelling: `Stored<long long>` is `Stored__long_long`.
    pub(in crate::surface) record_spellings: BTreeMap<String, String>,
    /// The typedef names of the verified C sources a function head may
    /// write, with their types.
    pub(in crate::surface) c_typedefs: BTreeMap<String, syntax::CHeadTypedef>,
}

/// An instance of a generic function the import declares: its name, the
/// generic function's, its parameter and result types, its parameters'
/// names as a head writes them, and whether a method's receiver is `const`.
pub(in crate::surface) type GenericInstance = (
    String,
    String,
    Vec<InterfaceType>,
    InterfaceType,
    Vec<String>,
    bool,
);

/// Gives each generic function's instance the sidecar does not state the
/// generic function's contract at its types, and each that implements a trait
/// method, by `implementations`, the interface it must refine. Reads each
/// block once and looks the rest up by name.
fn complete_generic_instances(
    instances: Vec<GenericInstance>,
    implementations: &BTreeMap<String, String>,
    imported: &BTreeMap<&str, &FunctionBlock>,
    function_blocks: &mut Vec<FunctionBlock>,
    override_contracts: &mut BTreeMap<OverrideImplementation, ContractDefinition>,
) -> Result<(), ClickError> {
    let mut stated = BTreeMap::new();
    let mut defined = BTreeMap::new();
    for (index, block) in function_blocks.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        let name = block.signature().name().to_string();
        if !block.is_external() {
            defined.entry(name.clone()).or_insert(index);
        }
        stated.entry(name).or_insert(index);
    }
    for (instance, generic, parameter_types, return_type, _, _) in instances {
        crate::instrumentation::record_deterministic_work(1);
        let written = stated.get(&instance).copied();
        let interface = implementations.get(&instance);
        let index = if let Some(index) = written {
            index
        } else if let Some(&generic_index) = defined.get(&generic) {
            let alias = function_blocks[generic_index]
                .generic_instance_alias(&instance, &parameter_types, return_type)
                .map_err(|message| ClickError::new(message).at_declaration(&generic))?;
            function_blocks.push(alias);
            stated.insert(instance.clone(), function_blocks.len() - 1);
            function_blocks.len() - 1
        } else {
            // An imported module's implementation answers to an instance
            // block here or in another import, which that module could not
            // read.
            if let Some(mut contract) = interface
                .and_then(|name| match stated.get(name) {
                    Some(&index) => Some(&function_blocks[index]),
                    None => imported.get(name.as_str()).copied(),
                })
                .zip(imported.get(instance.as_str()))
                .and_then(|(interface, implementation)| {
                    interface.on_override_receiver(implementation, "self")
                })
            {
                contract.split_ensured_conjunctions();
                override_contracts.insert(OverrideImplementation(instance), contract);
            }
            continue;
        };
        // A generic trait implementation's method at an instance's types
        // answers to that instance's interface, read on its receiver. One
        // whose object carries state has it written out already.
        let Some(interface) = interface else {
            continue;
        };
        let implementation = OverrideImplementation(instance);
        if let Some(contract) = override_contracts.get_mut(&implementation) {
            contract.split_ensured_conjunctions();
            continue;
        }
        let interface_block = |name: &str| {
            stated
                .get(name)
                .map(|&index| &function_blocks[index])
                .or_else(|| imported.get(name).copied())
        };
        if let Some(mut contract) = interface_block(interface)
            .and_then(|interface| interface.on_override_receiver(&function_blocks[index], "self"))
        {
            contract.split_ensured_conjunctions();
            override_contracts.insert(implementation, contract);
        }
        // What the generic method inherits, which its proof establishes,
        // holds at every type; the instance's own clauses are checked.
        if written.is_some()
            && let Some(inherited) = implementations
                .get(&generic)
                .and_then(|name| interface_block(name))
        {
            let inherited = inherited
                .generic_instance_alias(inherited.signature().name(), &parameter_types, return_type)
                .map_err(|message| ClickError::new(message).at_declaration(&generic))?;
            function_blocks[index]
                .inherit_interface(&inherited, "the trait's interface")
                .map_err(|message| ClickError::new(message).at_declaration(&generic))?;
        }
    }
    Ok(())
}

/// One of the C++ declarations that share a path: its importer name,
/// whether a method's receiver is `const`, and its parameters' types after
/// the receiver. A head at the path names the one whose constness and
/// parameter types it writes.
#[derive(Clone, Debug)]
pub(in crate::surface) struct CppOverload {
    pub(in crate::surface) name: String,
    pub(in crate::surface) constant: bool,
    pub(in crate::surface) parameters: Vec<InterfaceType>,
}

/// A braced proof block as the parser read it: the positions of its braces
/// and of the first token of each tactic in it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::surface) struct ProofBlockSpan {
    pub(in crate::surface) open: SourcePosition,
    pub(in crate::surface) close: SourcePosition,
    pub(in crate::surface) tactics: Vec<SourcePosition>,
}

/// A proof written as one tactic without braces, `by T(args);`, as the
/// parser read it: the positions of the tactic's first and last tokens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::surface) struct ImplicitProofSpan {
    pub(in crate::surface) first: SourcePosition,
    pub(in crate::surface) last: SourcePosition,
}

/// A proof clause as the parser read it: `by` and the proof after it, or the
/// `;` of a clause left to its default proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::surface) struct ProofClauseSpan {
    /// The `by`, or the default clause's `;`.
    pub(in crate::surface) start: SourcePosition,
    /// The clause's last token: the `}` or `;` that ends its proof, or the
    /// default clause's `;`.
    pub(in crate::surface) last: SourcePosition,
    /// The keyword the clause proves, where its reader named one: a loop's
    /// `initialize` or `maintain`.
    pub(in crate::surface) owner: Option<SourcePosition>,
}

/// Where the parser read a declaration's clauses: the brace that opens them,
/// and the first token of each written claim clause (`ensures`, `owns` or
/// `produces`, in source order). It records where the declaration was read,
/// not what it declares, so it never makes two declarations unequal.
#[derive(Clone, Debug, Default)]
pub struct DeclarationBody {
    /// The first token of the declared name.
    pub(in crate::surface) name: Option<SourcePosition>,
    /// The `by` of a function's grouped proof.
    pub(in crate::surface) grouped_proof: Option<SourcePosition>,
    pub(in crate::surface) open: Option<SourcePosition>,
    /// The brace that closes the clauses.
    pub(in crate::surface) close: Option<SourcePosition>,
    pub(in crate::surface) clauses: Vec<Option<SourcePosition>>,
    /// The first token of each written requirement clause (`requires`,
    /// `owns`, `views`, `consumes`), in the order written: the clauses
    /// `FunctionBlock::requirement_source_clauses` counts.
    pub(in crate::surface) requirement_clauses: Vec<Option<SourcePosition>>,
    /// The `exceptional` token of each `exceptional ensures` clause.
    pub(in crate::surface) exceptional_clauses: Vec<Option<SourcePosition>>,
    /// The unbraced one-tactic proofs read inside the declaration.
    pub(in crate::surface) implicit_proofs: Vec<ImplicitProofSpan>,
    /// The proof clauses read inside the declaration and its grouped proof.
    pub(in crate::surface) proof_clauses: Vec<ProofClauseSpan>,
}

impl PartialEq for DeclarationBody {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for DeclarationBody {}

/// Where the parser read a file's proofs, in that file's own text. Like
/// [`DeclarationBody`], it records where the file was read, not what it
/// declares, so it never makes two files unequal.
#[derive(Clone, Debug, Default)]
pub(in crate::surface) struct SourceSpans {
    pub(in crate::surface) proof_blocks: Vec<ProofBlockSpan>,
    pub(in crate::surface) proof_clauses: Vec<ProofClauseSpan>,
    pub(in crate::surface) implicit_proofs: Vec<ImplicitProofSpan>,
}

impl PartialEq for SourceSpans {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for SourceSpans {}

/// Where the parser reads `source`'s proofs.
#[cfg(test)]
pub(in crate::surface) fn parsed_source_spans(
    source: &str,
    layouts: ProgramLayouts,
) -> Result<SourceSpans, ClickError> {
    let mut parser = Parser::with_program_layouts(source, layouts, None)?;
    parser.plain_char = Some(crate::languages::c::target::CTarget::SUPPORTED.plain_char());
    Ok(SourceSpans::clone(
        parser.parse_file_items(&[])?.source_spans(),
    ))
}

#[cfg(test)]
pub(super) fn parse_with_layouts_and_aggregate_objects(
    source: &str,
    layouts: ProgramLayouts,
) -> Result<ClickFile, ClickError> {
    parse_with_interface_catalog(source, layouts, "")
}

pub(super) fn parse_with_interface_catalog(
    source: &str,
    mut layouts: ProgramLayouts,
    library_contracts: &str,
) -> Result<ClickFile, ClickError> {
    let contracts = layouts.take_interface_catalog(library_contracts);
    Parser::with_program_layouts_and_catalog(
        source,
        layouts,
        None,
        contracts.as_deref(),
        &ObjectModels::default(),
    )?
    .parse_file()
}

impl ProgramLayouts {
    pub(super) fn take_interface_catalog(&mut self, library: &str) -> Option<String> {
        let frontend = std::mem::take(&mut self.frontend_contracts);
        match (library, frontend.is_empty()) {
            ("", true) => None,
            ("", false) => Some(frontend),
            (library, true) => Some(library.to_string()),
            (library, false) => Some(format!("{library}\n{frontend}")),
        }
    }
}

/// Whether a Click source declares only definitions for importers:
/// imports, the `arithmetic` directive, specification types, predicates,
/// pure functions, and resources, with no `verifying` or `target` source, no `runtime`, no theorem, no
/// named contract, and no C function proof. Such a module has no claim of
/// its own to verify; it is checked where it is imported, in the importer's
/// C layouts. Anything this scan does not recognize (including a source that
/// does not tokenize) counts as an entry, so a module is never skipped by
/// mistake for a file that owns a proof.
pub(super) fn declares_only_definitions(source: &str, interface: bool) -> bool {
    let Ok((tokens, _)) = tokenizer::tokenize(source, None) else {
        return false;
    };
    if interface {
        // A theorem with a proof still owns a claim. Keep invalid body
        // selections visible to the parser even without an importer.
        return !tokens.iter().any(|token| {
            matches!(token, Token::Ident(word)
            if matches!(word.as_str(), "by" | "verify" | "verifying" | "termination" | "tactic"))
        });
    }
    let mut depth = 0_usize;
    let mut item_start = true;
    for token in &tokens {
        match token {
            Token::LBrace | Token::LParen | Token::LBracket => {
                item_start = false;
                depth += 1;
            }
            Token::RBrace | Token::RParen | Token::RBracket => {
                let Some(inner) = depth.checked_sub(1) else {
                    return false;
                };
                depth = inner;
                item_start = depth == 0 && *token == Token::RBrace;
            }
            Token::Semicolon if depth == 0 => item_start = true,
            Token::Ident(name) if depth == 0 && item_start => {
                if !matches!(
                    name.as_str(),
                    "import"
                        | "arithmetic"
                        | "spec"
                        | "predicate"
                        | "function"
                        | "resource"
                        | "abstract"
                        | "authorized"
                ) {
                    return false;
                }
                item_start = false;
            }
            _ if depth == 0 && item_start => return false,
            _ => {}
        }
    }
    true
}

/// Parses file items under the default target, for tests.
#[cfg(test)]
pub(super) fn parse_file_items(source: &str) -> Result<ClickFile, ClickError> {
    let mut parser =
        Parser::new(source).map_err(|error| error.with_kind(ClickErrorKind::Syntax))?;
    parser.plain_char = Some(crate::languages::c::target::CTarget::SUPPORTED.plain_char());
    parser.parse_file_items(&[])
}

/// The bare item parser skips declaration expansion. A test that validates
/// or verifies the resulting file needs the standard bound catalog too.
#[cfg(test)]
pub(super) fn parse_file_items_with_library(source: &str) -> Result<ClickFile, ClickError> {
    let mut file = parse_file_items(source)?;
    let standard = super::validation::file_library(&file)?
        .exported_bounds
        .clone();
    std::sync::Arc::make_mut(&mut file.bounds).attach_standard_for_test(standard);
    Ok(file)
}

/// Parses file items as a library module reads them, for tests that state a
/// library declaration: its arithmetic keeps its native reading, which is the
/// one its kernel axiom states.
#[cfg(test)]
pub(super) fn parse_library_file_items(source: &str) -> Result<ClickFile, ClickError> {
    let mut parser = Parser::with_program_layouts(
        source,
        ProgramLayouts::default(),
        Some(&crate::source::SourceContainer::new(
            "library/test.click",
            0,
        )),
    )
    .map_err(|error| error.with_kind(ClickErrorKind::Syntax))?;
    parser.plain_char = Some(crate::languages::c::target::CTarget::SUPPORTED.plain_char());
    parser.parse_file_items(&[])
}

pub(in crate::surface) enum ImportedCallee<'a> {
    Function(&'a FunctionBlock),
    ReferenceBinding(
        &'a crate::kernel::ReferenceBindingContract,
        &'a FunctionBlock,
    ),
    Tactic(&'a TacticDefinition),
    Contract(&'a ContractDefinition),
}

/// Object models contributed by a Click module. Their contracts retain the
/// source scope used to parse references when inherited by an implementation.
#[derive(Default)]
pub(super) struct ObjectModels {
    bound_names: BTreeSet<String>,
    cpp: BTreeMap<String, object_model::ObjectModel>,
    rust: BTreeMap<String, object_model::ObjectModel>,
    scopes: BTreeMap<String, std::sync::Arc<names::ReferenceScope>>,
}

impl ObjectModels {
    fn resource_instances(&self, imported: &Self) -> BTreeMap<String, BTreeSet<Vec<String>>> {
        let instances = self
            .cpp
            .values()
            .chain(imported.cpp.values())
            .chain(self.rust.values())
            .chain(imported.rust.values())
            .filter_map(object_model::ObjectModel::resource_instance);
        let mut families = BTreeMap::<String, BTreeSet<Vec<String>>>::new();
        for (family, arguments) in instances {
            families
                .entry(family.to_string())
                .or_default()
                .insert(arguments.to_vec());
        }
        families
    }

    pub(super) fn import(&mut self, models: &Self) {
        self.bound_names.extend(models.bound_names.iter().cloned());
        for (name, model) in &models.cpp {
            self.cpp
                .entry(name.clone())
                .and_modify(|existing| existing.import_methods(model))
                .or_insert_with(|| model.clone());
        }
        for (name, model) in &models.rust {
            self.rust
                .entry(name.clone())
                .and_modify(|existing| existing.import_methods(model))
                .or_insert_with(|| model.clone());
        }
        self.scopes.extend(models.scopes.clone());
    }
}

pub(super) fn parse_file_items_for_module(
    source: &str,
    identity: &str,
    line_offset: usize,
    imported_algebraic_types: &[AlgebraicTypeDefinition],
    imported_callees: &[ImportedCallee<'_>],
    imported_resources: &[&ResourceDefinition],
    imported_declarations: &[(names::DeclarationKind, String)],
    imported_integer_functions: &BTreeSet<String>,
    imported_proposition_functions: &BTreeSet<String>,
    imported_pointer_functions: &BTreeSet<String>,
    imported_signature_positions: &BTreeMap<String, SignaturePositions>,
    imported_c_library_values: BTreeMap<String, CLibraryValue>,
    layouts: ProgramLayouts,
    catalog: Option<&str>,
    imported_models: &ObjectModels,
) -> Result<(ClickFile, ObjectModels), ClickError> {
    let mut parser = Parser::with_program_layouts_and_catalog(
        source,
        layouts,
        Some(&crate::source::SourceContainer::new(identity, line_offset)),
        catalog,
        imported_models,
    )?;
    parser.symbols.import_declarations(imported_declarations)?;
    parser.c_library_values = imported_c_library_values;
    let imported_tactics = parser
        .symbols
        .imported_names(names::DeclarationKind::Tactic)
        .map(str::to_string)
        .collect::<Vec<_>>();
    parser.tactic_names.extend(imported_tactics);
    // An imported `-> Integer` result is an exact Integer operand, as a
    // local one is.
    parser
        .integer_function_names
        .extend(imported_integer_functions.iter().cloned());
    parser
        .proposition_function_names
        .extend(imported_proposition_functions.iter().cloned());
    // An imported pointer result has only a C meaning, as a local one has.
    parser
        .pointer_result_functions
        .extend(imported_pointer_functions.iter().cloned());
    parser.signature_positions.extend(
        imported_signature_positions
            .iter()
            .map(|(name, positions)| (name.clone(), positions.clone())),
    );
    for callee in imported_callees {
        parser.current_reference_binding = None;
        let (named_contract, block) = match callee {
            ImportedCallee::ReferenceBinding(contract, block) => {
                parser.current_reference_binding = Some((*contract).clone());
                (false, *block)
            }
            ImportedCallee::Function(block) => (false, *block),
            ImportedCallee::Tactic(tactic) => (false, tactic.function_block()),
            ImportedCallee::Contract(definition) => {
                parser.contract_parameter_types.insert(
                    definition.name().to_string(),
                    spec_parameter_types(definition.function_block().signature().parameters()),
                );
                parser.contract_proof_bindings.insert(
                    definition.name().to_string(),
                    definition.proof_parameters.clone().unwrap_or_default(),
                );
                (true, definition.function_block())
            }
        };
        parser.in_contract_definition = named_contract;
        if named_contract {
            parser
                .contract_resource_binders
                .entry(block.signature().name().to_string())
                .or_default();
        }
        let parameters = block
            .signature()
            .parameters()
            .iter()
            .map(|parameter| parameter.name().to_string())
            .collect::<Vec<_>>();
        // A `let` value parameter is mapped by its own name, as the
        // importing file's callee would be.
        if !named_contract {
            let witnesses = &parameters[parameters.len() - block.witness_count()..];
            for name in witnesses {
                parser
                    .callee_resource_binders
                    .entry(block.signature().name().to_string())
                    .or_default()
                    .insert(name.clone(), Parser::value_parameter_callee_binder());
            }
        }
        for requirement in block.requires() {
            if let Requirement::Resource(resource) = requirement {
                parser.record_callee_resource_binder(
                    block.signature().name(),
                    resource,
                    &parameters,
                    CalleeResourceBinderKind::Supplied,
                );
            }
        }
        for ensure in block.ensures() {
            if !ensure.borrowed()
                && let Ensure::Resource(resource) = ensure.ensure()
            {
                parser.record_callee_resource_binder(
                    block.signature().name(),
                    resource,
                    &parameters,
                    CalleeResourceBinderKind::Produced,
                );
            }
        }
    }
    parser.in_contract_definition = false;
    parser.current_reference_binding = None;
    for definition in imported_resources {
        parser
            .declared_resource_fields
            .insert(definition.name().to_string(), definition.fields().to_vec());
        if let Some(body) = definition.composite_body() {
            parser.record_resource_outputs(definition.name(), body);
        }
    }
    for definition in imported_algebraic_types {
        parser.index_variant_parameters(definition);
        for variant in definition.variants() {
            parser.algebraic_variant_fields.insert(
                (definition.name().to_string(), variant.name().to_string()),
                variant.fields().to_vec(),
            );
        }
    }
    let file = parser.parse_file_items(imported_callees)?;
    let mut models = parser.object_models;
    if !models.cpp.is_empty() || !models.rust.is_empty() {
        models.scopes.insert(
            identity.to_string(),
            parser.symbols.into_reference_scope().into(),
        );
    }
    Ok((file, models))
}

/// Whether `name` names a built-in tactic or proof form that
/// a user-defined tactic may not shadow.
fn is_builtin_tactic_spelling(name: &str) -> bool {
    matches!(name, "by" | "sorry")
        || removed_tactic_refusal(name).is_some()
        || crate::surface::PUBLIC_TACTIC_FORMS
            .iter()
            .any(|form| form.builtin_name == Some(name))
}

/// Turn the default `have P;` simplification into the same one-step script
/// as an explicit `have P by close();`. Out of line to keep recursive frames small.
#[inline(never)]
fn have_proof_as_written_in_full(proof: SourceProof) -> SourceProof {
    if proof == SourceProof::Tactic(SmartTactic::Solve) {
        SourceProof::Script(vec![ProofTactic::Solve])
    } else {
        proof
    }
}

/// The refusal of a removed tactic spelling, naming what replaced it.
fn removed_tactic_refusal(name: &str) -> Option<&'static str> {
    Some(match name {
        "both" => "`both` is retired: write `all { P => { ... } Q => { ... } }`",
        "open" => "`open` is now `with`; write `with(resource) { ... }`",
        "known" | "solve" | "assumption" => {
            "this tactic is retired: write `close()`, or `deduce(...)` to list premises"
        }
        "auto" => {
            "`auto()` is removed: a `by auto();` proof is the omitted proof, so delete it, and a written `auto();` is `close();`"
        }
        "arithmetic" => {
            "`arithmetic()` is now `deduce(...)`, which closes the goal from only the listed premises; `arithmetic()` with no list is `deduce()`"
        }
        "execute_until" => "`execute_until` is now `step_until`",
        "execute" => {
            "`execute()` is removed: end the script and its implicit tail runs the C that is left and closes every goal, or step to function exit with `step_until(function.exit)` to work there"
        }
        _ => return None,
    })
}

/// The place `pointer` is the written address of: `i` for `&i` and for
/// `(&i) as (T *)`.
fn written_address(pointer: &ProgramExpression) -> Option<&ProgramExpression> {
    match pointer {
        ProgramExpression::Cast { expression, .. } => written_address(expression),
        ProgramExpression::AddressOf(place) => Some(place),
        _ => None,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Token {
    /// The input view carried into the loan of a generated shared pack.
    SharedObjectView,
    /// A library view label local to the returned loan. The label is
    /// distinct from the getter's parameters and authored view names.
    RustLoanSource(String),
    /// An intact move through a compiler-identified forwarding body.
    RustLoanMove,
    /// A private composite family selected by a shared Rust binding.
    RustSharedReferenceLoan(std::sync::Arc<crate::kernel::RustObjectConversion>),
    /// Frontend-only marker for a C++ method’s virtual interface.
    CppVirtualInterface,
    OverrideContract,
    RefinementClaim(std::sync::Arc<RefinementClaimOrigin>),
    ReferenceBindingContract(std::sync::Arc<crate::kernel::ReferenceBindingContract>),
    Ident(String),
    Number(u32),
    // Keep literal metadata shared so adding Rust forms does not enlarge
    // every token in C and C++ sidecars too.
    RustInteger(std::sync::Arc<rust_literals::IntegerLiteral>),
    BigNumber(String),
    UnsuffixedInt64(i64),
    UnsuffixedUInt64(u64),
    UInt8Number(u8),
    UInt32Number(u32),
    Int64Number(i64),
    Int64MinimumMagnitude,
    UInt64Number(u64),
    CharLiteral(u8),
    /// A Rust lifetime, `'a`, by its name without the quote.
    Lifetime(String),
    String(String),
    ByteString(std::sync::Arc<[u8]>),
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    Colon,
    ColonColon,
    Comma,
    Semicolon,
    Dot,
    DotDot,
    Arrow,
    Equal,
    FatArrow,
    EqualEqual,
    BangEqual,
    LessThan,
    LessEqual,
    ShiftLeft,
    GreaterThan,
    GreaterEqual,
    ShiftRight,
    Plus,
    PlusPlus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Caret,
    Tilde,
    Pipe,
}

/// Diagnostics print a token as [`Token::describe`] spells it, never as its
/// Debug form.
impl std::fmt::Display for Token {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.describe())
    }
}

impl Token {
    fn continues_expression(&self) -> bool {
        matches!(
            self,
            Self::EqualEqual
                | Self::BangEqual
                | Self::LessThan
                | Self::LessEqual
                | Self::GreaterThan
                | Self::GreaterEqual
                | Self::Plus
                | Self::Minus
                | Self::Star
                | Self::Slash
                | Self::Percent
                | Self::ShiftLeft
                | Self::ShiftRight
                | Self::Amp
                | Self::Pipe
                | Self::Caret
                | Self::LBracket
                | Self::Arrow
                | Self::Dot
        )
    }

    /// A human-readable rendering for diagnostics, such as `` identifier `x` ``
    /// or `` `;` ``.
    fn describe(&self) -> String {
        match self {
            Self::Ident(name) => format!("identifier `{name}`"),
            Self::Number(value) => format!("number `{value}`"),
            Self::RustInteger(literal) => literal.describe(),
            Self::BigNumber(value) => format!("number `{value}`"),
            Self::UnsuffixedInt64(value) => format!("number `{value}`"),
            Self::UnsuffixedUInt64(value) => format!("number `{value}`"),
            Self::UInt8Number(value) => format!("uint8 number `{value}u8`"),
            Self::UInt32Number(value) => format!("uint32 number `{value}u32`"),
            Self::Int64Number(value) => format!("int64 number `{value}i64`"),
            Self::Int64MinimumMagnitude => {
                "int64 minimum magnitude `9223372036854775808i64`".into()
            }
            Self::UInt64Number(value) => format!("uint64 number `{value}u64`"),
            Self::CharLiteral(value) => {
                format!("character literal `{}`", (*value as char).escape_default())
            }
            Self::Lifetime(name) => format!("lifetime `'{name}`"),
            Self::String(value) => format!("string literal `\"{value}\"`"),
            Self::ByteString(_) => "byte string literal".to_string(),
            other => format!("`{}`", other.spelling()),
        }
    }

    fn spelling(&self) -> &'static str {
        match self {
            Self::Ident(_)
            | Self::Number(_)
            | Self::RustInteger(_)
            | Self::BigNumber(_)
            | Self::UnsuffixedInt64(_)
            | Self::UnsuffixedUInt64(_)
            | Self::UInt8Number(_)
            | Self::UInt32Number(_)
            | Self::Int64Number(_)
            | Self::Int64MinimumMagnitude
            | Self::UInt64Number(_)
            | Self::CharLiteral(_)
            | Self::Lifetime(_)
            | Self::String(_)
            | Self::ByteString(_) => "",
            Self::SharedObjectView => "shared object view",
            Self::RustLoanSource(_) => "returned loan source",
            Self::RustLoanMove => "produces",
            Self::RustSharedReferenceLoan(_) => "Rust shared reference loan",
            Self::CppVirtualInterface => "virtual method interface",
            Self::OverrideContract => "implementation interface",
            Self::RefinementClaim(_) => "inherited contract clause",
            Self::ReferenceBindingContract(_) => "reference binding contract",
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::Colon => ":",
            Self::ColonColon => "::",
            Self::Comma => ",",
            Self::Semicolon => ";",
            Self::Dot => ".",
            Self::DotDot => "..",
            Self::Arrow => "->",
            Self::Equal => "=",
            Self::FatArrow => "=>",
            Self::EqualEqual => "==",
            Self::BangEqual => "!=",
            Self::LessThan => "<",
            Self::LessEqual => "<=",
            Self::ShiftLeft => "<<",
            Self::GreaterThan => ">",
            Self::GreaterEqual => ">=",
            Self::ShiftRight => ">>",
            Self::Plus => "+",
            Self::PlusPlus => "++",
            Self::Minus => "-",
            Self::Star => "*",
            Self::Slash => "/",
            Self::Percent => "%",
            Self::Amp => "&",
            Self::Caret => "^",
            Self::Tilde => "~",
            Self::Pipe => "|",
        }
    }
}

/// A byte string denotes the ordinary structural list of its byte values.
fn byte_list_expression(bytes: &[u8]) -> SyntaxTerm {
    let algebraic_type = AlgebraicTypeApplication {
        rigid: false,
        name: "List".to_string(),
        arguments: vec![ClickType::Program(InterfaceType::UInt8)],
    };
    bytes.iter().rev().fold(
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type: algebraic_type.clone(),
            variant: "Nil".to_string(),
            arguments: Vec::new(),
        },
        |tail, byte| SyntaxTerm::AlgebraicConstructor {
            algebraic_type: algebraic_type.clone(),
            variant: "Cons".to_string(),
            arguments: vec![
                SyntaxTerm::ProgramExpression(ProgramExpression::value(crate::kernel::uint8(
                    u32::from(*byte),
                ))),
                tail,
            ],
        },
    )
}

type BinaryConstructor<T> = fn(Box<T>, Box<T>) -> T;

type BinaryOperator = (
    usize,
    BinaryConstructor<SyntaxTerm>,
    BinaryConstructor<CExpression>,
);

fn binary_operator(token: &Token) -> Option<BinaryOperator> {
    Some(match token {
        Token::Pipe => (1, SyntaxTerm::BitwiseOr, CExpression::BitwiseOr),
        Token::Caret => (2, SyntaxTerm::BitwiseXor, CExpression::BitwiseXor),
        Token::Amp => (3, SyntaxTerm::BitwiseAnd, CExpression::BitwiseAnd),
        Token::ShiftLeft => (4, SyntaxTerm::ShiftLeft, CExpression::ShiftLeft),
        Token::ShiftRight => (4, SyntaxTerm::ShiftRight, CExpression::ShiftRight),
        Token::Plus => (5, SyntaxTerm::Add, CExpression::Add),
        Token::Minus => (5, SyntaxTerm::Subtract, CExpression::Subtract),
        Token::Star => (6, SyntaxTerm::Multiply, CExpression::Multiply),
        Token::Slash => (6, SyntaxTerm::Divide, CExpression::Divide),
        Token::Percent => (6, SyntaxTerm::Remainder, CExpression::Remainder),
        _ => return None,
    })
}

fn contract_binary_operator(
    token: &Token,
    rust: bool,
) -> Option<(usize, BinaryConstructor<SyntaxTerm>)> {
    match token {
        Token::PlusPlus => Some((0, SyntaxTerm::SequenceConcat)),
        Token::ShiftLeft if rust => Some((4, SyntaxTerm::RustShiftLeft)),
        Token::ShiftRight if rust => Some((4, SyntaxTerm::RustShiftRight)),
        _ => binary_operator(token).map(|(level, term, _)| (level, term)),
    }
}

fn reduce_binary_expression<T>(values: &mut Vec<T>, constructor: BinaryConstructor<T>) {
    let right = values
        .pop()
        .expect("a parsed binary operator has a right operand");
    let left = values
        .pop()
        .expect("a parsed binary operator has a left operand");
    values.push(constructor(Box::new(left), Box::new(right)));
}

/// Whether `memory(base[i..j])` with this base reads back as a saved
/// descriptor whatever its bounds: a base spelled at a point (`at`, `old`)
/// or a recorded pointer source. A current base reads back only with
/// current bounds.
/// Whether a written cast of `operand` reads a value at another point: an
/// `old(...)` anywhere in it, or an `at(...)` other than of a recorded call
/// result or allocation. The parser refuses such an operand under a pointer
/// cast, so raising never spells one there.
pub(in crate::surface) fn cast_operand_reads_another_point(operand: &SyntaxTerm) -> bool {
    crate::surface::validation::contains_old_expression(operand)
        || (!Parser::is_recorded_pointer_source(operand)
            && crate::surface::validation::contains_at_expression(operand))
}

pub(in crate::surface) fn saved_memory_base_reads_back(base: &SyntaxTerm) -> bool {
    matches!(base, SyntaxTerm::At { .. } | SyntaxTerm::Old(_))
        || Parser::is_recorded_pointer_source(base)
}

/// A plain call can name a definition to unfold or be used as a proposition.
enum PropositionOrCall {
    Proposition(SyntaxProposition),
    Call(ClickFunctionApplication),
}

impl PropositionOrCall {
    fn into_proposition(self, parser: &Parser) -> SyntaxProposition {
        match self {
            Self::Proposition(proposition) => proposition,
            Self::Call(ClickFunctionApplication { name, arguments }) => {
                if parser.proposition_function_names.contains(&name) {
                    SyntaxProposition::Value(SyntaxTerm::Call { name, arguments })
                } else if parser.symbols.is_pure_function(&name) {
                    bool_truth(SyntaxTerm::Call { name, arguments })
                } else {
                    SyntaxProposition::PredicateCall { name, arguments }
                }
            }
        }
    }
}

struct Parser {
    reference_binding_functions: BTreeMap<String, crate::languages::interface::ImportedFunction>,
    reference_binding_layouts: BTreeMap<String, super::lowering::SourceExecutionLayout>,
    rust_binding_conversions: std::sync::Arc<BTreeSet<crate::kernel::RustObjectConversion>>,
    cpp_binding_conversions: std::sync::Arc<BTreeSet<crate::kernel::CppObjectConversion>>,
    current_reference_binding: Option<crate::kernel::ReferenceBindingContract>,
    reference_binding_binders:
        BTreeMap<crate::kernel::ReferenceBindingContract, BTreeMap<String, CalleeResourceBinder>>,
    reference_binding_function: Option<String>,
    checked_expansion_closers: BTreeSet<SourcePosition>,
    local_bindings: std::sync::Arc<SourceBindingIndex>,
    string_literal_values: std::sync::Arc<BTreeMap<crate::kernel::StringLiteralId, ProgramValue>>,
    string_literal_owners: std::sync::Arc<BTreeMap<String, BTreeSet<Option<String>>>>,
    /// The string literals named so far in the function block being read.
    named_string_literals: BTreeSet<crate::kernel::StringLiteralId>,
    /// The loop clause currently being read, including its phase proofs.
    /// Source-aware parsing can reject unbound values before proof execution.
    loop_name_context: Option<String>,
    /// Binders declared in quantified goals and range bodies. This set only
    /// recognizes their spelling; lowering and proof checking still enforce
    /// their availability at the point of use.
    loop_proof_value_names: crate::persistent::PersistentSet<String>,
    resource_parameters: BTreeMap<String, usize>,
    /// The declarations whose address the text read so far writes as a value.
    addressed_names: Vec<crate::kernel::BindingName>,
    program_object_names_by_function: BTreeMap<String, std::sync::Arc<BTreeSet<String>>>,
    local_object_names_by_function: BTreeMap<String, std::sync::Arc<BTreeSet<String>>>,
    c_library_names_by_function: BTreeMap<String, std::sync::Arc<BTreeSet<String>>>,
    c_library_names: Option<std::sync::Arc<BTreeSet<String>>>,
    c_library_globals: std::sync::Arc<BTreeMap<String, (syntax::CGlobal, u64)>>,
    c_library_values: BTreeMap<String, CLibraryValue>,
    in_pure_theorem: bool,
    /// While parsing laws, short calls name operations of this bound.
    bound_members: Option<bound_items::Members>,
    /// The type parameters `T` whose `sizeof(T)` the clause being read may
    /// name: those a pure theorem has a `T*` parameter for, in its statement.
    theorem_element_types: BTreeSet<String>,
    recursion_peers_by_function: BTreeMap<String, Vec<String>>,
    /// Click library modules the program's C declarations bring.
    implied_library_modules: BTreeSet<&'static str>,
    /// Whether this parser reads a Click library module, which never looks
    /// up the library's own declarations while the library is loading.
    library_module: bool,
    /// Whether this parser reads one of the Click library modules built into
    /// the verifier, by identity and text. Only these declare a primitive
    /// `type`, a bodyless `function` or an `axiom`: each is trusted, so a
    /// sidecar or a file that merely lives under `library/` cannot.
    library_primitives: bool,
    /// The theorems the file declares, which a citation by bare name names
    /// before any library theorem of that name. Empty in a library module.
    symbols: names::SymbolTable,
    source_aliases: BTreeMap<String, String>,
    ambiguous_default_source_aliases: BTreeMap<String, BTreeSet<String>>,
    qualified_functions: BTreeMap<(String, String), QualifiedFunction>,
    /// By C source spelling, the function a contract's `&name` addresses:
    /// its execution name and declared signature. `None` where translation
    /// units declare the spelling differently, so `&name` names no one function.
    function_addresses: BTreeMap<String, Option<(String, crate::kernel::CallbackSignature)>>,
    qualified_objects: Option<BTreeMap<String, BTreeMap<String, parser::QualifiedCObject>>>,
    /// Set while a `tactic` declaration's signature is parsed: the name
    /// follows directly, the parameters use Click's `name: type` spelling,
    /// and the implicit result is `void`.
    pending_tactic_signature: bool,
    /// The first token of the name the last parsed function signature
    /// declares.
    signature_name: Option<SourcePosition>,
    /// Every user-defined tactic declared so far in this file, so a proof
    /// can tell `name(args)` applying one from other syntax.
    tactic_names: BTreeSet<String>,
    contract_proof_bindings: BTreeMap<String, Vec<ResourceClause>>,
    /// The parameter types of each named contract. A proof that a function
    /// meets a contract reads the contract's parameters by name.
    contract_parameter_types: BTreeMap<String, BinderMap<InterfaceType>>,
    resource_ids: crate::kernel::ResourceBinderIds,
    /// The embedded interface can declare an optional deposit. A
    /// checked helper may only project from an existing input.
    deferred_types: bool,
    /// How many `at(point, ..)` expressions enclose the one being parsed.
    /// Inside one, a resource instance name whose block has ended names
    /// the instance the point's scope binds it to.
    at_depth: usize,
    /// Instances introduced by `let { slot: name } = unfold(parent)`. The slot's
    /// resource is declared by the parent's matched arm, which may not be
    /// parsed yet, so the recorded family is the parent's and every family
    /// comparison against these instances is left to declaration expansion.
    child_slot_identities: BTreeSet<crate::kernel::ResourceBinder>,
    in_resource_definition: bool,
    /// The fields of each resource declared so far, hidden ones included.
    declared_resource_fields: BTreeMap<String, Vec<ResourceFieldDefinition>>,
    /// Look up the declared type of a matched model field while parsing
    /// proof arms. Only the complete schema pass binds the access itself.
    resource_field_indices: BTreeMap<(String, String), usize>,
    /// The named child slots of each resource declared so far, across its
    /// unmatched body and every match arm, with the resource each owns when
    /// the arms agree ([`CompositeResourceBody::child_slot_resources`]). A
    /// `fold` may leave out a slot whose child is the in-scope resource of
    /// the same name.
    declared_resource_child_slots: BTreeMap<String, BTreeMap<String, Option<String>>>,
    declared_resource_witnesses: BTreeMap<String, BTreeSet<String>>,
    /// The language of the `verifying` sources. Rust admits a Rust
    /// signature (`fn name(a: T) -> T`).
    language: SourceLanguage,
    /// The signedness the selected C target gives plain `char`, or `None`
    /// where no C target applies; plain `char` is then refused.
    plain_char: Option<syntax::PlainChar>,
    /// The rank a function head's `int64_t` and `uint64_t` have on the
    /// target. Only heads keep a rank: see `exact_long_rank`.
    int64_t_rank: LongRank,
    /// Set while a function head is parsed. A head restates a C
    /// declaration, so it keeps the C type exactly, `long` apart from
    /// `long long`; a specification type elsewhere names a representation.
    exact_long_rank: bool,
    /// The parameters of the declaration being parsed that point at a value
    /// of an abstract type, `value: &T` or `p: *mut T`: `*value` is that
    /// value's whole object, `sizeof(T)` bytes.
    abstract_pointer_params: BTreeMap<String, crate::kernel::TypeParameterName>,
    /// The `Vec` parameters of the Rust signature being parsed, and
    /// `result` when it returns one: each reads `v.len()` and `v[i]`, through
    /// `*v` when the parameter is a reference (`true`).
    rust_vec_params: BTreeMap<String, bool>,
    /// The Rust types the signature being parsed gives its parameters, and
    /// `result`, as written: `==` on a value of a type that owns a cell
    /// through itself compares that cell's value too.
    rust_declared_values: BTreeMap<String, rust_reference_authority::DeclaredRustType>,
    /// The iterator each loop of the Rust function being parsed advances,
    /// by loop index: `loop(i).iter` names its state.
    rust_loop_iterators: Vec<Option<crate::languages::interface::RustLoopIterator>>,
    /// How many `loop` blocks enclose the text being parsed: inside one,
    /// `iter` is that loop's iterator.
    loop_block_depth: usize,
    /// The type of the `impl` block being parsed: its methods are the
    /// functions `Type_name`, and `self` is their receiver.
    rust_impl_type: Option<String>,
    /// The suffix a trait's type argument gives its methods' names, inside
    /// `impl Trait<Arg> for Type`: `MulAssign<u32>` names `Type_mul_assign_u32`.
    rust_impl_method_suffix: Option<String>,
    /// The module of the `impl` block being read, as the importer names
    /// it, when the block is an inherent one for a type named by a path.
    rust_impl_module: Option<String>,
    /// Qualified inherent methods indexed without the module of their impl.
    rust_inherent_methods: std::cell::OnceCell<BTreeMap<String, Option<String>>>,
    /// The crate trait the `impl` block being read implements, as the
    /// importer names it: its methods are `<Type as Trait>::name`.
    rust_impl_trait: Option<String>,
    rust_impl_destruct: bool,
    /// The crate trait whose `trait` block is being read: its methods are
    /// the interfaces `Trait::name`, external declarations of the methods
    /// a call through the trait reaches.
    rust_trait_interface: Option<String>,
    /// The type parameters of the Rust signature being parsed that a crate
    /// trait bounds, `T` of `<T: traits::Shape>`: a reference to one is a
    /// reference to a value of a type the function does not know.
    rust_trait_type_parameters: BTreeSet<String>,
    /// The type parameters of the generic `trait` block being read, `T` of
    /// `trait p::Scale<T>`: a value of one is an abstract value.
    rust_abstract_type_parameters: BTreeSet<String>,
    /// Those of them the current Rust head bounds by `Copy`.
    rust_copy_bounds: BTreeSet<String>,
    resource_bounds: bounds::ResourceBounds,
    /// See [`ProgramLayouts::rust_copy_parameters`].
    rust_copy_parameters: BTreeMap<String, BTreeSet<String>>,
    /// The generic Rust function instances the import declares, as the
    /// layouts give them.
    rust_generic_instances: Vec<GenericInstance>,
    /// The C++ overloads by their shared path, as the layouts give them.
    cpp_overloads: BTreeMap<String, Vec<CppOverload>>,
    cpp_signatures: cpp_syntax::DeclarationSignatures,
    /// The index of each `fn` token of a generic function's instance the
    /// parser wrote out: only these may name an instance.
    rust_written_instances: BTreeSet<usize>,
    /// The methods of generic C++ class templates' instances, which the
    /// sidecar does not write, each with its generic method: each is
    /// written out from its generic method.
    cpp_generic_instances: BTreeMap<String, String>,
    /// Each crate trait method implementation read, by name, with the
    /// interface it inherits.
    rust_trait_implementations: Vec<(String, String)>,
    /// Each crate trait method implementation the import declares, a generic
    /// one's instances included, with its interface.
    rust_declared_implementations: BTreeMap<String, String>,
    /// See [`ProgramLayouts::rust_bodies`].
    rust_bodies: BTreeSet<String>,
    cpp_dispatches: BTreeSet<String>,
    cpp_receiver_calls: BTreeMap<String, Vec<crate::languages::interface::CppReceiverCall>>,
    /// The crate traits whose objects carry state, by importer name: the
    /// token rewrite already gave their implementations their interfaces.
    rust_object_traits: BTreeSet<String>,
    /// The importer names of the methods of C++ classes whose objects carry
    /// state: an override of one is stated on its own memory.
    cpp_object_methods: cpp_class_objects::ObjectMethods,
    object_models: ObjectModels,
    /// See [`ProgramLayouts::record_spellings`].
    record_spellings: BTreeMap<String, String>,
    /// See [`ProgramLayouts::c_typedefs`].
    c_typedefs: BTreeMap<String, syntax::CHeadTypedef>,
    match_nesting: usize,
    proposition_nesting: usize,
    proof_nesting: usize,
    contract_expression_nesting: usize,
    /// Interval certificates juxtapose a term and two parenthesized bounds.
    certificate_operand_boundary: bool,
    contract_if_nesting: usize,
    algebraic_type_nesting: usize,
    /// Only the inverse of generic instance naming reads private type names.
    reading_instance: bool,
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    /// Whether the unary expression being parsed is the operand of a prefix
    /// operator (cast migration only).
    /// Every braced proof block parsed so far, in parse order: the block's
    /// braces and the first token of each tactic it holds.
    proof_block_spans: Vec<ProofBlockSpan>,
    proof_clause_spans: Vec<ProofClauseSpan>,
    /// The owner the next proof clause records, taken as the clause starts.
    proof_clause_owner: Option<SourcePosition>,
    implicit_proof_spans: Vec<ImplicitProofSpan>,
    matching_parentheses: Vec<Option<usize>>,
    position: usize,
    struct_layouts: BTreeMap<String, crate::languages::interface::RecordLayout>,
    /// The value type of each struct a contract reads as a value, `*p`: a
    /// datatype of one constructor whose fields are the struct's
    /// (`struct_value_type`).
    struct_value_types: BTreeMap<String, AlgebraicTypeDefinition>,
    /// See [`ProgramLayouts::rust_enum_types`].
    rust_enum_types: BTreeMap<String, crate::kernel::TypeParameterName>,
    rust_layout_names: RustLayoutNames,
    /// A typed load in an expanded proof names the logical application,
    /// not the source type (which may also carry ownership information).
    rust_load_types: std::collections::HashMap<
        AlgebraicTypeApplication,
        Option<crate::kernel::TypeParameterName>,
    >,
    /// The imported carrier of T for each unambiguous K<T>. Calls use
    /// the interned key even when the element is itself deeply nested.
    rust_element_types: std::collections::HashMap<
        crate::kernel::TypeParameterName,
        crate::kernel::TypeParameterName,
    >,
    union_layouts: BTreeMap<String, syntax::CUnionLayout>,
    object_declarations_by_function: BTreeMap<String, BTreeMap<String, StorageDeclaration>>,
    /// See [`ProgramLayouts::boolean_objects`].
    boolean_objects_by_function: BTreeMap<String, BTreeSet<String>>,
    /// The signature takes precedence over body locals of the same name.
    locals_by_function: BTreeMap<String, FunctionLocals>,
    /// An unnamed introduction gets its binder from the focused goal
    /// during declaration expansion. Keep bare reference names lexical
    /// until then. Explicit addresses still name their pointer carriers.
    implicit_intro: bool,
    /// The C type of the current function's `result`, which keeps its C
    /// meaning in a comparison when it is a pointer or a float.
    current_result_interface_type: Option<InterfaceType>,
    /// The lexical names bound at the cursor that carry no further data:
    /// contract bindings, Integer parameters and lets, theorem parameters
    /// and proof binders (see [`NameKind`]).
    names: NameTable,
    /// The hidden-record calls declared as inputs of the current function.
    entry_resource_targets: ResourceTargets,
    /// Pure functions declared `-> Integer`, whose calls are Integer
    /// operands.
    integer_function_names: BTreeSet<String>,
    proposition_function_names: BTreeSet<String>,
    /// The pure functions whose declared result is a pointer: a call of one
    /// is a pointer operand, so arithmetic on it is pointer arithmetic and
    /// a comparison of it keeps its C meaning.
    pointer_result_functions: BTreeSet<String>,
    /// Signature positions for arithmetic contexts and generic results.
    signature_positions: BTreeMap<String, SignaturePositions>,
    /// What each `let` in scope is as an arithmetic operand, so a later
    /// binding's arithmetic on it has a meaning.
    let_operands: spec_arithmetic::LetOperands,
    /// The casts written as `address(p)`, which convert a C pointer to its
    /// `uint64` address. Arithmetic on them is
    /// pointer-word arithmetic, such as a tag added to an aligned address,
    /// and keeps its C meaning as a pointer operand does.
    address_casts: std::collections::HashSet<ProgramExpression>,
    /// The `address(...)` terms whose operand has no C form, such as a saved
    /// read: their C form is not known, so they are recorded as written.
    address_terms: std::collections::HashSet<SyntaxTerm>,
    /// Set immediately before an `if`, `match` or `let` expression that is
    /// the value of a `bool` context, and taken by that expression's parser:
    /// its branches are then `bool` values too.
    bool_value_context: bool,
    /// Declared field types of every `spec enum` variant in the file, keyed by
    /// datatype and variant name and indexed before any item is parsed. A
    /// resource's match arm types its constructor bindings from this index, so
    /// a struct-pointer binding is a memory base whether its datatype is
    /// declared above or below the resource: declaration order does not create
    /// scope.
    algebraic_variant_fields: BTreeMap<(String, String), Vec<AlgebraicFieldType>>,
    /// Parameter positions of each datatype, shared by all of its variants.
    variant_parameters: BTreeMap<String, BTreeMap<String, usize>>,
    /// Whether specification comparisons with arithmetic are Integer
    /// comparisons: in every file, except inside a native rule result such
    /// as `unsigned_sum_bound`'s.
    integer_arithmetic: bool,
    /// Quantifier variables open at the cursor, innermost last. Each hides
    /// a fact of the same name inside its body.
    quantifier_binders: Vec<SurfaceBinder>,
    integer_literal_context: bool,
    /// Instance binders declared by each C function block already parsed,
    /// keyed by function name. A call step reads exactly the entry for its
    /// callee, so binding a call site costs one lookup per written entry.
    ///
    /// This is an index over the clauses, not a second source for a binder's
    /// spelling: every entry is copied from the `ResourceClause::Named`
    /// binding the clause already carries, which is also the name lowering
    /// copies into `ResourceSpec::Instance::binder`. The parser cannot read
    /// that kernel field instead, because it resolves a call map while
    /// parsing, before any clause is lowered; and it needs each binder's
    /// identity, resource family, and `owns`/`produces` kind keyed by callee,
    /// which no lowered spec offers.
    callee_resource_binders: BTreeMap<String, BTreeMap<String, CalleeResourceBinder>>,
    contract_resource_binders: BTreeMap<String, BTreeMap<String, CalleeResourceBinder>>,
    /// Set while a `contract` block's embedded function block is parsed: its
    /// signature names an interface, not a callable C function.
    in_contract_definition: bool,
    in_override_contract: bool,
    /// Set while a function contract's `owns`, `consumes`, or `produces`
    /// clause is parsed: the only places `uninitialized(p[a..b])` is accepted.
    uninitialized_memory_allowed: bool,
    /// Each closure's captured variables, by the closure's function name.
    closure_captures: BTreeMap<String, Vec<FunctionParameter>>,
    /// The value parameters a named contract's body declares with
    /// `let name: type;`, in declaration order, while its block is parsed.
    contract_value_parameters: Vec<FunctionParameter>,
    /// Each named contract's value parameter names, in declaration order,
    /// for resolving `Name(f, { name: value })`.
    contract_value_parameter_names: BTreeMap<String, Vec<String>>,
    in_function_block: bool,
}

/// One `owns`, `consumes`, or `produces` instance binder of a C function
/// block, recorded so a caller's call step can bind it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct CalleeResourceBinder {
    pub(in crate::surface) identity: crate::kernel::ResourceBinder,
    // None denotes a supplied resource assertion parameter. Its concrete
    // family is checked by the instantiated runtime contract in the kernel.
    pub(in crate::surface) family: Option<String>,
    /// The named resource clause as written by the callee. A call output needs
    /// this richer target, not just the family used for binder transport, so
    /// later `unfold(name)` can recover the resource body and its arguments.
    pub(in crate::surface) resource: Option<ResourceClause>,
    /// C parameter names in declaration order, used to instantiate the
    /// resource arguments with the call's actual expressions.
    pub(in crate::surface) parameter_names: Vec<String>,
    pub(in crate::surface) kind: CalleeResourceBinderKind,
    transfer: Option<crate::kernel::DependentTransfer>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::surface) enum CalleeResourceBinderKind {
    /// `owns` and `consumes`: the caller supplies the instance through the map.
    Supplied,
    /// `produces`: the caller introduces the instance with `let`.
    Produced,
    /// A runtime binder that names a resource type, not an instance:
    /// `atomic_init`'s `payload`.
    Type,
    /// A `let` value parameter, `let n: uint64;`: the caller may give its
    /// value, or leave it to the instance its clause selects.
    Value,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ParsedType {
    interface_type: InterfaceType,
    constant: bool,
    pointee_constant: bool,
    /// Written `T&`: `interface_type` is the pointer that carries the reference.
    reference: bool,
}

/// The type argument of a typed load `load<T>(p)` and its qualifiers.
struct TypedLoadHead {
    value_type: ProgramType,
    volatile: bool,
    pointee_constant: bool,
}

/// A recognized `(struct name *)` cast target in a contract expression.
struct StructPointerCast {
    struct_name: String,
    pointee_constant: bool,
    /// Tokens the prefix occupies, from `(` through `)`.
    tokens: usize,
}

impl StructPointerCast {
    /// The target as Click writes it inside the parentheses of `as (...)`.
    fn spelling(&self) -> String {
        let constant = if self.pointee_constant { "const " } else { "" };
        format!("{constant}struct {} *", self.struct_name)
    }
}

/// The module that specifies Rust slices, brought in where a sidecar
/// declares a slice.
pub(super) const SLICE_MODULE: &str = "library/rust/slice.click";
/// The library module of the string slice type `Str`, whose operations a
/// Rust sidecar's `&str` methods mean.
pub(super) const STR_MODULE: &str = "library/rust/str.click";

/// The name of Click's untyped pointer type, `Pointer(Opaque)`.
const UNTYPED_POINTER_TYPE: &str = "Pointer";

pub(super) fn is_c_type_keyword(name: &str) -> bool {
    syntax::shared_type_keyword(name)
        || matches!(
            name,
            "Bool" | UNTYPED_POINTER_TYPE | "int128" | "uint128" | "const"
        )
}

pub(in crate::surface) fn algebraic_field_c_type_supported(interface_type: InterfaceType) -> bool {
    interface_type.to_kernel_type().is_model_value()
}

struct ParsedParameterType {
    ty: ParsedType,
    declared_bytes: Option<u32>,
}

impl ParsedParameterType {
    fn with_name(self, name: String) -> ParsedParameter {
        ParsedParameter {
            parameter: FunctionParameter {
                click_type: ClickType::Program(self.ty.interface_type),
                name,
                constant: self.ty.constant,
                pointee_constant: self.ty.pointee_constant,
                reference: self.ty.reference,
            },
            declared_bytes: self.declared_bytes,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ParsedParameter {
    parameter: FunctionParameter,
    declared_bytes: Option<u32>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ParsedParameters {
    parameters: Vec<FunctionParameter>,
    reference_params: BTreeSet<String>,
    declared_loadable_bytes: Vec<(String, u32)>,
}

/// Parameter names visible while parsing one definition body.
struct ParameterScope {
    types: BinderMap<InterfaceType>,
    references: BTreeSet<String>,
    algebraic: BTreeMap<String, (AlgebraicTypeApplication, usize)>,
}

impl NameTable {
    fn install_parameters(
        &mut self,
        parsed: ParsedParameters,
    ) -> (Vec<FunctionParameter>, ParameterScope) {
        let scope = ParameterScope {
            types: spec_parameter_types(&parsed.parameters),
            references: parsed.reference_params,
            algebraic: algebraic_parameter_types(&parsed.parameters),
        };
        (parsed.parameters, self.replace_parameters(scope))
    }

    fn replace_parameters(&mut self, scope: ParameterScope) -> ParameterScope {
        ParameterScope {
            types: std::mem::replace(&mut self.spec_types, scope.types),
            references: self.replace(NameKind::ReferenceParameter, scope.references),
            algebraic: std::mem::replace(&mut self.algebraic_params, scope.algebraic),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ParsedFunctionSignature {
    signature: FunctionSignature,
    reference_params: BTreeSet<String>,
    /// A Rust `&T` result, before erasing the reference to a pointer.
    rust_shared_result: bool,
}

impl ProgramLayouts {
    pub(in crate::surface) fn register_local_bindings(
        &mut self,
        function: &crate::languages::interface::ImportedFunction,
    ) {
        self.register_function_static_bindings(function);
        let index = std::sync::Arc::make_mut(&mut self.local_bindings);
        // Declarations normally share one owner. Retain the typed owner so a
        // long function/source spelling is copied once, not per temporary.
        let mut last_owner = None;
        let mut record = |binding: &crate::kernel::BindingName, site: Option<&syntax::CSite>| {
            let Some(id) = binding.local_id() else {
                return;
            };
            if id.is_return_place() {
                return;
            }
            if last_owner.as_ref() != Some(id.owner()) {
                index
                    .owners
                    .entry(id.function().to_owned())
                    .or_default()
                    .insert(id.source().map(str::to_owned));
                last_owner = Some(id.owner().clone());
            }
            let parameter = id
                .is_parameter()
                .then(|| function.parameters().get(id.ordinal() as usize))
                .flatten();
            let ty = parameter
                .map(|p| p.interface_type().to_kernel_type())
                .or_else(|| {
                    function
                        .local_types()
                        .get(binding)
                        .map(|ty| ty.to_kernel_type())
                })
                .or_else(|| id.program_type());
            if let Some(layout) = ty
                .and_then(ProgramType::pointee)
                .and_then(ProgramType::struct_name)
                .and_then(|name| function.structs().get(name))
            {
                index
                    .field_places
                    .entry(function.name().to_owned())
                    .or_default()
                    .insert(
                        binding.clone(),
                        super::scalar_field_places(layout, function.structs()),
                    );
            }
            index
                .declarations
                .insert(id.clone(), SourceBindingInfo { ty });
            if let Some(path) = site
                .and_then(syntax::CSite::get)
                .and_then(|site| site.source_path())
                && let Some(name) = id.spelling()
            {
                index.sites.insert(
                    (
                        id.source().map(str::to_owned),
                        id.function().to_owned(),
                        path.to_vec(),
                        name.to_owned(),
                    ),
                    id.clone(),
                );
            }
        };
        for parameter in function.parameters() {
            record(parameter.binding_name(), None);
        }
        let mut statements = vec![function.body()];
        let mut expressions = Vec::new();
        while !statements.is_empty() || !expressions.is_empty() {
            while let Some(statement) = statements.pop() {
                match statement {
                    syntax::CStatement::Declare { name, .. }
                    | syntax::CStatement::DeclareStructValue { name, .. } => {
                        record(name.binding(), statement.site())
                    }
                    _ => {}
                }
                crate::languages::c::address_taken::child_statements(
                    statement,
                    &mut expressions,
                    &mut statements,
                );
            }
            while let Some(expression) = expressions.pop() {
                crate::languages::c::address_taken::child_expressions(
                    expression,
                    &mut expressions,
                    &mut statements,
                );
            }
        }
        if function.prelowered_kernel_function().is_some() {
            for binding in function.local_types().keys() {
                record(binding, None);
            }
        }
        if let Some(sites) = function.source_sites() {
            for (binding, site) in &sites.declarations {
                crate::instrumentation::record_deterministic_work(1);
                if let Some(id) = binding.local_id()
                    && let Some(name) = id.spelling()
                    && let Some(path) = sites.paths.get(*site as usize)
                {
                    index.sites.insert(
                        (
                            id.source().map(str::to_owned),
                            id.function().to_owned(),
                            path.clone(),
                            name.to_owned(),
                        ),
                        id.clone(),
                    );
                }
            }
        }
    }

    pub(in crate::surface) fn register_string_literals(
        &mut self,
        literals: &[crate::languages::c::syntax::CStringLiteral],
    ) {
        for literal in literals {
            self.register_literal(&literal.to_kernel());
        }
    }

    pub(in crate::surface) fn register_literal(&mut self, literal: &crate::kernel::StringLiteral) {
        let id = literal.identity().clone();
        std::sync::Arc::make_mut(&mut self.string_literal_owners)
            .entry(id.function().to_owned())
            .or_default()
            .insert(id.source().map(str::to_owned));
        let pointer = crate::kernel::SymbolicMemory::string_literal_pointer(&id, literal.bytes());
        std::sync::Arc::make_mut(&mut self.string_literal_values).insert(
            id,
            ProgramValue::typed_pointer(pointer, literal.element_type().ptr()),
        );
    }
}

/// Give a concrete replacement for scalar and slice signatures. Record and
/// method contracts need an `impl` and the imported type identity instead.
impl Parser {
    fn verifies_rust(&self) -> bool {
        self.language == SourceLanguage::Rust
    }
}

/// The machine types of a theorem's or pure function's parameters.
fn spec_parameter_types(parameters: &[FunctionParameter]) -> BinderMap<InterfaceType> {
    parameters
        .iter()
        .filter_map(|parameter| match parameter.click_type() {
            ClickType::Program(interface_type) => {
                Some((parameter.name().to_string(), *interface_type))
            }
            _ => None,
        })
        .collect()
}

fn algebraic_parameter_types(
    parameters: &[FunctionParameter],
) -> BTreeMap<String, (AlgebraicTypeApplication, usize)> {
    parameters
        .iter()
        .enumerate()
        .filter_map(|(index, parameter)| match parameter.click_type() {
            ClickType::Resource => None,
            ClickType::Algebraic(application) => {
                Some((parameter.name().to_string(), (application.clone(), index)))
            }
            ClickType::Parameter(_)
            | ClickType::Program(_)
            | ClickType::Proposition
            | ClickType::Function { .. }
            | ClickType::Integer => None,
        })
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FieldUse {
    Load,
    Resource,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResolvedField {
    interface_type: InterfaceType,
    pointee_constant: bool,
    /// A number, or in a symbolic layout the field's `offsetof` term.
    offset: crate::kernel::LayoutOffset,
    byte_width: u32,
    /// Only concrete resource slots need a padded end. Loads and fields
    /// at symbolic offsets leave this zero.
    slot_end_bytes: u32,
}

/// Build the same field place during proof synthesis as when parsing
/// `memory(p.field)`. A symbolic layout has no padded concrete slot.
pub(super) fn symbolic_field_segment(
    base: ProgramExpression,
    surface_base: SyntaxTerm,
    name: &str,
    field: &crate::languages::interface::RecordField,
) -> ContractSegment {
    Parser::field_segment_from_metadata(
        base,
        Some(surface_base),
        name,
        &ResolvedField {
            interface_type: field.interface_type(),
            pointee_constant: field.pointee_is_constant(),
            offset: field.offset(),
            byte_width: field.byte_width(),
            slot_end_bytes: 0,
        },
    )
}

impl ResolvedField {
    /// Whether the field's slot is counted in cells of its own width from
    /// the start of the struct. A scalar's is, being aligned to its size; a
    /// datatype value's need not be.
    fn counts_cells(&self) -> bool {
        if !matches!(self.interface_type, InterfaceType::Parameter(_)) {
            return true;
        }
        let (Some(offset), width) = (self.offset_bytes(), self.byte_width) else {
            return true;
        };
        width == 0
            || self.slot_end_bytes < offset.saturating_add(width)
            || (offset.is_multiple_of(width) && self.slot_end_bytes.is_multiple_of(width))
    }

    fn is_flat_array(&self) -> bool {
        self.interface_type
            .array_element_type()
            .is_some_and(|ty| ty.array_length().is_none())
    }

    fn array_element_width(&self) -> Option<u32> {
        let (InterfaceType::Struct(_), length) = self.interface_type.flat_array_parts()? else {
            return None;
        };
        self.byte_width.checked_div(length)
    }

    fn indexed_type(&self) -> Option<ProgramType> {
        let ty = self.interface_type.to_kernel_type();
        let element = ty.array_element_type()?;
        (element.array_length().is_some() || self.array_element_width().is_some()).then_some(ty)
    }

    /// The field's byte offset in a concrete layout.
    fn offset_bytes(&self) -> Option<u32> {
        self.offset.bytes()
    }

    /// Only fields with a direct value read supply a scalar expression type.
    /// An embedded record is accessed through its own members.
    fn value_type(&self) -> Option<InterfaceType> {
        let embedded_aggregate = matches!(
            self.interface_type,
            InterfaceType::Struct(_) | InterfaceType::Union(_)
        );
        (!embedded_aggregate && self.array_element_width().is_none()).then_some(self.interface_type)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ContractLetBinding {
    pub(super) name: String,
    pub(super) click_type: Option<ClickType>,
    kind: ContractLetBindingKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ContractLetBindingKind {
    Value(SyntaxTerm),
    Where(SyntaxProposition),
    /// `let name: type;` in a named contract: a value parameter, bound where
    /// the contract is attached to a function.
    Parameter,
}

impl ContractLetBinding {
    pub(super) fn value(&self) -> Option<&SyntaxTerm> {
        match &self.kind {
            ContractLetBindingKind::Value(value) => Some(value),
            ContractLetBindingKind::Where(_) | ContractLetBindingKind::Parameter => None,
        }
    }

    pub(super) fn where_condition(&self) -> Option<&SyntaxProposition> {
        match &self.kind {
            ContractLetBindingKind::Value(_) | ContractLetBindingKind::Parameter => None,
            ContractLetBindingKind::Where(condition) => Some(condition),
        }
    }
}

/// Parse the parameters carried by a monomorphic kernel name using the
/// ordinary type grammar. The caller checks the entire canonical spelling.
#[inline(never)]
pub(super) fn instance_arguments(source: &str) -> Option<Box<[ClickType]>> {
    let mut parser = Parser::new(&format!("<{source}>")).ok()?;
    parser.reading_instance = true;
    let arguments = parser.parse_type_arguments(false).ok()?;
    parser
        .peek()
        .is_none()
        .then(|| arguments.into_boxed_slice())
}

impl Parser {
    fn new(source: &str) -> Result<Self, ClickError> {
        Self::new_with_layouts(source, BTreeMap::new(), BTreeMap::new())
    }

    fn new_with_layouts(
        source: &str,
        struct_layouts: BTreeMap<String, crate::languages::interface::RecordLayout>,
        union_layouts: BTreeMap<String, syntax::CUnionLayout>,
    ) -> Result<Self, ClickError> {
        Self::new_with_layouts_and_aggregate_objects(
            source,
            struct_layouts,
            union_layouts,
            BTreeMap::new(),
            None,
            &BTreeMap::new(),
            &BTreeMap::new(),
            None,
            None,
            &ObjectModels::default(),
        )
    }

    /// A parser for `source` against a program's layouts and objects.
    #[cfg(test)]
    fn with_program_layouts(
        source: &str,
        layouts: ProgramLayouts,
        container: Option<&crate::source::SourceContainer>,
    ) -> Result<Self, ClickError> {
        Self::with_program_layouts_and_catalog(
            source,
            layouts,
            container,
            None,
            &ObjectModels::default(),
        )
    }

    fn with_program_layouts_and_catalog(
        source: &str,
        mut layouts: ProgramLayouts,
        container: Option<&crate::source::SourceContainer>,
        catalog: Option<&str>,
        imported_models: &ObjectModels,
    ) -> Result<Self, ClickError> {
        let mut parser = Self::new_with_layouts_and_aggregate_objects(
            source,
            layouts.struct_layouts,
            layouts.union_layouts,
            layouts.object_declarations,
            container,
            &layouts.rust_trait_instances,
            &layouts.record_spellings,
            catalog,
            layouts.language,
            imported_models,
        )
        .map_err(|error| error.with_kind(ClickErrorKind::Syntax))?;
        parser.reference_binding_functions = layouts.reference_binding_functions;
        parser.rust_binding_conversions = layouts.rust_binding_conversions;
        parser.cpp_binding_conversions = layouts.cpp_binding_conversions;
        parser.local_bindings = layouts.local_bindings;
        parser.string_literal_values = layouts.string_literal_values;
        parser.string_literal_owners = layouts.string_literal_owners;
        parser.program_object_names_by_function = layouts.program_object_names;
        parser.local_object_names_by_function = layouts.local_object_names;
        parser.c_library_names_by_function = layouts.c_library_names_by_function;
        parser.c_library_globals = layouts.c_library_globals;
        parser.rust_enum_types = layouts.rust_enum_types;
        let mut layout_names = BTreeMap::new();
        for (name, &ty) in &parser.rust_enum_types {
            layout_names
                .entry(ty.term_name())
                .or_insert_with(|| name.clone());
            if let Some(application) =
                AlgebraicTypeApplication::of_enum_interface_type(InterfaceType::Parameter(ty))
            {
                crate::instrumentation::record_deterministic_work(1);
                parser
                    .rust_load_types
                    .entry(application)
                    .and_modify(|entry| {
                        if *entry != Some(ty) {
                            *entry = None;
                        }
                    })
                    .or_insert(Some(ty));
            }
        }
        for (application, &carrier) in &parser.rust_load_types {
            crate::instrumentation::record_deterministic_work(1);
            if let Some(carrier) = carrier
                && let [ClickType::Algebraic(element)] = application.arguments()
                && let Some(&Some(ty)) = parser.rust_load_types.get(element)
            {
                parser.rust_element_types.insert(carrier, ty);
            }
        }
        parser.rust_layout_names = layout_names.into();
        parser.rust_copy_parameters = layouts.rust_copy_parameters;
        parser.rust_bodies = layouts.rust_bodies;
        parser.recursion_peers_by_function = layouts.recursion_peers;
        parser.boolean_objects_by_function = layouts.boolean_objects;
        parser
            .implied_library_modules
            .extend(layouts.library_modules);
        parser.qualified_objects = Some(layouts.qualified_objects);
        parser.qualified_functions = layouts.qualified_functions;
        parser.function_addresses = layouts.function_addresses;
        parser.locals_by_function = layouts.function_locals;
        parser.closure_captures = layouts.closure_captures;
        parser.rust_generic_instances = layouts.rust_generic_instances;
        if parser.language == SourceLanguage::Rust {
            parser.rust_declared_implementations = std::mem::take(&mut layouts.virtual_overrides)
                .into_iter()
                .collect();
        }
        parser.cpp_overloads = layouts.cpp_overloads;
        parser.cpp_signatures = layouts.cpp_signatures;
        // A generic function's instances are written out at their types.
        let mut function_instances = BTreeMap::<String, rust_generic_functions::Instances>::new();
        use rust_generic_functions::ImplKey;
        let mut impl_instances = BTreeMap::<ImplKey, BTreeSet<Vec<String>>>::new();
        for (instance, generic, _, _, parameters, _) in &parser.rust_generic_instances {
            if let Some(arguments) =
                crate::languages::rust::names::instance_type_arguments(instance, generic)
            {
                function_instances
                    .entry(generic.clone())
                    .or_default()
                    .insert(arguments, parameters.clone());
            } else if let Some((record, arguments)) =
                crate::languages::rust::names::impl_instance_arguments(instance, generic)
            {
                impl_instances
                    .entry(ImplKey::Inherent(record))
                    .or_default()
                    .insert(arguments);
            } else if let Some((implementation, arguments)) =
                parser.rust_trait_instance(instance, generic)
            {
                impl_instances
                    .entry(ImplKey::Trait(implementation))
                    .or_default()
                    .insert(arguments);
            }
        }
        for target in layouts.rust_destructor_instances {
            let (record, arguments) =
                crate::languages::rust::names::split_type_arguments(&target.record);
            if !arguments.is_empty() {
                impl_instances
                    .entry(ImplKey::Destruct(record))
                    .or_default()
                    .insert(arguments);
            }
        }
        // An instance is only ever written out: one the sidecar writes is
        // refused, whatever the import declares.
        if parser.language == SourceLanguage::Rust {
            // A crate function named as a value, `Doubling(crate_name::f)`, is
            // its address, as C writes `&f`.
            let (tokens, positions) = rust_syntax::rewrite_function_values(
                std::mem::take(&mut parser.tokens),
                std::mem::take(&mut parser.positions),
                &parser.locals_by_function,
            );
            // Only the compiler can establish Copy. Sidecar bounds are
            // checked against their own signature when it is parsed.
            let copy = parser
                .rust_copy_parameters
                .values()
                .flatten()
                .cloned()
                .collect();
            let (tokens, positions) =
                rust_type_resources::scope_copy_parameters(tokens, positions, &copy);
            let (tokens, positions) = rust_generic_functions::write_returned_loans(
                tokens,
                positions,
                &layouts.rust_returned_loans,
            )?;
            let (tokens, positions, written) = rust_generic_functions::expand_generic_functions(
                tokens,
                positions,
                &function_instances,
                &impl_instances,
            )?;
            // A generic resource is written out at each type argument list
            // its uses name, the written function instances' included.
            let (tokens, positions, written, requirements) =
                generic_resources::expand_generic_resources(
                    tokens,
                    positions,
                    written,
                    generic_resources::Frontend::Rust(&copy),
                    &parser.object_models.resource_instances(imported_models),
                )?;
            parser.resource_bounds = requirements;
            // A reference parameter's type grants the authority a safe
            // caller holds over its referent.
            let (tokens, positions, written) =
                rust_reference_authority::derive_reference_authority(
                    tokens,
                    positions,
                    written,
                    &parser.struct_layouts,
                    &parser.rust_enum_types,
                )?;
            // A box or option-of-box place holds its value's type resource.
            let (tokens, positions, written) = rust_type_resources::write_type_resources(
                tokens,
                positions,
                written,
                &parser.struct_layouts,
                &layouts.rust_enums,
                copy,
            )?;
            parser.matching_parentheses = validate_parenthesis_nesting(&tokens, &positions)?;
            parser.tokens = tokens;
            parser.positions = positions;
            parser.rust_written_instances = written;
        }
        parser.plain_char = layouts.plain_char;
        parser.int64_t_rank = layouts.int64_t_rank.unwrap_or(LongRank::Long);
        parser.c_typedefs = layouts.c_typedefs;
        if layouts.language == Some(SourceLanguage::Cpp) {
            // A sidecar verifying a C++ header is C++ by its import, which
            // its `verifying` path does not say: its class object state is
            // rewritten here.
            if parser.language != SourceLanguage::Cpp {
                let (tokens, positions) = cpp_syntax::rewrite_function_references(
                    std::mem::take(&mut parser.tokens),
                    std::mem::take(&mut parser.positions),
                );
                let (tokens, positions, methods, models) =
                    cpp_class_objects::rewrite_class_objects(
                        tokens,
                        positions,
                        &layouts.record_spellings,
                        &imported_models.cpp,
                    )?;
                parser.object_models.cpp = models;
                parser.matching_parentheses = validate_parenthesis_nesting(&tokens, &positions)?;
                parser.tokens = tokens;
                parser.positions = positions;
                parser.cpp_object_methods = methods;
            }
            parser.language = SourceLanguage::Cpp;
            // A generic class template's method is written out at each of
            // its instances the import declares, by the generic's path and
            // the instance's constness: an overload is named by neither.
            let paths = parser
                .cpp_overloads
                .iter()
                .flat_map(|(path, overloads)| {
                    overloads
                        .iter()
                        .map(move |overload| (overload.name.as_str(), path.as_str()))
                })
                .collect::<BTreeMap<_, _>>();
            let mut method_instances = BTreeMap::<String, cpp_generic_templates::Instances>::new();
            for (instance, generic, _, _, parameters, constant) in &parser.rust_generic_instances {
                let path = paths.get(instance.as_str()).copied().unwrap_or(instance);
                let arguments =
                    cpp_generic_templates::instance_arguments(path).ok_or_else(|| {
                        ClickError::new(format!(
                            "the C++ generic instance `{instance}` names no class template instance"
                        ))
                    })?;
                // The receiver is implicit in a head.
                let parameters = match parameters.split_first() {
                    Some((receiver, rest)) if receiver == "this" => rest,
                    _ => parameters,
                };
                let generic_path = paths.get(generic.as_str()).copied().unwrap_or(generic);
                method_instances
                    .entry(generic_path.to_string())
                    .or_default()
                    .insert((*constant, arguments), parameters.to_vec());
                parser
                    .cpp_generic_instances
                    .insert(instance.clone(), generic.clone());
            }
            let (tokens, positions, written) = cpp_generic_templates::expand_generic_methods(
                std::mem::take(&mut parser.tokens),
                std::mem::take(&mut parser.positions),
                &method_instances,
            )?;
            // A generic resource is written out at each type argument list
            // its uses name, the written method instances' included.
            let (tokens, positions, written, requirements) =
                generic_resources::expand_generic_resources(
                    tokens,
                    positions,
                    written,
                    generic_resources::Frontend::Cpp,
                    &parser.object_models.resource_instances(imported_models),
                )?;
            parser.resource_bounds = requirements;
            parser.matching_parentheses = validate_parenthesis_nesting(&tokens, &positions)?;
            parser.tokens = tokens;
            parser.positions = positions;
            parser.rust_written_instances = written;
            parser.rust_trait_implementations = layouts.virtual_overrides;
            parser.cpp_dispatches = layouts.virtual_dispatches;
            parser.cpp_receiver_calls = layouts.receiver_calls;
            parser.record_spellings = layouts.record_spellings;
        }
        Ok(parser)
    }

    /// The generic trait implementation whose method `generic` is, as
    /// `ImplKey::Trait` names it, and the trait's type arguments at its
    /// instance `instance`.
    fn rust_trait_instance(&self, instance: &str, generic: &str) -> Option<(String, Vec<String>)> {
        use crate::languages::rust::names::{generic_interface_method, interface_instance};
        let interface = |name: &str| self.rust_declared_implementations.get(name);
        let ((_, method), _) = generic_interface_method(interface(generic)?)?;
        let (_, arguments) = interface_instance(interface(instance)?)?;
        let mut implementation = generic.strip_suffix(method.as_str())?.to_string();
        crate::languages::rust::names::push_path_segment(&mut implementation, "");
        Some((implementation, arguments))
    }

    fn new_with_layouts_and_aggregate_objects(
        source: &str,
        struct_layouts: BTreeMap<String, crate::languages::interface::RecordLayout>,
        union_layouts: BTreeMap<String, syntax::CUnionLayout>,
        object_declarations_by_function: BTreeMap<String, BTreeMap<String, StorageDeclaration>>,
        container: Option<&crate::source::SourceContainer>,
        rust_trait_instances: &BTreeMap<String, BTreeSet<Vec<String>>>,
        record_spellings: &BTreeMap<String, String>,
        catalog: Option<&str>,
        import_language: Option<SourceLanguage>,
        imported_models: &ObjectModels,
    ) -> Result<Self, ClickError> {
        let (mut tokens, mut positions) = tokenize(source, container)?;
        let checked_expansion_closers = CHECKED_EXPANSION_CLOSERS.with(|slot| {
            let slot = slot.borrow();
            let Some(selected) = slot.as_ref().filter(|selected| selected.source == source) else {
                return BTreeSet::new();
            };
            selected
                .positions
                .iter()
                .map(|position| SourcePosition {
                    origin: container
                        .map(|container| std::sync::Arc::new(container.origin(position.line))),
                    ..position.clone()
                })
                .collect()
        });
        if let Some(catalog) = catalog {
            let source = crate::source::SourceContainer::new("catalog.interface.click", 0);
            let (mut catalog_tokens, mut catalog_positions) = tokenize(catalog, Some(&source))?;
            // C library values and C++ catalog binders precede the client
            // contracts that name them.
            if import_language != Some(SourceLanguage::Rust) {
                catalog_tokens.append(&mut tokens);
                catalog_positions.append(&mut positions);
                tokens = catalog_tokens;
                positions = catalog_positions;
            } else {
                tokens.append(&mut catalog_tokens);
                positions.append(&mut catalog_positions);
            }
        }
        let (tokens, positions) = rewrite_model_accessors(tokens, positions, &struct_layouts);
        let (tokens, positions) =
            bound_items::qualify(tokens, positions, &imported_models.bound_names);
        let names::ResolvedLibraryTokens {
            tokens,
            positions,
            path_modules: path_library_modules,
            mut symbols,
        } = names::resolve_library_paths(
            tokens,
            positions,
            container.map(|container| &*container.filename),
        )?;
        symbols.import_reference_scopes(&imported_models.scopes);
        // A cited theorem the file does not declare is a library theorem,
        // named by its qualified identity. A library module cites every
        // library theorem that way, its own included.
        let library_module =
            container.is_some_and(|container| container.filename.starts_with("library/"));
        let library_primitives = container.is_some_and(|container| {
            super::CLICK_LIBRARY_MODULES
                .iter()
                .any(|(identity, text)| *identity == &*container.filename && *text == source)
        });
        // Specification arithmetic is over Integer in every file, library
        // modules included. A library statement that means the C operation
        // observes it exactly, as `to_integer(value + 1) <= to_integer(upper)`.
        let integer_arithmetic = true;
        // Source clauses may follow declarations. Choose the spelling for the
        // whole file so moving the clause cannot bypass a Rust syntax check.
        let language =
            SourceLanguage::of_sources(tokens.windows(2).filter_map(|pair| match pair {
                [Token::Ident(keyword), Token::String(path)] if keyword == "verifying" => {
                    Some(path.as_str())
                }
                _ => None,
            }));
        let language =
            if container.is_some_and(|source| source.filename.ends_with(".interface.click")) {
                import_language.unwrap_or(language)
            } else {
                language
            };
        let mut tokens = tokens;
        if language == SourceLanguage::Rust {
            rust_literals::normalize_tokens(&mut tokens);
        } else if let Some(index) = tokens.iter().enumerate().find_map(|(index, token)| {
            (matches!(token, Token::RustInteger(_)) && !float_bits::literal_token(&tokens, index))
                .then_some(index)
        }) {
            return Err(ClickError::new(format!(
                "{}: Rust integer literal syntax requires a Rust sidecar",
                positions[index]
            )));
        }
        // A Rust sidecar's trait object state is rewritten into contracts
        // over abstract resources before anything is parsed.
        // Its generic crate traits are written out at each instance first.
        let (tokens, positions, rust_object_traits, rust_models) =
            if language == SourceLanguage::Rust {
                let (tokens, positions) = rust_generic_traits::expand_generic_traits(
                    tokens,
                    positions,
                    rust_trait_instances,
                )?;
                rust_trait_objects::rewrite_trait_objects(
                    tokens,
                    positions,
                    rust_trait_instances,
                    &imported_models.rust,
                )?
            } else {
                (tokens, positions, BTreeSet::new(), BTreeMap::new())
            };
        // So is a C++ sidecar's class object state.
        let (tokens, positions, cpp_object_methods, cpp_models) = if language == SourceLanguage::Cpp
        {
            let (tokens, positions) = cpp_syntax::rewrite_function_references(tokens, positions);
            cpp_class_objects::rewrite_class_objects(
                tokens,
                positions,
                record_spellings,
                &imported_models.cpp,
            )?
        } else {
            (
                tokens,
                positions,
                cpp_class_objects::ObjectMethods::default(),
                BTreeMap::new(),
            )
        };
        let matching_parentheses = validate_parenthesis_nesting(&tokens, &positions)?;
        Ok(Self {
            local_bindings: Default::default(),
            string_literal_values: Default::default(),
            string_literal_owners: Default::default(),
            named_string_literals: BTreeSet::new(),
            rust_object_traits,
            cpp_object_methods,
            object_models: ObjectModels {
                bound_names: BTreeSet::new(),
                cpp: cpp_models,
                rust: rust_models,
                scopes: BTreeMap::new(),
            },
            record_spellings: BTreeMap::new(),
            c_typedefs: BTreeMap::new(),
            source_aliases: BTreeMap::new(),
            ambiguous_default_source_aliases: BTreeMap::new(),
            qualified_functions: BTreeMap::new(),
            function_addresses: BTreeMap::new(),
            qualified_objects: None,
            pending_tactic_signature: false,
            signature_name: None,
            tactic_names: BTreeSet::new(),
            contract_proof_bindings: BTreeMap::new(),
            contract_parameter_types: BTreeMap::new(),
            resource_ids: Default::default(),
            deferred_types: false,
            at_depth: 0,
            child_slot_identities: BTreeSet::new(),
            in_resource_definition: false,
            declared_resource_fields: BTreeMap::new(),
            resource_field_indices: BTreeMap::new(),
            declared_resource_child_slots: BTreeMap::new(),
            declared_resource_witnesses: BTreeMap::new(),
            language,
            plain_char: None,
            int64_t_rank: LongRank::Long,
            exact_long_rank: false,
            abstract_pointer_params: BTreeMap::new(),
            rust_vec_params: BTreeMap::new(),
            rust_declared_values: BTreeMap::new(),
            rust_loop_iterators: Vec::new(),
            loop_block_depth: 0,
            rust_impl_type: None,
            rust_impl_method_suffix: None,
            rust_impl_module: None,
            rust_inherent_methods: std::cell::OnceCell::new(),
            rust_impl_trait: None,
            rust_impl_destruct: false,
            rust_trait_interface: None,
            rust_trait_type_parameters: BTreeSet::new(),
            rust_abstract_type_parameters: BTreeSet::new(),
            rust_copy_bounds: BTreeSet::new(),
            resource_bounds: Default::default(),
            rust_copy_parameters: BTreeMap::new(),
            rust_generic_instances: Vec::new(),
            cpp_overloads: BTreeMap::new(),
            cpp_signatures: Default::default(),
            rust_written_instances: BTreeSet::new(),
            cpp_generic_instances: BTreeMap::new(),
            rust_trait_implementations: Vec::new(),
            rust_declared_implementations: BTreeMap::new(),
            rust_bodies: BTreeSet::new(),
            cpp_dispatches: BTreeSet::new(),
            cpp_receiver_calls: BTreeMap::new(),
            tokens,
            positions,
            checked_expansion_closers,
            matching_parentheses,
            match_nesting: 0,
            proposition_nesting: 0,
            proof_nesting: 0,
            contract_expression_nesting: 0,
            certificate_operand_boundary: false,
            contract_if_nesting: 0,
            algebraic_type_nesting: 0,
            reading_instance: false,
            position: 0,
            struct_layouts,
            struct_value_types: BTreeMap::new(),
            rust_enum_types: BTreeMap::new(),
            rust_layout_names: Default::default(),
            rust_load_types: Default::default(),
            rust_element_types: Default::default(),
            union_layouts,
            loop_name_context: None,
            loop_proof_value_names: Default::default(),
            reference_binding_functions: BTreeMap::new(),
            reference_binding_layouts: BTreeMap::new(),
            rust_binding_conversions: Default::default(),
            cpp_binding_conversions: Default::default(),
            current_reference_binding: None,
            reference_binding_binders: BTreeMap::new(),
            reference_binding_function: None,
            program_object_names_by_function: BTreeMap::new(),
            addressed_names: Vec::new(),
            local_object_names_by_function: BTreeMap::new(),
            c_library_names_by_function: BTreeMap::new(),
            c_library_names: None,
            c_library_globals: Default::default(),
            c_library_values: BTreeMap::new(),
            in_pure_theorem: false,
            bound_members: None,
            theorem_element_types: BTreeSet::new(),
            recursion_peers_by_function: BTreeMap::new(),
            implied_library_modules: path_library_modules,
            library_module,
            library_primitives,
            symbols,
            object_declarations_by_function,
            boolean_objects_by_function: BTreeMap::new(),
            locals_by_function: BTreeMap::new(),
            implicit_intro: false,
            current_result_interface_type: None,
            names: NameTable::default(),
            entry_resource_targets: ResourceTargets::default(),
            integer_function_names: BTreeSet::new(),
            proposition_function_names: BTreeSet::new(),
            pointer_result_functions: BTreeSet::new(),
            signature_positions: BTreeMap::new(),
            let_operands: Default::default(),
            address_casts: std::collections::HashSet::new(),
            address_terms: std::collections::HashSet::new(),
            bool_value_context: false,
            algebraic_variant_fields: BTreeMap::new(),
            variant_parameters: BTreeMap::new(),
            integer_arithmetic,
            quantifier_binders: Vec::new(),
            callee_resource_binders: BTreeMap::new(),
            contract_resource_binders: BTreeMap::new(),
            in_contract_definition: false,
            in_override_contract: false,
            uninitialized_memory_allowed: false,
            contract_value_parameters: Vec::new(),
            closure_captures: BTreeMap::new(),
            contract_value_parameter_names: BTreeMap::new(),
            in_function_block: false,
            resource_parameters: BTreeMap::new(),
            integer_literal_context: false,
            proof_block_spans: Vec::new(),
            proof_clause_spans: Vec::new(),
            proof_clause_owner: None,
            implicit_proof_spans: Vec::new(),
        })
    }

    fn parse_file(mut self) -> Result<ClickFile, ClickError> {
        let file = self.parse_file_items(&[])?;
        let mut file = super::validation::expand_declared_resource_clauses_for_project(
            file,
            &self.locals_by_function,
        )
        .map_err(|error| {
            error
                .with_kind(ClickErrorKind::Type)
                .located_by_ambient_declaration()
        })?;
        super::lowering::elaborate_definition_range_types(&mut file);
        super::validation::validate_click_definitions(&file).map_err(|error| {
            error
                .with_kind(ClickErrorKind::Type)
                .located_by_ambient_declaration()
        })?;
        super::lowering::check_resource_field_schemas(&mut file).map_err(|error| {
            error
                .with_kind(ClickErrorKind::Type)
                .located_by_ambient_declaration()
        })?;
        Ok(file)
    }

    fn index_variant_parameters(&mut self, definition: &AlgebraicTypeDefinition) {
        if !definition.type_parameters().is_empty() {
            self.variant_parameters
                .entry(definition.name().to_string())
                .or_insert_with(|| {
                    definition
                        .type_parameters()
                        .iter()
                        .enumerate()
                        .map(|(i, name)| (name.clone(), i))
                        .collect()
                });
        }
    }

    /// Records each `spec enum` variant's declared field types before any item
    /// is parsed, so a resource's match arm can type its constructor bindings
    /// against a datatype declared anywhere in the file. The scan visits the
    /// token stream once and parses only the datatype declarations; the item
    /// loop then parses the same declarations again as the definitions the
    /// file carries. A declaration that does not parse is skipped without a
    /// diagnostic of its own: the item loop reaches it and reports the error
    /// in the order the file is written.
    /// Returns whether a resource or callback contract declares type parameters.
    fn index_algebraic_variant_fields(&mut self) -> bool {
        let mut generic_resources = false;
        let resume = self.position;
        // Closing a nested datatype argument list rewrites the `>>` it ends on
        // into a single `>` and leaves it for the enclosing list to consume,
        // so the rewrite is not idempotent: a second parse would spend that
        // `>` on the inner list and fail on the outer one. Put every `>>` back
        // before the item loop reads the same tokens.
        let mut shift_rights = Vec::new();
        for (index, token) in self.tokens.iter().enumerate() {
            if *token == Token::ShiftRight {
                shift_rights.push(index);
            } else if matches!(token, Token::Ident(k) if k == "contract")
                && self.tokens.get(index + 3) == Some(&Token::LessThan)
            {
                generic_resources = true;
            }
        }
        crate::instrumentation::record_deterministic_work(self.tokens.len());
        let declarations = names::top_level_declarations(&self.tokens);
        self.symbols.declare_file(&declarations);
        for declaration in declarations {
            match declaration.kind {
                names::DeclarationKind::Resource => {
                    generic_resources |=
                        self.tokens.get(declaration.at + 1) == Some(&Token::LessThan);
                }
                names::DeclarationKind::Enum
                    if declaration.at >= 2
                        && matches!(&self.tokens[declaration.at - 2], Token::Ident(spec) if spec == "spec") =>
                {
                    // A datatype that does not parse is left to the item
                    // loop, which reports it in source order.
                    self.position = declaration.at - 2;
                    if let Ok(definition) = self.parse_algebraic_type_definition() {
                        self.index_variant_parameters(&definition);
                        for variant in definition.variants() {
                            self.algebraic_variant_fields
                                .entry((definition.name().to_string(), variant.name().to_string()))
                                .or_insert_with(|| variant.fields().to_vec());
                        }
                    }
                }
                names::DeclarationKind::Function => {
                    let name = declaration.name;
                    // A generic function's parameters follow its type
                    // parameters, `length<T>(xs: List<T>)`.
                    let mut parameters = declaration.at + 1;
                    if self.tokens.get(parameters) == Some(&Token::LessThan)
                        && let Some(close) = self.tokens[parameters..]
                            .iter()
                            .position(|token| *token == Token::GreaterThan)
                    {
                        parameters += close + 1;
                    }
                    if self.declares_integer_result(parameters) {
                        self.integer_function_names.insert(name.clone());
                    }
                    if self.declares_named_result(parameters, "Prop") {
                        self.proposition_function_names.insert(name.clone());
                    }
                    if names::declares_pointer_result(&self.tokens, parameters) {
                        self.pointer_result_functions.insert(name.clone());
                    }
                    if let Some(positions) = spec_arithmetic::written_signature_positions(
                        &self.tokens,
                        declaration.at + 1,
                    ) {
                        self.signature_positions.insert(name.clone(), positions);
                    }
                }
                names::DeclarationKind::Theorem | names::DeclarationKind::Predicate => {
                    if let Some(positions) = spec_arithmetic::written_signature_positions(
                        &self.tokens,
                        declaration.at + 1,
                    ) {
                        self.signature_positions.insert(declaration.name, positions);
                    }
                }
                _ => {}
            }
        }
        for index in shift_rights {
            self.tokens[index] = Token::ShiftRight;
        }
        self.position = resume;
        generic_resources
    }

    fn in_interface_file(&self) -> bool {
        self.positions
            .get(self.position)
            .and_then(|position| position.origin.as_ref())
            .is_some_and(|origin| origin.filename.ends_with(".interface.click"))
    }

    fn c_library_value_follows(&self) -> bool {
        self.in_interface_file()
            && self.language == SourceLanguage::C
            && self.tokens[self.position..]
                .iter()
                .find(|token| matches!(token, Token::LParen | Token::Semicolon | Token::LBrace))
                == Some(&Token::Semicolon)
    }

    fn parse_c_library_value(&mut self) -> Result<(String, CLibraryValue), ClickError> {
        let previous = std::mem::replace(&mut self.exact_long_rank, true);
        let ty = self.parse_type();
        self.exact_long_rank = previous;
        let ty = ty?;
        let name = self.expect_c_declaration_ident("library value name")?;
        self.expect(Token::Semicolon)?;
        if !ty.constant {
            return Err(
                self.error("a C library value declaration requires a const-qualified object")
            );
        }
        if ty.reference || !crate::kernel::Global::supports_type(ty.interface_type.to_kernel_type())
        {
            return Err(self.error("a C library value must use a supported scalar or pointer type"));
        }
        let mut declaration = CLibraryValue {
            interface_type: ty.interface_type,
            pointee_constant: ty.pointee_constant,
            linked_value: None,
        };
        if let Some((global, ordinal)) = self.c_library_globals.get(&name)
            && declaration.matches_global(global)
        {
            declaration.linked_value = Some(crate::kernel::symbolic_call_result(
                declaration.interface_type.to_kernel_type(),
                crate::kernel::Variable::produced(crate::kernel::Producer::CLibraryValue, *ordinal),
            ));
        }
        Ok((name, declaration))
    }

    fn parse_file_items(
        &mut self,
        imported_callees: &[ImportedCallee<'_>],
    ) -> Result<ClickFile, ClickError> {
        self.index_default_source_aliases();
        let generic_resources = self.index_algebraic_variant_fields();
        // Standalone proofs and C sidecars both write Click types.
        // Rust and C++ have already expanded their imported instances.
        if generic_resources && self.language == SourceLanguage::C {
            self.expand_click_resources()?;
        }
        let mut imports = Vec::new();
        let mut verifying_sources = Vec::new();
        let mut verify_interfaces = BTreeSet::new();
        let mut c_library_values = BTreeMap::new();
        let mut c_target_name = None;
        let mut c_mode = None;
        let mut thread_runtime = None;
        let mut algebraic_type_definitions = Vec::new();
        let mut predicate_definitions = Vec::new();
        let mut click_function_definitions = Vec::new();
        let mut resource_definitions = Vec::new();
        let mut theorem_definitions = Vec::new();
        let mut deferred_theorems = Vec::new();
        let mut bounds = bounds::Catalog::with_resources(std::mem::take(&mut self.resource_bounds));
        let mut contract_definitions = Vec::new();
        let mut function_blocks = Vec::new();
        let mut cpp_virtual_interfaces = BTreeMap::new();
        let mut override_contracts = BTreeMap::new();
        let mut binding_contracts = ReferenceBindingContracts {
            conversions: self.cpp_binding_conversions.clone(),
            rust_conversions: self.rust_binding_conversions.clone(),
            written: BTreeMap::new(),
        };
        let mut tactic_definitions = Vec::new();
        let mut termination_proof = None;
        let mut termination_span = None;
        let mut library_imports = self
            .implied_library_modules
            .iter()
            .map(|identity| (*identity).to_string())
            .collect::<Vec<_>>();

        while self.peek().is_some() {
            // An instance name ended in an earlier declaration's proof is
            // no name here at all.
            self.names.ended_instance_names.clear();
            if self.in_interface_file()
                && matches!(
                    self.peek_ident(),
                    Some("verifying" | "verify" | "termination")
                )
            {
                return Err(self.error(
                    "an interface file cannot select a program body or prove its termination",
                ));
            }
            if self.peek_ident() == Some("import")
                && matches!(self.peek_next(), Some(Token::Ident(_)))
            {
                let import = self.parse_library_import()?;
                if !library_imports.contains(&import) {
                    library_imports.push(import);
                }
            } else if self.peek_ident() == Some("import") {
                imports.push(self.parse_import()?);
            } else if self.peek_ident() == Some("termination") {
                let start = self.positions[self.position].clone();
                self.position += 1;
                if termination_proof.is_some() {
                    return Err(self.error("only one `termination by` block is allowed"));
                }
                self.expect_ident_spelling("by")?;
                termination_proof = Some(self.parse_possibly_empty_tactic_block()?);
                termination_span = Some((start, self.positions[self.position - 1].clone()));
            } else if self.peek_ident() == Some("verifying") {
                verifying_sources.push(self.parse_verifying_source()?);
            } else if self.peek_ident() == Some("verify") {
                self.position += 1;
                let name = if self.verifies_rust() {
                    self.expect_rust_path_name("imported function name")?
                } else if self.verifies_cpp() {
                    let mut path = vec![self.expect_ident("imported function name")?];
                    while self.peek() == Some(&Token::ColonColon) {
                        self.position += 1;
                        path.push(self.expect_ident("function path component")?);
                    }
                    crate::languages::cpp::names::path_name(&path)
                } else {
                    self.expect_c_declaration_ident("imported function name")?
                };
                self.expect(Token::Semicolon)?;
                if !verify_interfaces.insert(name.clone()) {
                    return Err(self.error(format!("duplicate `verify {name};`")));
                }
            } else if let Some(directive @ ("target" | "mode")) =
                self.peek_ident().map(str::to_owned).as_deref()
                && matches!(self.peek_next(), Some(Token::String(_)))
            {
                let slot = if directive == "target" {
                    &mut c_target_name
                } else {
                    &mut c_mode
                };
                if slot.is_some() {
                    return Err(
                        self.error(format!("a Click file declares more than one `{directive}`"))
                    );
                }
                *slot = Some(self.parse_c_target_directive(directive)?);
            } else if self.peek_ident() == Some("arithmetic")
                && matches!(self.peek_next(), Some(Token::String(_)))
            {
                // The migration directive for Integer-default arithmetic,
                // which is now the only reading.
                return Err(self.error(
                    "specification arithmetic is over `Integer` by default; remove the `arithmetic` directive",
                ));
            } else if self.peek_ident() == Some("runtime")
                && matches!(self.peek_next(), Some(Token::String(_)))
            {
                let runtime = self.parse_thread_runtime()?;
                if thread_runtime.is_some() {
                    return Err(self.error("a Click file declares more than one `runtime`"));
                }
                self.import_runtime_contracts(runtime)?;
                thread_runtime = Some(runtime);
            } else if self.peek_ident() == Some("bound") {
                self.parse_bound(
                    &mut bounds,
                    &mut click_function_definitions,
                    &mut theorem_definitions,
                )?;
            } else if self.peek_ident() == Some("instance") {
                self.parse_instance(&mut bounds)?;
            } else if self.peek_ident() == Some("spec") {
                algebraic_type_definitions.push(self.parse_algebraic_type_definition()?);
            } else if self.peek_ident() == Some("type")
                && matches!(self.peek_next(), Some(Token::Ident(_)))
                && self.type_resource_declaration_follows()
            {
                self.skip_type_resource_declaration()?;
            } else if self.peek_ident() == Some("type")
                && matches!(self.peek_next(), Some(Token::Ident(_)))
            {
                algebraic_type_definitions.push(self.parse_primitive_type_definition()?);
            } else if self.peek_ident() == Some("predicate") {
                predicate_definitions.push(self.parse_predicate_definition()?);
            } else if self.peek_ident() == Some("function") {
                click_function_definitions.push(self.parse_click_function_definition(None)?);
            } else if self.peek_ident() == Some("theorem")
                || (self.peek_ident() == Some("axiom")
                    && matches!(self.peek_next(), Some(Token::Ident(_))))
            {
                // An executes conclusion's `as` map is checked against the
                // target contract's proof parameters, including when that
                // contract is declared later. Visit each declaration's tokens
                // once here, then parse it after the contract index is
                // complete.
                deferred_theorems.push(self.position);
                let mut depth = 0usize;
                loop {
                    crate::instrumentation::record_deterministic_work(1);
                    match self.peek() {
                        Some(Token::LBrace) => depth += 1,
                        Some(Token::RBrace) if depth > 0 => {
                            depth -= 1;
                            if depth == 0 {
                                self.position += 1;
                                break;
                            }
                        }
                        None => return Err(self.error("unterminated theorem declaration")),
                        _ => {}
                    }
                    self.position += 1;
                }
            } else if self.peek_ident() == Some("contract") {
                contract_definitions.push(self.parse_contract_definition()?);
            } else if self.peek_ident() == Some("tactic")
                && matches!(self.peek_next(), Some(Token::Ident(_)))
            {
                tactic_definitions.push(self.parse_tactic_definition()?);
            } else if self.peek_ident() == Some("authorized")
                && matches!(self.peek_next(), Some(Token::Ident(next)) if next == "resource" || next == "abstract")
            {
                self.position += 1;
                let is_abstract = self.peek_ident() == Some("abstract");
                let mut definition = self.parse_resource_definition(is_abstract)?;
                definition.authorized = true;
                resource_definitions.push(definition);
            } else if self.peek_ident() == Some("abstract") {
                resource_definitions.push(self.parse_resource_definition(true)?);
            } else if self.peek_ident() == Some("resource") {
                resource_definitions.push(self.parse_resource_definition(false)?);
            } else if self.peek() == Some(&Token::OverrideContract) {
                self.position += 1;
                self.in_override_contract = true;
                let definition = if self.verifies_cpp() && self.peek_ident() == Some("template") {
                    self.parse_cpp_template_contract()
                } else {
                    self.parse_contract_definition()
                };
                self.in_override_contract = false;
                let definition = definition?;
                let method = OverrideImplementation(definition.name().to_owned());
                if override_contracts
                    .insert(method.clone(), definition)
                    .is_some()
                {
                    return Err(self.error(format!(
                        "duplicate implementation interface for `{}`",
                        crate::languages::display_source_names(&method.0),
                    )));
                }
            } else if self.peek() == Some(&Token::CppVirtualInterface) {
                self.position += 1;
                let interface = self.parse_function_block(true)?;
                let method = interface.signature().name().to_owned();
                if cpp_virtual_interfaces
                    .insert(method.clone(), interface)
                    .is_some()
                {
                    return Err(self.error(format!(
                        "duplicate virtual interface for `{}`",
                        crate::languages::display_source_names(&method)
                    )));
                }
            } else if let Some(Token::ReferenceBindingContract(contract)) = self.peek().cloned() {
                self.position += 1;
                self.current_reference_binding = Some((*contract).clone());
                let block = self.parse_function_block(true)?;
                self.current_reference_binding = None;
                if binding_contracts
                    .written
                    .insert((*contract).clone(), block)
                    .is_some()
                {
                    return Err(self.error(format!("duplicate contract for {contract}")));
                }
            } else if self.peek_ident() == Some("extern") {
                function_blocks.push(self.parse_function_block(true)?);
            } else if self.verifies_cpp()
                && self.peek_ident() == Some("template")
                && self.cpp_template_contract_follows()
            {
                contract_definitions.push(self.parse_cpp_template_contract()?);
            } else if self.verifies_cpp() && self.peek_ident() == Some("template") {
                function_blocks.push(self.parse_cpp_template_method()?);
            } else if self.verifies_rust() && self.peek_ident() == Some("impl") {
                self.parse_rust_impl_block(&mut function_blocks)?;
            } else if self.verifies_rust() && self.peek_ident() == Some("trait") {
                self.parse_rust_trait_block(&mut function_blocks)?;
            } else if self.c_library_value_follows() {
                let (name, declaration) = self.parse_c_library_value()?;
                if self
                    .c_library_values
                    .insert(name.clone(), declaration.clone())
                    .is_some()
                {
                    return Err(self.error(format!("duplicate C library value `{name}`")));
                }
                c_library_values.insert(name, declaration);
            } else {
                function_blocks.push(self.parse_function_block(self.in_interface_file())?);
            }
        }

        for (struct_name, definition) in std::mem::take(&mut self.struct_value_types) {
            if algebraic_type_definitions
                .iter()
                .any(|declared: &AlgebraicTypeDefinition| declared.name == definition.name)
            {
                return Err(self.error(format!(
                    "a specification datatype is named `{}`, the name of struct `{struct_name}`'s value",
                    definition.name
                )));
            }
            algebraic_type_definitions.push(definition);
        }
        for definition in &algebraic_type_definitions {
            if self.source_aliases.contains_key(&definition.name) {
                return Err(self.error(format!(
                    "C source alias `{}` conflicts with a specification datatype",
                    definition.name
                )));
            }
        }
        // A crate trait method's implementation, or a C++ override, inherits
        // its interface from the current module or its imports. A call
        // through a trait or a virtual method uses that same contract.
        let cpp = self.language == SourceLanguage::Cpp;
        // Imported blocks are already parsed in their own module's scope.
        let imported_method = |name: &str| {
            imported_callees.iter().find_map(|callee| match callee {
                ImportedCallee::Function(block) if block.signature().name() == name => Some(*block),
                _ => None,
            })
        };
        for (implementation, interface) in std::mem::take(&mut self.rust_trait_implementations) {
            // An override of a method of a class whose object carries state, or
            // of a defining class's method, is stated on its own memory, by its
            // class's definitions.
            if cpp
                && (self.cpp_object_methods.interfaces.contains(&interface)
                    || self.cpp_object_methods.on_memory.contains(&interface))
            {
                // A defining class's override the sidecar does not state has
                // no contract, which verification refuses.
                let class = crate::languages::cpp::names::cpp_display_name(&implementation)
                    .and_then(|path| Some(path.rsplit_once("::")?.0.to_string()));
                if !verifying_sources.is_empty()
                    && !self.cpp_object_methods.on_memory.contains(&implementation)
                    && !class.is_some_and(|class| self.cpp_object_methods.defining.contains(&class))
                {
                    let overridden = if self.cpp_object_methods.on_memory.contains(&interface) {
                        "a method of a class that defines its object's state"
                    } else {
                        "whose class's object carries state"
                    };
                    return Err(ClickError::new(format!(
                        "`{implementation}` overrides `{interface}`, {overridden}: its class \
                         defines that state on its own memory, `class Derived : Base {{ \
                         function f(this) -> T {{ ... }} }}`"
                    ))
                    .at_declaration(&implementation));
                }
                continue;
            }
            let Some(interface) = function_blocks
                .iter()
                .find(|block| block.signature().name() == interface)
                .or_else(|| imported_method(&interface))
                .cloned()
            else {
                continue;
            };
            // An `extern` contract of a C++ override another source defines
            // carries the interface too: the definition must keep it.
            if let Some(block) = function_blocks.iter_mut().find(|block| {
                (cpp || !block.is_external()) && block.signature().name() == implementation
            }) {
                // The importer established the override. Read the base
                // interface on the derived receiver, just as for methods
                // with object state. Keep all other types and qualifiers
                // from the interface for the kernel's refinement check.
                if let Some(contract) =
                    interface.on_override_receiver(block, if cpp { "this" } else { "self" })
                {
                    override_contracts
                        .entry(OverrideImplementation(implementation.clone()))
                        .or_insert(contract);
                }
                let source = if cpp {
                    "the method it overrides"
                } else {
                    "the trait's interface"
                };
                block
                    .inherit_interface(&interface, source)
                    .map_err(|message| {
                        let what = if cpp {
                            "the interface of the virtual method it overrides"
                        } else {
                            "its trait's interface"
                        };
                        ClickError::new(format!(
                            "`{}` cannot inherit {what}: {message}",
                            crate::languages::display_source_names(&implementation)
                        ))
                        .at_declaration(&implementation)
                    })?;
            }
        }
        let instances = std::mem::take(&mut self.rust_generic_instances);
        let implementations = std::mem::take(&mut self.rust_declared_implementations);
        if !instances.is_empty() {
            let imported = imported_callees
                .iter()
                .filter_map(|callee| match callee {
                    ImportedCallee::Function(block) => Some((block.signature().name(), *block)),
                    _ => None,
                })
                .collect::<BTreeMap<_, _>>();
            complete_generic_instances(
                instances,
                &implementations,
                &imported,
                &mut function_blocks,
                &mut override_contracts,
            )?;
        }
        // A virtual call without an object interface uses the method's contract.
        if !self.cpp_dispatches.is_empty() {
            let ordinary_methods = function_blocks
                .iter()
                .map(|block| (block.signature().name(), block))
                .collect::<BTreeMap<_, _>>();
            for method in std::mem::take(&mut self.cpp_dispatches) {
                if let Some(block) = ordinary_methods.get(method.as_str()) {
                    cpp_virtual_interfaces
                        .entry(method.clone())
                        .or_insert_with(|| block.external_contract_as(&method));
                }
            }
        }
        // A method of a class another derives from holds its memory, and a
        // reference to it holds the object class's object: a call that needs
        // the other is refused here, naming what each holds.
        let methods = &self.cpp_object_methods;
        for (caller, calls) in &self.cpp_receiver_calls {
            let caller_class = crate::languages::cpp::names::cpp_display_name(caller)
                .and_then(|path| Some(path.rsplit_once("::")?.0.to_string()));
            for call in calls {
                let callee = &call.method;
                let message = match &call.holder {
                    None => {
                        if call.dispatch != crate::kernel::CallDispatch::CppVirtual {
                            continue;
                        }
                        let (Some((class, method)), Some((_, (root, derived)))) = (
                            methods.dispatches.get(callee),
                            caller_class
                                .as_ref()
                                .and_then(|class| methods.derived_from.get_key_value(class)),
                        ) else {
                            continue;
                        };
                        format!(
                            "`{caller}` calls `{class}::{method}` through `this`, which may be \
                             an object of a class deriving from its class, such as `{derived}`: \
                             the call runs whichever override the object's class selects, which \
                             needs `{root}`'s object, and `{caller}`, stated on its class's \
                             memory, does not hold that object; a qualified call, \
                             `this->{class}::{method}(...)`, runs `{class}::{method}` itself"
                        )
                    }
                    Some(parameter) => {
                        let Some(class) = methods
                            .object_parameters
                            .get(caller)
                            .and_then(|parameters| parameters.get(parameter))
                        else {
                            continue;
                        };
                        if call.dispatch != crate::kernel::CallDispatch::Direct
                            || !methods.on_memory.contains(callee)
                        {
                            continue;
                        }
                        let (root, derived) = &methods.derived_from[class];
                        format!(
                            "`{caller}` calls `{callee}` on `{parameter}`, a reference to \
                             `{class}`, which may be an object of a class deriving from it, such \
                             as `{derived}`: `{parameter}` holds `{root}`'s object, not \
                             `{class}`'s memory, on which `{callee}` is stated"
                        )
                    }
                };
                return Err(ClickError::new(
                    crate::languages::display_source_names(&message).into_owned(),
                )
                .with_kind(ClickErrorKind::Unsupported)
                .at_declaration(&crate::languages::display_source_names(caller)));
            }
        }
        let end = self.position;
        for position in deferred_theorems {
            self.position = position;
            theorem_definitions.push(self.parse_theorem_definition(None)?);
        }
        self.position = end;
        let mut program_function_names = self
            .locals_by_function
            .iter()
            .filter_map(|(source, info)| {
                info.execution_name
                    .as_ref()
                    .map(|target| (source.clone(), target.clone()))
            })
            .collect::<BTreeMap<_, _>>();
        for block in &function_blocks {
            let signature = block.signature();
            if let Some(source) = &signature.c_source {
                let (_, name) = signature
                    .name()
                    .rsplit_once("::")
                    .expect("qualified C head");
                if let Some(target) = self
                    .qualified_functions
                    .get(&(source.clone(), name.to_string()))
                {
                    program_function_names
                        .insert(signature.name().to_string(), target.execution.clone());
                }
            }
        }
        // A declaration can imply a library module as it is read: a slice
        // type in a Rust sidecar brings in the module that defines `Slice`.
        for identity in &self.implied_library_modules {
            let identity = (*identity).to_string();
            if !library_imports.contains(&identity) {
                library_imports.push(identity);
            }
        }
        let c_target = self.resolve_c_target(c_target_name, c_mode)?;
        let file =
            ClickFile {
                record_sizes: std::sync::Arc::new(
                    self.struct_layouts
                        .iter()
                        .filter_map(|(name, layout)| {
                            Some((ProgramType::struct_type(name), layout.size().bytes()?))
                        })
                        .chain(self.union_layouts.iter().map(|(name, layout)| {
                            (ProgramType::union_type(name), layout.size_bytes())
                        }))
                        .collect(),
                ),
                program_function_names: std::sync::Arc::new(program_function_names),
                imports,
                library_imports,
                verifying_sources,
                verify_interfaces,
                c_library_values,
                c_target,
                thread_runtime: thread_runtime.unwrap_or_default(),
                bounds: bounds.into(),
                algebraic_type_definitions,
                predicate_definitions,
                click_function_definitions,
                resource_definitions,
                theorem_definitions,
                contract_definitions,
                function_blocks,
                cpp_virtual_interfaces,
                override_contracts,
                binding_contracts,
                tactic_definitions,
                termination_proof,
                termination_span,
                declaration_owners: BTreeMap::new(),
                entry_module: None,
                imported_sidecars: Vec::new(),
                addressed_names: std::mem::take(&mut self.addressed_names)
                    .into_iter()
                    .collect(),
                source_spans: std::sync::Arc::new(SourceSpans {
                    proof_blocks: std::mem::take(&mut self.proof_block_spans),
                    proof_clauses: std::mem::take(&mut self.proof_clause_spans),
                    implicit_proofs: std::mem::take(&mut self.implicit_proof_spans),
                }),
            };
        Ok(file)
    }

    fn parse_import(&mut self) -> Result<ImportDeclaration, ClickError> {
        let position = self
            .here()
            .unwrap_or_else(|| crate::source::SourcePosition::new(1, 1));
        self.expect_ident_spelling("import")?;
        let path = self.expect_string("Click module path")?;
        self.expect(Token::Semicolon)?;
        Ok(ImportDeclaration { path, position })
    }

    /// `import click::a::b;`: the Click library module `library/a/b.click`.
    fn parse_library_import(&mut self) -> Result<String, ClickError> {
        self.expect_ident_spelling("import")?;
        let at = self.error_context();
        let mut segments = vec![self.expect_ident("a Click library module path")?];
        let mut selected = Vec::new();
        while self.peek() == Some(&Token::ColonColon) {
            self.expect(Token::ColonColon)?;
            // `click::list::{append, length}` selects names of the module.
            if self.peek() == Some(&Token::LBrace) {
                self.expect(Token::LBrace)?;
                loop {
                    selected.push(self.expect_ident("a declaration name to import")?);
                    if self.peek() == Some(&Token::Comma) {
                        self.expect(Token::Comma)?;
                        continue;
                    }
                    break;
                }
                self.expect(Token::RBrace)?;
                break;
            }
            segments.push(self.expect_ident("a Click library module name")?);
        }
        self.expect(Token::Semicolon)?;
        let spelling = segments.join("::");
        if segments.len() < 2 || segments[0] != "click" {
            return Err(self.error_at(
                at,
                format!(
                    "`import {spelling};` names no Click library module; library modules are \
                     written `click::name`, and a project file is imported by a quoted path"
                ),
            ));
        }
        let module_path = segments[1..].iter().map(String::as_str).collect::<Vec<_>>();
        let Some(identity) = names::module_identity(&module_path) else {
            let available = super::CLICK_LIBRARY_MODULES
                .iter()
                .map(|(module, _)| super::library_module_path(module))
                .collect::<Vec<_>>()
                .join(", ");
            return Err(self.error_at(
                at,
                format!("unknown Click library module `{spelling}`; the library has {available}"),
            ));
        };
        for name in &selected {
            if !names::module_declares(identity, name) {
                return Err(self.error_at(
                    at.clone(),
                    format!("Click library module `{spelling}` declares no `{name}` to import"),
                ));
            }
        }
        Ok(identity.to_string())
    }

    /// `tactic name(p: type, ...) { clauses } by { proof }`.
    ///
    /// The clauses are a function contract's, parsed by the function-block
    /// parser so binders, `old`, and `decreases` mean what they mean there.
    /// A tactic runs no code, so it has no result, no exceptional outcome,
    /// and may not diverge; it must be proved by its own `by` block.
    fn parse_tactic_definition(&mut self) -> Result<TacticDefinition, ClickError> {
        self.expect_ident_spelling("tactic")?;
        let start = self.error_context();
        if is_builtin_tactic_spelling(self.peek_ident().unwrap_or_default()) {
            return Err(self.error(format!(
                "tactic `{}` would shadow the built-in tactic of the same name",
                self.peek_ident().unwrap_or_default()
            )));
        }
        // A tactic's own name is applicable inside its body: a recursive
        // application is the induction hypothesis, ranked by its `decreases`.
        // Only earlier tactics and itself are applicable, so tactics cannot
        // be mutually recursive.
        let declared_name = self.peek_ident().unwrap_or_default().to_string();
        if !self.tactic_names.insert(declared_name.clone()) {
            return Err(self.error_at(
                start.clone(),
                format!("tactic `{declared_name}` is declared twice"),
            ));
        }
        self.pending_tactic_signature = true;
        let function_block = self.parse_function_block(false);
        self.pending_tactic_signature = false;
        let function_block = function_block?;
        let name = function_block.signature().name().to_string();
        let refuse = |parser: &Self, message: &str| {
            Err(parser.error_at(start.clone(), format!("tactic `{name}`: {message}")))
        };
        if function_block.signature().diverges() {
            return refuse(
                self,
                "a tactic may not declare `diverges`; a tactic that need not terminate could prove anything",
            );
        }
        if function_block.grouped_proof().is_none() {
            return refuse(self, "a tactic must be proved by a `by { ... }` block");
        }
        if !function_block.constructs().is_empty()
            || !function_block.exceptional_ensures().is_empty()
        {
            return refuse(
                self,
                "a tactic runs no code, so it has no `constructs` or `exceptional ensures` clauses",
            );
        }
        if function_block
            .ensures()
            .iter()
            .any(|clause| !matches!(clause.proof(), SourceProof::Default))
        {
            return refuse(
                self,
                "an `ensures` of a tactic is proved by the tactic's `by` block, not by its own",
            );
        }
        Ok(TacticDefinition::new(function_block))
    }

    fn parse_contract_definition(&mut self) -> Result<ContractDefinition, ClickError> {
        self.expect_ident_spelling("contract")?;
        // The retired form put proof parameters before the C signature:
        // `contract Read(cell: marked_cell(p)) for int32(int32* p)`. A name
        // followed directly by `(` can only be that form, since a C head
        // starts with its return type.
        if let Some(name) = self.peek_ident()
            && self.peek_next() == Some(&Token::LParen)
        {
            return Err(self.error(format!(
                "`contract {name}(...) for ...` is retired; write the C declaration and \
                 declare each resource handle in the body, as in \
                 `contract int32 {name}(int32* p) {{ owns cell: marked_cell(p); ... }}`"
            )));
        }
        let previous_in_contract = std::mem::replace(&mut self.in_contract_definition, true);
        self.contract_value_parameters.clear();
        let function_block = self.parse_function_block(false);
        self.in_contract_definition = previous_in_contract;
        let function_block = function_block?;
        let value_parameters = std::mem::take(&mut self.contract_value_parameters)
            .into_iter()
            .map(|parameter| parameter.name)
            .collect::<Vec<_>>();
        if !self.in_override_contract {
            self.contract_value_parameter_names.insert(
                function_block.signature().name().to_string(),
                value_parameters.clone(),
            );
        }
        if function_block.decreases().is_some()
            || function_block.grouped_proof().is_some()
            || !function_block.constructs().is_empty()
            || function_block
                .ensures()
                .iter()
                .any(|clause| !matches!(clause.proof(), SourceProof::Default))
        {
            return Err(self.error(
                "named contracts cannot carry proofs, `decreases`, or `constructs` clauses",
            ));
        }
        let definition = ContractDefinition::from_block(function_block, value_parameters);
        if !self.in_override_contract {
            let name = definition.name().to_string();
            self.contract_resource_binders
                .entry(name.clone())
                .or_default();
            self.contract_parameter_types.insert(
                name.clone(),
                spec_parameter_types(definition.function_block().signature().parameters()),
            );
            self.contract_proof_bindings.insert(
                name,
                definition.proof_parameters.clone().unwrap_or_default(),
            );
        }
        Ok(definition)
    }

    fn parse_algebraic_type_definition(&mut self) -> Result<AlgebraicTypeDefinition, ClickError> {
        self.expect_ident_spelling("spec")?;
        self.expect_ident_spelling("enum")?;
        let (name, type_parameters) = self.parse_algebraic_type_head()?;
        if super::LIBRARY_PRIMITIVE_TYPES.contains(&name.as_str()) {
            return Err(self.error(format!(
                "`{name}` is a Click library primitive type; a `spec enum` cannot redeclare it"
            )));
        }
        self.expect(Token::LBrace)?;
        let mut variants = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            let variant_name = self.expect_ident("variant name")?;
            let mut fields = Vec::new();
            if self.peek() == Some(&Token::LParen) {
                self.position += 1;
                if self.peek() != Some(&Token::RParen) {
                    loop {
                        fields.push(self.parse_algebraic_field_type(&type_parameters)?);
                        match self.peek() {
                            Some(Token::Comma) => self.position += 1,
                            Some(Token::RParen) => break,
                            Some(token) => {
                                return Err(self.error(format!(
                                    "expected `,` or `)` after variant field, got {}",
                                    token.describe()
                                )));
                            }
                            None => return Err(self.error("expected `)` after variant fields")),
                        }
                    }
                }
                self.expect(Token::RParen)?;
            }
            variants.push(AlgebraicVariantDefinition {
                name: variant_name,
                fields,
            });
            if self.peek() == Some(&Token::Comma) {
                self.position += 1;
            } else if self.peek() != Some(&Token::RBrace) {
                return Err(self.error("expected `,` or `}` after algebraic datatype variant"));
            }
        }
        self.expect(Token::RBrace)?;
        Ok(AlgebraicTypeDefinition {
            name,
            type_parameters,
            variants,
            primitive: false,
            struct_value: None,
        })
    }

    /// `type Vec<T>;` in a Click library module: a primitive type with no
    /// definition, like `uint32`. Its meaning is the library's bodyless
    /// functions over it and the axioms that relate them.
    /// Whether a `type` at the cursor declares a type resource, `type
    /// Box<T> { ... }`: its head is followed by a body, not by `;`.
    /// The index of the `}` closing the block the cursor is in, just after
    /// its `{`.
    fn closing_brace(&self) -> Result<usize, ClickError> {
        let mut depth = 0usize;
        for (at, token) in self.tokens.iter().enumerate().skip(self.position) {
            match token {
                Token::LBrace => depth += 1,
                Token::RBrace if depth == 0 => return Ok(at),
                Token::RBrace => depth -= 1,
                _ => {}
            }
        }
        Err(self.error("unclosed block"))
    }

    fn type_resource_declaration_follows(&self) -> bool {
        self.tokens[self.position..]
            .iter()
            .find(|token| matches!(token, Token::LBrace | Token::Semicolon))
            == Some(&Token::LBrace)
    }

    /// A type resource declaration, `type Box<T> { owns ...; }`. The Rust
    /// front end reads the library's declarations where it derives the
    /// authority a value's type grants
    /// (`rust_reference_authority::type_resources`); a source names only a
    /// type the library declares.
    fn skip_type_resource_declaration(&mut self) -> Result<(), ClickError> {
        self.expect_ident_spelling("type")?;
        let name = self.expect_ident("type name")?;
        if !rust_reference_authority::declares_type_resource(&name) {
            return Err(self.error(format!(
                "`type {name} {{ ... }}` declares a type resource, which only the Click library declares"
            )));
        }
        let mut depth = 0usize;
        while let Some(token) = self.peek().cloned() {
            self.position += 1;
            match token {
                Token::LBrace => depth += 1,
                Token::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(());
                    }
                }
                _ => {}
            }
        }
        Err(self.error(format!("unterminated `type {name}` declaration")))
    }

    fn parse_primitive_type_definition(&mut self) -> Result<AlgebraicTypeDefinition, ClickError> {
        if !self.library_primitives {
            return Err(self.error(
                "a primitive `type` declaration is reserved for the Click library; declare a `spec enum` instead",
            ));
        }
        self.expect_ident_spelling("type")?;
        let (name, type_parameters) = self.parse_algebraic_type_head()?;
        if !super::LIBRARY_PRIMITIVE_TYPES.contains(&name.as_str()) {
            return Err(self.error(format!(
                "`{name}` is not a Click library primitive type; list it in `LIBRARY_PRIMITIVE_TYPES`"
            )));
        }
        self.expect(Token::Semicolon)?;
        Ok(AlgebraicTypeDefinition {
            name,
            type_parameters,
            variants: Vec::new(),
            primitive: true,
            struct_value: None,
        })
    }

    fn parse_algebraic_type_head(&mut self) -> Result<(String, Vec<String>), ClickError> {
        let name = self.expect_ident("algebraic datatype name")?;
        if name == "Integer" {
            return Err(self.error("`Integer` is reserved for the mathematical specification type"));
        }
        let mut type_parameters = Vec::new();
        if self.peek() == Some(&Token::LessThan) {
            self.position += 1;
            loop {
                type_parameters.push(self.expect_ident("type parameter")?);
                match self.peek() {
                    Some(Token::Comma) => self.position += 1,
                    Some(Token::GreaterThan) => {
                        self.position += 1;
                        break;
                    }
                    Some(token) => {
                        return Err(self.error(format!(
                            "expected `,` or `>` after type parameter, got {}",
                            token.describe()
                        )));
                    }
                    None => return Err(self.error("expected `>` after type parameter")),
                }
            }
        }
        Ok((name, type_parameters))
    }

    fn parse_algebraic_field_type(
        &mut self,
        type_parameters: &[String],
    ) -> Result<AlgebraicFieldType, ClickError> {
        if let Some(slice) = self
            .take_rust_slice_value_type()?
            .map_or_else(|| self.take_builtin_slice_type(), |slice| Ok(Some(slice)))?
        {
            return Ok(AlgebraicFieldType::C {
                interface_type: slice,
                object_class: None,
            });
        }
        let rust_type = if self
            .peek_ident()
            .is_some_and(|name| type_parameters.iter().any(|parameter| parameter == name))
        {
            None
        } else {
            self.parse_rust_click_type()?
        };
        let name = match &rust_type {
            Some(_) => String::new(),
            None => self
                .peek_ident()
                .ok_or_else(|| self.error("expected algebraic variant field type"))?
                .to_string(),
        };
        if rust_type.is_none() && type_parameters.iter().any(|parameter| parameter == &name) {
            self.position += 1;
            if self.peek() == Some(&Token::Star) {
                self.position += 1;
                let mut ty =
                    InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(&name)).ptr();
                while self.peek() == Some(&Token::Star) {
                    self.position += 1;
                    ty = ty.ptr();
                }
                return Ok(AlgebraicFieldType::C {
                    interface_type: ty,
                    object_class: None,
                });
            }
            return Ok(AlgebraicFieldType::Parameter(name));
        }
        if rust_type.is_some() || is_c_type_keyword(&name) {
            let parsed = match rust_type {
                Some(parsed) => parsed,
                None => self.parse_type()?,
            };
            if !algebraic_field_c_type_supported(parsed.interface_type) {
                return Err(self.error(
                    "algebraic datatype fields must be C scalar, data-pointer, or algebraic values",
                ));
            }
            // Only a declared `struct tag*` records a tag: a bare
            // `struct tag` is not a pointer to a laid-out object and a
            // `struct tag**` does not point at one either, so neither is a
            // memory base in a match arm.
            let object_class = self.declared_object_class(&parsed);
            return Ok(AlgebraicFieldType::C {
                interface_type: parsed.interface_type,
                object_class,
            });
        }
        if name == "Integer" {
            self.position += 1;
            return Ok(AlgebraicFieldType::Integer);
        }

        self.position += 1;
        if self.peek() == Some(&Token::LessThan) {
            if self.algebraic_type_nesting >= ALGEBRAIC_TYPE_NESTING_LIMIT {
                return Err(self.error(format!(
                    "algebraic datatype nesting exceeds Click's supported depth of {ALGEBRAIC_TYPE_NESTING_LIMIT}"
                )));
            }
            self.algebraic_type_nesting += 1;
            let result = self.parse_algebraic_field_type_arguments(name, type_parameters);
            self.algebraic_type_nesting -= 1;
            return result;
        }
        Ok(AlgebraicFieldType::Algebraic {
            name,
            arguments: Vec::new(),
        })
    }

    fn parse_algebraic_field_type_arguments(
        &mut self,
        name: String,
        type_parameters: &[String],
    ) -> Result<AlgebraicFieldType, ClickError> {
        self.position += 1;
        let mut arguments = Vec::new();
        loop {
            arguments.push(self.parse_algebraic_field_type(type_parameters)?);
            match self.peek() {
                Some(Token::Comma) => self.position += 1,
                Some(Token::GreaterThan) => {
                    self.position += 1;
                    break;
                }
                Some(Token::ShiftRight) => {
                    self.tokens[self.position] = Token::GreaterThan;
                    break;
                }
                Some(token) => {
                    return Err(self.error(format!(
                        "expected `,` or `>` after datatype argument, got {}",
                        token.describe()
                    )));
                }
                None => return Err(self.error("expected `>` after datatype arguments")),
            }
        }
        Ok(AlgebraicFieldType::Algebraic { name, arguments })
    }

    /// Resolve default names as a group so duplicate stems never pick a
    /// source based on the order of the verifying declarations.
    fn index_default_source_aliases(&mut self) {
        if self.language != SourceLanguage::C {
            return;
        }
        let mut explicit_names = BTreeSet::new();
        let mut explicitly_aliased_sources = BTreeSet::new();
        let mut candidates = BTreeMap::<&str, BTreeSet<&str>>::new();
        crate::instrumentation::record_deterministic_work(self.tokens.len());
        for (index, window) in self.tokens.windows(3).enumerate() {
            let [Token::Ident(keyword), Token::String(path), next] = window else {
                continue;
            };
            if keyword != "verifying" || SourceLanguage::of_source_path(path) != SourceLanguage::C {
                continue;
            }
            match next {
                Token::Semicolon => {
                    let Some(stem) = std::path::Path::new(path)
                        .file_stem()
                        .and_then(|s| s.to_str())
                    else {
                        continue;
                    };
                    let mut chars = stem.chars();
                    if chars.next().is_some_and(tokenizer::is_ident_start)
                        && chars.all(tokenizer::is_ident_continue)
                        && !matches!(stem, "click" | "program")
                        && rust_syntax::click_numeric_cast_type(stem).is_none()
                        && !self.symbols.declares(names::DeclarationKind::Enum, stem)
                        && !names::is_library_qualifier(stem)
                    {
                        candidates.entry(stem).or_default().insert(path);
                    }
                }
                Token::Ident(word) if word == "as" => {
                    if let Some(Token::Ident(alias)) = self.tokens.get(index + 3) {
                        explicit_names.insert(alias.as_str());
                        explicitly_aliased_sources.insert(path.as_str());
                    }
                }
                _ => {}
            }
        }
        for (alias, mut paths) in candidates {
            if explicit_names.contains(alias) {
                continue;
            }
            paths.retain(|path| !explicitly_aliased_sources.contains(path));
            match paths.len() {
                0 => {}
                1 => {
                    let path = paths.first().expect("one default source");
                    self.source_aliases
                        .insert(alias.to_string(), path.to_string());
                }
                _ => {
                    self.ambiguous_default_source_aliases.insert(
                        alias.to_string(),
                        paths.into_iter().map(str::to_string).collect(),
                    );
                }
            }
        }
    }

    fn lookup_source_alias(&self, alias: &str) -> Result<Option<&String>, ClickError> {
        if let Some(paths) = self.ambiguous_default_source_aliases.get(alias) {
            let mut paths = paths.iter();
            let first = paths.next().expect("at least two default sources");
            let second = paths.next().expect("at least two default sources");
            return Err(self.error(format!(
                "ambiguous default C source alias `{alias}` matches `{first}` and `{second}`. Use `as` to give the sources distinct aliases"
            )));
        }
        Ok(self.source_aliases.get(alias))
    }

    fn parse_verifying_source(&mut self) -> Result<String, ClickError> {
        self.expect_ident_spelling("verifying")?;
        let source_path = self.expect_string("C source path")?;
        if self.peek_ident() == Some("as") {
            self.position += 1;
            let alias = self.expect_ident("C source alias")?;
            self.refuse_cast_type_binder(&alias)?;
            if alias == "program" {
                return Err(self.error(
                    "`program` names the verified program's bindings (`program::name`) and cannot be a source alias",
                ));
            }
            if self
                .source_aliases
                .insert(alias.clone(), source_path.clone())
                .is_some()
            {
                return Err(self.error(format!("duplicate C source alias `{alias}`")));
            }
        }
        self.expect(Token::Semicolon)?;
        if SourceLanguage::of_source_path(&source_path) == SourceLanguage::Rust {
            self.language = SourceLanguage::Rust;
        }
        Ok(source_path)
    }

    /// Parses `target "x86_64-unknown-linux-gnu";` or
    /// `mode "kernel";`, which together select the C implementation
    /// target this file's C sources are preprocessed and verified under. The
    /// pair resolves through `CTarget::from_parts` once the file is parsed,
    /// as the pre-parse scan in `expansion` resolves it, so the two never
    /// drift apart.
    fn parse_c_target_directive(
        &mut self,
        directive: &str,
    ) -> Result<(String, Option<SourcePosition>), ClickError> {
        self.expect_ident_spelling(directive)?;
        let at = self.error_context();
        let name = self.expect_string(if directive == "target" {
            "C target name"
        } else {
            "C mode name"
        })?;
        self.expect(Token::Semicolon)?;
        Ok((name, at))
    }

    /// Resolves the file's `target` and `mode` directives, each with
    /// where it was written, so a refused name points at its own directive.
    fn resolve_c_target(
        &self,
        target: Option<(String, Option<SourcePosition>)>,
        mode: Option<(String, Option<SourcePosition>)>,
    ) -> Result<Option<crate::languages::c::target::CTarget>, ClickError> {
        use crate::languages::c::target::CTarget;
        if target.is_none() && mode.is_none() {
            return Ok(None);
        }
        if let Some((name, at)) = &target {
            CTarget::from_parts(Some(name), None)
                .map_err(|error| self.error_at(at.clone(), error))?;
        }
        CTarget::from_parts(
            target.as_ref().map(|(name, _)| name.as_str()),
            mode.as_ref().map(|(name, _)| name.as_str()),
        )
        .map(Some)
        .map_err(|error| self.error_at(mode.and_then(|(_, at)| at), error))
    }

    fn parse_thread_runtime(
        &mut self,
    ) -> Result<crate::languages::c::thread_runtime::CThreadRuntime, ClickError> {
        self.expect_ident_spelling("runtime")?;
        let at = self.error_context();
        let name = self.expect_string("C thread runtime name")?;
        self.expect(Token::Semicolon)?;
        crate::languages::c::thread_runtime::CThreadRuntime::from_name(&name).ok_or_else(|| {
            self.error_at(
                at,
                format!("unknown C thread runtime `{name}`; accepted runtime is `modeled-pthread`"),
            )
        })
    }

    fn is_qualified_program_name(&self) -> bool {
        let is_source_alias = |name: &str| {
            self.source_aliases.contains_key(name)
                || self.ambiguous_default_source_aliases.contains_key(name)
        };
        if let Some(written) = self
            .here()
            .and_then(|position| self.symbols.written_path(&position))
        {
            return written
                .split_once("::")
                .is_some_and(|(alias, _)| is_source_alias(alias));
        }
        self.peek_next() == Some(&Token::ColonColon)
            && self.peek_ident().is_some_and(is_source_alias)
    }

    fn parse_c_source_member(&mut self) -> Result<(String, String), ClickError> {
        let written = self.expect_c_declaration_ident("C source alias")?;
        let (alias, name) = match written.split_once("::") {
            Some((alias, name)) => (alias.to_string(), name.to_string()),
            None => {
                self.expect(Token::ColonColon)?;
                (written, self.expect_ident("C declaration name")?)
            }
        };
        Ok((alias, name))
    }

    fn parse_qualified_program_name(&mut self) -> Result<(String, ProgramExpression), ClickError> {
        let (alias, mut name) = self.parse_c_source_member()?;
        if self.peek() == Some(&Token::ColonColon) {
            self.expect(Token::ColonColon)?;
            let local = self.expect_ident("function-local static name")?;
            name = format!("{name}::{local}");
        }
        let qualified = format!("{alias}::{name}");
        let source = self
            .lookup_source_alias(&alias)?
            .ok_or_else(|| self.error(format!("unknown C source alias `{alias}`")))?;
        let expression = match &self.qualified_objects {
            None => ProgramExpression::Variable((qualified.clone()).into()),
            Some(objects) => objects
                .get(source)
                .and_then(|objects| objects.get(&name))
                .map(|object| {
                    if object.ambiguous {
                        Err(self.error(format!("ambiguous function-local static `{qualified}`: multiple block scopes declare this name")))
                    } else {
                        Ok(object.expression.clone())
                    }
                })
                .ok_or_else(|| {
                    self.error(format!(
                        "no supported C object `{qualified}` in `{source}`"
                    ))
                })??,
        };
        Ok((qualified, expression))
    }

    fn qualified_object(&self, name: &str) -> Option<&QualifiedCObject> {
        let (alias, name) = name.split_once("::")?;
        self.qualified_objects
            .as_ref()?
            .get(self.source_aliases.get(alias)?)?
            .get(name)
    }

    fn parse_segment_primary(&mut self) -> Result<(SyntaxTerm, ProgramExpression), ClickError> {
        if let Some(expression) = self.take_binding_reference(false)? {
            let lowered = contract_expression_as_program_expression(&expression)
                .ok_or_else(|| self.error("a C declaration reference must denote a C place"))?;
            return Ok((expression, lowered));
        }
        if self.peek_next() == Some(&Token::ColonColon) {
            let (name, expression) = self.parse_qualified_program_name()?;
            return Ok((
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name).into())),
                expression,
            ));
        }
        let expression = self
            .parse_ensure_primary()?
            .to_kernel_specification_expression();
        // A resource can be lowered outside the declaration's frame.
        // Retain the global's immediate row type even in that environment.
        let lowered = match &expression {
            ProgramExpression::Variable(crate::kernel::BindingName::Named(name))
                if let Some(row) = self
                    .names
                    .object_declarations
                    .get(name)
                    .and_then(|array| array.array_element_type()) =>
            {
                crate::kernel::program_expression::cast(expression.clone(), row.ptr())
            }
            _ => expression.clone(),
        };
        Ok((SyntaxTerm::ProgramExpression(expression), lowered))
    }

    fn parse_predicate_definition(&mut self) -> Result<PredicateDefinition, ClickError> {
        self.expect_ident_spelling("predicate")?;
        let name = self.expect_ident("predicate name")?;
        let (type_parameters, type_bounds) = self.parse_click_type_parameters()?;
        let previous_type_parameters = self.names.replace(
            NameKind::TypeParameter,
            type_parameters.iter().cloned().collect(),
        );
        self.expect(Token::LParen)?;
        let parsed_parameters = self.parse_click_parameters()?;
        self.expect(Token::RParen)?;
        self.expect(Token::LBrace)?;
        let (parameters, previous_parameters) = self.names.install_parameters(parsed_parameters);
        let body = self.parse_proposition()?;
        self.names.replace_parameters(previous_parameters);
        self.names
            .replace(NameKind::TypeParameter, previous_type_parameters);
        self.expect(Token::RBrace)?;
        if let Some(owner) = rust_generic_states::owner_read_at_a_point(&parameters, &body) {
            return Err(self.error(format!(
                "predicate `{name}` reads `{owner}` at another program point, where its type \
                 parameter can own memory; take the two values as two parameters"
            )));
        }
        Ok(PredicateDefinition {
            name,
            type_parameters,
            type_bounds,
            parameters,
            body,
        })
    }

    fn parse_click_function_definition(
        &mut self,
        member: Option<(&str, &str)>,
    ) -> Result<ClickFunctionDefinition, ClickError> {
        self.expect_ident_spelling("function")?;
        let mut name = self.expect_ident("function name")?;
        let (type_parameters, type_bounds) = if let Some((owner, parameter)) = member {
            if name.contains("::") {
                return Err(self.error("a bound declares an unqualified operation name"));
            }
            name = format!("{owner}::{name}");
            bound_items::member_parameters(owner, parameter)
        } else {
            self.parse_click_type_parameters()?
        };
        let previous_type_parameters = self.names.replace(
            NameKind::TypeParameter,
            type_parameters.iter().cloned().collect(),
        );
        self.expect(Token::LParen)?;
        let parsed_parameters = self
            .parse_parameters_with_resources_and_functions(false, true)
            .map(|(parameters, _)| parameters)?;
        self.expect(Token::RParen)?;
        self.expect(Token::Arrow)?;
        let (return_type, parsed_c_return_type) = self.parse_click_type()?;
        if matches!(return_type, ClickType::Function { .. }) {
            return Err(
                self.error("specification function declaration results are not supported yet")
            );
        }

        let return_object_class = parsed_c_return_type
            .as_ref()
            .and_then(|parsed| self.declared_object_class(parsed));
        if let Some(parsed_return_type) = parsed_c_return_type {
            if parsed_return_type.interface_type.struct_name().is_some() {
                return Err(self.error("only pointer-to-struct types are supported"));
            }
            if parsed_return_type.interface_type == InterfaceType::Void {
                return Err(self.error("pure Click functions must return a value"));
            }
        }
        let decreases = if self.peek_ident() == Some("decreases") {
            self.position += 1;
            Some(self.parse_measure_component()?)
        } else {
            None
        };
        if member.is_some() && self.peek() != Some(&Token::Semicolon) {
            return Err(self.error("a bound declares a signature ending with `;`"));
        }
        // A primitive operation of the Click library, `function len<T>(v:
        // Vec<T>) -> uint64;`, has no definition: its axioms say what it is.
        if self.peek() == Some(&Token::Semicolon) {
            if member.is_none() && !self.library_primitives {
                return Err(self.error(format!(
                    "function `{name}` needs a body; only the Click library declares a function without one"
                )));
            }
            if decreases.is_some() {
                return Err(self.error(format!(
                    "function `{name}` has no body, so it has no recursion to measure"
                )));
            }
            self.position += 1;
            self.names
                .replace(NameKind::TypeParameter, previous_type_parameters);
            return Ok(ClickFunctionDefinition {
                name,
                type_parameters,
                type_bounds,
                parameters: parsed_parameters.parameters,
                return_type,
                return_object_class,
                decreases: None,
                body: None,
            });
        }
        self.expect(Token::LBrace)?;
        let (parameters, previous_parameters) = self.names.install_parameters(parsed_parameters);
        let shadowed_callbacks = parameters
            .iter()
            .filter(|parameter| matches!(parameter.click_type(), ClickType::Function { .. }))
            .map(|parameter| {
                self.bind_let_operand(parameter.name(), Some(parameter.click_type()), None)
            })
            .collect();
        let body = if return_type == ClickType::Proposition {
            self.parse_proposition()
                .map(|body| SyntaxTerm::Proposition(Box::new(body)))
        } else {
            self.parse_branch_value(return_type == ClickType::Program(InterfaceType::Bool))
        };
        self.unbind_let_operands(shadowed_callbacks);
        let body = body?;
        // A `-> Integer` body is read where its result is used.
        let body = if return_type == ClickType::Integer {
            self.at_integer_position(body)
        } else if return_type == ClickType::Program(InterfaceType::UInt128)
            && integer_inference::contextual(&body)
        {
            // Unsuffixed operands need the full result width. There is
            // no C promotion from an int literal to a Click uint128 sum.
            self.integer_type_context(body, return_type.clone())?
        } else {
            body
        };
        self.names.replace_parameters(previous_parameters);
        self.names
            .replace(NameKind::TypeParameter, previous_type_parameters);
        self.expect(Token::RBrace)?;
        Ok(ClickFunctionDefinition {
            name,
            type_parameters,
            type_bounds,
            parameters,
            return_type,
            return_object_class,
            decreases,
            body: Some(body),
        })
    }

    fn parse_resource_definition(
        &mut self,
        is_abstract: bool,
    ) -> Result<ResourceDefinition, ClickError> {
        // A generic resource's instance binds its abstract arguments, which
        // its parameters and body read as abstract types.
        let previous_abstract = self.rust_abstract_type_parameters.clone();
        let previous_copy = self.rust_copy_bounds.clone();
        let previous_parameters = self.names.take(NameKind::TypeParameter);
        let definition = self.parse_resource_definition_binding(is_abstract);
        self.names
            .replace(NameKind::TypeParameter, previous_parameters);
        self.rust_abstract_type_parameters = previous_abstract;
        self.rust_copy_bounds = previous_copy;
        definition
    }

    fn parse_resource_definition_binding(
        &mut self,
        is_abstract: bool,
    ) -> Result<ResourceDefinition, ClickError> {
        if is_abstract {
            self.expect_ident_spelling("abstract")?;
        }
        self.expect_ident_spelling("resource")?;
        let name = self.expect_resource_family_name()?;
        if self.verifies_rust()
            && self.peek() == Some(&Token::LessThan)
            && !self.parse_rust_generic_parameters()?.is_empty()
        {
            return Err(self.error("a resource's type parameters are abstract types"));
        }
        // A Click resource can use the same rigid parameters
        // as a theorem, including in algebraic model fields.
        if self.language == SourceLanguage::C && name.contains('<') {
            let (parameters, _) = self.parse_click_type_parameters()?;
            self.names
                .replace(NameKind::TypeParameter, parameters.into_iter().collect());
        }
        // A C++ generic resource's instance at abstract arguments binds them
        // after the token naming the instance.
        if self.verifies_cpp() && self.peek() == Some(&Token::LessThan) {
            self.position += 1;
            loop {
                let parameter = self.expect_ident("resource type parameter")?;
                self.rust_abstract_type_parameters.insert(parameter);
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
            self.expect(Token::GreaterThan)?;
        }
        self.expect(Token::LParen)?;
        // The definition's instances and hidden fields are its own: they are
        // bound in a scope that ends with it, over tables it starts empty.
        let definition_scope = self.names.scope();
        let previous_resource_bindings = std::mem::take(&mut self.names.resource_bindings);
        let previous_resource_targets = std::mem::take(&mut self.names.resource_targets);
        let previous_definition = std::mem::replace(&mut self.in_resource_definition, true);
        let (parsed_parameters, resource_parameters) = self.parse_resource_parameters()?;
        self.expect(Token::RParen)?;
        for parameter in &resource_parameters {
            let ResourceClause::Named { binding, .. } = parameter else {
                unreachable!()
            };
            if parsed_parameters
                .parameters
                .iter()
                .any(|ordinary| ordinary.name() == binding.name)
            {
                return Err(self.error(format!("duplicate resource parameter `{}`", binding.name)));
            }
        }
        let (parameters, previous_parameters) = self.names.install_parameters(parsed_parameters);
        let previous_contract_bindings = self.names.take(NameKind::ContractBinding);
        let previous_hidden = std::mem::take(&mut self.names.hidden_child_fields);
        let composite_body = match self.peek() {
            Some(Token::Semicolon) if is_abstract => {
                self.position += 1;
                None
            }
            Some(Token::Semicolon) => {
                return Err(self
                    .error("a resource without a body must be declared with `abstract resource`"));
            }
            Some(Token::LBrace) if !is_abstract => {
                let mut body = self.parse_composite_resource_body(&name)?;
                if self.verifies_rust() && body.fields.is_empty() && body.matched.is_some() {
                    rust_type_resources::guard_payload(&parameters, &mut body)?;
                }
                Some(body)
            }
            // An abstract resource may declare fields and the memory its
            // instances own, but it has no body to fold or unfold.
            Some(Token::LBrace) => {
                let body = self.parse_composite_resource_body(&name)?;
                if body.fields.is_empty()
                    || !body.children.is_empty()
                    || body.matched.is_some()
                    || body.condition.is_some()
                    || !body.contains.iter().all(|clause| {
                        matches!(
                            clause,
                            ResourceClause::OwnMemory(_)
                                | ResourceClause::MemoryAggregate {
                                    access: ResourceAccessMode::Own,
                                    ..
                                }
                        )
                    })
                    || !body.facts.is_empty()
                    || !body.witnesses.is_empty()
                {
                    return Err(self.error(
                        "an `abstract resource` body declares only fields and the memory its instances own",
                    ));
                }
                Some(body)
            }
            Some(token) => {
                return Err(self.error(format!("expected resource body, got {token}")));
            }
            None => {
                return Err(self.error("expected resource body, got end of input"));
            }
        };
        self.in_resource_definition = previous_definition;
        self.names.end_declaration(definition_scope);
        self.names.hidden_child_fields = previous_hidden;
        if let Some(body) = &composite_body {
            self.declared_resource_fields
                .insert(name.clone(), body.fields.clone());
            self.record_resource_outputs(&name, body);
        }
        self.names.replace_parameters(previous_parameters);
        self.names.resource_bindings = previous_resource_bindings;
        self.names.resource_targets = previous_resource_targets;
        self.names
            .replace(NameKind::ContractBinding, previous_contract_bindings);
        Ok(ResourceDefinition {
            name,
            parameters,
            resource_parameters,
            sealed: is_abstract && composite_body.is_some(),
            composite_body,
            field_schema: None,
            authorized: false,
        })
    }

    /// A scrutinee's declared type in the same vocabulary as a constructor
    /// field. Keep applications intact for matches on a nested binding.
    fn pattern_type(ty: &ClickType) -> Option<AlgebraicFieldType> {
        Some(match ty {
            ClickType::Program(ty) => AlgebraicFieldType::C {
                interface_type: *ty,
                object_class: ty.pointer_object_class(),
            },
            ClickType::Integer => AlgebraicFieldType::Integer,
            ClickType::Parameter(name) => AlgebraicFieldType::Parameter(name.clone()),
            ClickType::Algebraic(application) => AlgebraicFieldType::Algebraic {
                name: application.name.clone(),
                arguments: application
                    .arguments
                    .iter()
                    .map(Self::pattern_type)
                    .collect::<Option<_>>()?,
            },
            _ => return None,
        })
    }

    /// Types a match arm's constructor bindings from the indexed datatype.
    /// Substitute the model's arguments throughout each selected field, so
    /// matching the tail of a recursive model preserves its pointer type.
    /// Validation diagnoses an unknown datatype or an incorrect arity.
    fn bind_arm_binding_types(
        &mut self,
        type_name: &str,
        variant: &str,
        bindings: &[String],
        model: Option<&AlgebraicFieldType>,
    ) {
        let Some(fields) = self
            .algebraic_variant_fields
            .get(&(type_name.to_string(), variant.to_string()))
            .filter(|fields| fields.len() == bindings.len())
        else {
            return;
        };
        let instance = match model {
            Some(AlgebraicFieldType::Algebraic { name, arguments }) if name == type_name => self
                .variant_parameters
                .get(name)
                .map(|params| (params, arguments)),
            _ => None,
        };
        for (binding, mut field) in bindings.iter().zip(fields.iter().cloned()) {
            if let Some((parameters, arguments)) = instance {
                let mut pending = vec![&mut field];
                while let Some(ty) = pending.pop() {
                    crate::instrumentation::record_deterministic_work(1);
                    match ty {
                        AlgebraicFieldType::Parameter(parameter) => {
                            if let Some(actual) = parameters
                                .get(parameter)
                                .and_then(|&index| arguments.get(index))
                            {
                                *ty = actual.clone();
                            }
                        }
                        AlgebraicFieldType::Algebraic { arguments, .. } => {
                            pending.extend(arguments)
                        }
                        _ => {}
                    }
                }
            }
            self.names.bind_arm_type(binding.clone(), field);
        }
    }

    /// The hidden parent field that holds `owner.field`, as an expression.
    /// Out of line: the caller is the recursive postfix parser, whose frame
    /// every temporary enlarges.
    #[inline(never)]
    fn hidden_child_field(&self, owner: &str, field: &str) -> Option<SyntaxTerm> {
        if self.names.hidden_child_fields.is_empty() {
            return None;
        }
        self.names
            .hidden_child_fields
            .get(&(owner.to_string(), field.to_string()))
            .cloned()
            .map(SyntaxTerm::ResourceField)
    }

    /// `fact child.field == parent_field;` is the equation that says where a
    /// named child's field is kept. Once it is written, a later `child.field`
    /// in the body reads that parent field, so the body may state further
    /// facts about it, as a resource with a hidden record may.
    #[inline(never)]
    fn note_child_field_equation(&mut self, fact: &SyntaxProposition) {
        let SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } = fact
        else {
            return;
        };
        let (SyntaxTerm::ResourceField(one), SyntaxTerm::ResourceField(other)) = (left, right)
        else {
            return;
        };
        let is_parent =
            |access: &ResourceFieldAccess| access.identity == crate::kernel::InstanceRef::Body;
        let (child, parent) = match (is_parent(one), is_parent(other)) {
            (false, true) => (one, other),
            (true, false) => (other, one),
            _ => return,
        };
        if !child.children.is_empty() {
            return;
        }
        let key = (child.owner.clone(), child.field.clone());
        if !self.names.hidden_child_fields.contains_key(&key) {
            self.names.bind_hidden_child_field(key, parent.clone());
        }
    }

    /// Gives a resource that declares no fields one hidden field per field of
    /// the child it names, with the equation that ties the two. A later
    /// `child.field` in the body reads the hidden field, so the body may
    /// state any number of facts about it. The child's fields then survive a
    /// fold of the parent exactly as a declared field's value does.
    #[inline(never)]
    fn hold_child_fields_in_a_hidden_record(
        &mut self,
        resource_name: &str,
        clause: &ResourceClause,
        fields: &mut Vec<ResourceFieldDefinition>,
        facts: &mut Vec<SyntaxProposition>,
    ) -> Result<(), ClickError> {
        let ResourceClause::Named { binding, resource } = clause else {
            return Ok(());
        };
        let ResourceClause::Declared { name: child, .. } = resource.as_ref() else {
            return Ok(());
        };
        let Some(child_fields) = self.declared_resource_fields.get(child).cloned() else {
            return Err(self.error(format!(
                "resource `{child}` must be declared before `{resource_name}` names it as the child `{}`",
                binding.name
            )));
        };
        for child_field in child_fields {
            let hidden_name = format!("{}.{}", binding.name, child_field.name);
            let hidden = ResourceFieldAccess {
                owner: String::new(),
                resource_name: resource_name.into(),
                identity: crate::kernel::InstanceRef::Body,
                children: vec![],
                field: hidden_name.clone(),
                field_index: fields.len(),
                click_type: Some(child_field.click_type.clone()),
                point_scope: crate::surface::PointScope::Lexical,
            };
            fields.push(ResourceFieldDefinition {
                name: hidden_name,
                click_type: child_field.click_type.clone(),
            });
            facts.push(SyntaxProposition::Comparison {
                left: SyntaxTerm::ResourceField(ResourceFieldAccess {
                    owner: binding.name.clone(),
                    resource_name: child.clone(),
                    identity: binding.instance()?.into(),
                    children: vec![],
                    field: child_field.name.clone(),
                    field_index: 0,
                    click_type: None,
                    point_scope: crate::surface::PointScope::Lexical,
                }),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::ResourceField(hidden.clone()),
            });
            self.names
                .bind_hidden_child_field((binding.name.clone(), child_field.name), hidden);
        }
        Ok(())
    }

    fn parse_composite_resource_body(
        &mut self,
        resource_name: &str,
    ) -> Result<CompositeResourceBody, ClickError> {
        self.expect(Token::LBrace)?;
        let mut fields = Vec::new();
        while self.peek_ident() == Some("field") {
            self.position += 1;
            let name = self.expect_ident("resource field name")?;
            self.expect(Token::Colon)?;
            let (click_type, parsed_c_type) = self.parse_click_type()?;
            if parsed_c_type.as_ref().is_some_and(|ty| {
                !algebraic_field_c_type_supported(ty.interface_type)
                    || ty.constant
                    || ty.pointee_constant
            }) {
                return Err(self.error(format!("resource field `{name}` requires an unqualified scalar, pointer, or algebraic Click type")));
            }
            self.expect(Token::Semicolon)?;
            fields.push(ResourceFieldDefinition { name, click_type });
        }
        let previous_resource_fields = self.names.resource_fields.clone();
        if !fields.is_empty() {
            // A pointer field is bound by name while folding or unfolding
            // the body. Layout of *p and p.field needs its declared pointee.
            for field in &fields {
                if let Some(ty) = field
                    .click_type
                    .interface_type()
                    .filter(|ty| ty.is_thin_pointer())
                {
                    self.names.set_scoped_spec_type(&field.name, Some(ty));
                }
            }
            self.names.resource_fields = fields
                .iter()
                .enumerate()
                .map(|(field_index, field)| {
                    (
                        field.name.clone(),
                        ResourceFieldAccess {
                            owner: String::new(),
                            resource_name: resource_name.into(),
                            identity: crate::kernel::InstanceRef::Body,
                            children: vec![],
                            field: field.name.clone(),
                            field_index,
                            click_type: Some(field.click_type.clone()),
                            point_scope: crate::surface::PointScope::Lexical,
                        },
                    )
                })
                .collect();
        }
        if self.peek_ident() == Some("guarded_by") {
            return Err(self.error(RETIRED_GUARDED_BY));
        }
        if self.peek_ident() == Some("match") {
            if self.match_nesting != 0 {
                return Err(self.error("nested resource matches are not supported"));
            }
            self.position += 1;
            let field = self.expect_ident("resource model field")?;
            let model = self
                .names
                .resource_fields
                .get(&field)
                .and_then(|field| field.click_type.as_ref())
                .and_then(Self::pattern_type);
            self.expect(Token::LBrace)?;
            let mut arms = Vec::new();
            while self.peek() != Some(&Token::RBrace) {
                let type_name = self.expect_ident("match pattern datatype")?;
                self.expect(Token::ColonColon)?;
                let variant = self.expect_ident("match pattern variant")?;
                let mut bindings = Vec::new();
                if self.peek() == Some(&Token::LParen) {
                    self.position += 1;
                    while self.peek() != Some(&Token::RParen) {
                        bindings.push(self.expect_ident("match pattern binding")?);
                        if self.peek() != Some(&Token::Comma) {
                            break;
                        }
                        self.position += 1;
                    }
                    self.expect(Token::RParen)?;
                }
                self.expect(Token::FatArrow)?;
                let scope = self.names.scope();
                for name in &bindings {
                    self.names.shadow_outer_value(name);
                    self.names.set_scoped(NameKind::ContractBinding, name, true);
                }
                self.match_nesting += 1;
                self.bind_arm_binding_types(&type_name, &variant, &bindings, model.as_ref());
                let body = self.parse_composite_resource_body(resource_name);
                self.names.end(scope);
                self.match_nesting -= 1;
                let body = body?;
                if body
                    .contains
                    .iter()
                    .any(|clause| matches!(clause, ResourceClause::Iterated(_)))
                {
                    return Err(self.error(
                        "iterated ownership (`forall ... { owns ...; }`) is supported in an unmatched resource body, not inside a match arm",
                    ));
                }
                if !body.fields.is_empty()
                    || body.matched.is_some()
                    || body.condition.is_some()
                    || !body.witnesses.is_empty()
                {
                    return Err(self.error("resource match arms currently require immediate memory clauses and facts, without fields, guards, matches, or witnesses"));
                }
                arms.push(ResourceMatchArm {
                    type_name,
                    variant,
                    bindings,
                    body,
                });
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                } else if self.peek() != Some(&Token::RBrace) {
                    return Err(self.error("expected `,` or `}` after resource match arm"));
                }
            }
            self.expect(Token::RBrace)?;
            self.expect(Token::RBrace)?;
            self.names.resource_fields = previous_resource_fields;
            return Ok(CompositeResourceBody {
                children: vec![],
                fields,
                matched: Some(ResourceMatchBody { field, arms }),
                condition: None,
                contains: vec![],
                facts: vec![],
                witnesses: vec![],
            });
        }
        // A guard of numbers alone, a layout the instance's types fix,
        // `if sizeof(u32) != 0 { ... }`, is decided here: its clauses are
        // the body's own, or are not written.
        let mut folded_end = None;
        let condition = if self.peek_ident() == Some("if") {
            self.position += 1;
            let condition = self.parse_proposition()?;
            self.expect(Token::LBrace)?;
            match closed_contract_condition(&condition) {
                Some(true) => {
                    folded_end = Some(self.closing_brace()?);
                    None
                }
                Some(false) => {
                    self.position = self.closing_brace()? + 1;
                    None
                }
                None => Some(condition),
            }
        } else {
            None
        };
        let mut contains = Vec::new();
        let mut facts = Vec::new();
        let mut witnesses: Vec<ResourceWitness> = Vec::new();
        // A resource that declares no fields keeps a named child's fields in
        // a record of its own that the author does not write.
        let hidden_record = fields.is_empty() && self.match_nesting == 0;
        while self.peek() != Some(&Token::RBrace) || folded_end == Some(self.position) {
            if folded_end == Some(self.position) {
                folded_end = None;
                self.position += 1;
                continue;
            }
            match self.peek_ident() {
                Some("guarded_by") => return Err(self.error(RETIRED_GUARDED_BY)),
                Some("field") => return Err(self.error("resource fields must be declared before body clauses and outside the resource guard")),
                Some("let") => {
                    let binding = self.parse_contract_let_binding()?;
                    let ContractLetBindingKind::Where(condition) = binding.kind else {
                        return Err(self.error(
                            "a resource body `let` must be `let name: type where proposition;`",
                        ));
                    };
                    let click_type = binding
                        .click_type
                        .as_ref()
                        .expect("`let ... where` carries its type");
                    let Some(interface_type) = click_type.interface_type() else {
                        return Err(self.error(
                            "resource witnesses must have a C pointer type, not an algebraic type",
                        ));
                    };
                    if !interface_type.is_thin_pointer() {
                        return Err(self.error(format!(
                            "resource witness `{}` must have a pointer type",
                            binding.name
                        )));
                    }
                    if witnesses.iter().any(|witness| witness.name() == binding.name) {
                        return Err(
                            self.error(format!("duplicate resource witness `{}`", binding.name))
                        );
                    }
                    self.names.spec_types.insert(binding.name.clone(), interface_type);
                    witnesses.push(ResourceWitness {
                        name: binding.name,
                        interface_type,
                    });
                    facts.push(condition);
                }
                Some("contains") => {
                    return Err(self.error(
                        "a child resource is owned like any other resource; write `owns inner(p);`, not `contains inner(p);`",
                    ));
                }
                Some("owns") => {
                    self.position += 1;
                    let clause = self.parse_owned_resource_binding()?;
                    if hidden_record {
                        self.hold_child_fields_in_a_hidden_record(
                            resource_name,
                            &clause,
                            &mut fields,
                            &mut facts,
                        )?;
                    }
                    contains.push(clause);
                    self.expect(Token::Semicolon)?;
                }
                Some("views") => {
                    self.position += 1;
                    contains.push(self.parse_resource_target(ResourceAccessMode::View)?);
                    self.expect(Token::Semicolon)?;
                }
                Some("fact") => {
                    self.position += 1;
                    // Nothing names a resource's fact: a fold that cannot
                    // establish one prints the fact itself.
                    if matches!(self.peek(), Some(Token::Ident(_)))
                        && self.peek_next() == Some(&Token::Colon)
                    {
                        return Err(self.error(
                            "a `fact` clause takes no label; a failed fold names the fact by its proposition",
                        ));
                    }
                    let fact = self.parse_proposition()?;
                    self.note_child_field_equation(&fact);
                    facts.push(fact);
                    self.expect(Token::Semicolon)?;
                }
                Some("forall") => {
                    contains.push(self.parse_iterated_resource_clause(resource_name)?);
                }
                Some(name) => {
                    return Err(self.error(format!(
                        "expected `owns`, `views`, `fact`, `forall`, or `let` in resource body, got `{name}`"
                    )));
                }
                None => {
                    return Err(self.error(
                        "expected `owns`, `views`, `fact`, `forall`, or `let` in resource body, got end of input",
                    ));
                }
            }
        }
        self.expect(Token::RBrace)?;
        if condition.is_some() {
            self.expect(Token::RBrace)?;
        }
        contains = contains
            .into_iter()
            .flat_map(expand_aggregate_resource_clause)
            .collect();
        self.names.resource_fields = previous_resource_fields;
        Ok(CompositeResourceBody {
            children: vec![],
            fields,
            matched: None,
            condition,
            contains,
            facts,
            witnesses,
        })
    }

    /// `forall (k: int32) where <range> { [if <guard> {] owns <segment>; [}] }`
    /// inside a resource body. The binder is a C `int32` name for the range,
    /// the guard, and the element segment, and for nothing after the clause.
    fn parse_iterated_resource_clause(
        &mut self,
        resource_name: &str,
    ) -> Result<ResourceClause, ClickError> {
        self.expect_ident_spelling("forall")?;
        self.expect(Token::LParen)?;
        let binder = self.expect_ident("iterated ownership index name")?;
        self.expect(Token::Colon)?;
        let (click_type, _) = self.parse_click_type()?;
        if click_type != ClickType::Program(InterfaceType::Int32) {
            return Err(self.error(format!(
                "iterated ownership index `{binder}` must have type `int32`"
            )));
        }
        self.expect(Token::RParen)?;
        if self.peek_ident() != Some("where") {
            return Err(self.error(format!(
                "iterated ownership needs a bounded index: write `forall ({binder}: int32) where lo <= {binder} and {binder} < hi {{ ... }}`"
            )));
        }
        self.position += 1;
        let integer_was_bound = self.names.remove(NameKind::IntegerParameter, &binder);
        let integer_let_was_bound = self.names.remove(NameKind::IntegerLet, &binder);
        let c_was_bound = self.names.remove(NameKind::ContractBinding, &binder);
        let names = self.names.scope();
        self.names.shadow_outer_value(&binder);
        let parsed = (|| {
            let range = self.parse_proposition()?;
            self.expect(Token::LBrace)?;
            let guard = if self.peek_ident() == Some("if") {
                self.position += 1;
                let guard = self.parse_proposition()?;
                self.expect(Token::LBrace)?;
                Some(guard)
            } else {
                None
            };
            let mut elements = Vec::new();
            while self.peek() != Some(&Token::RBrace) {
                match self.peek_ident() {
                    Some("owns") => {
                        self.position += 1;
                        elements.push(self.parse_resource_target(ResourceAccessMode::Own)?);
                        self.expect(Token::Semicolon)?;
                    }
                    Some(other) => {
                        return Err(self.error(format!(
                            "an iterated ownership clause holds `owns` element ranges only, got `{other}`"
                        )));
                    }
                    None => {
                        return Err(self.error(
                            "an iterated ownership clause holds `owns` element ranges only",
                        ));
                    }
                }
            }
            self.expect(Token::RBrace)?;
            if guard.is_some() {
                self.expect(Token::RBrace)?;
            }
            Ok((range, guard, elements))
        })();
        self.names.end(names);
        if integer_was_bound {
            self.names
                .insert(NameKind::IntegerParameter, binder.clone());
        }
        if integer_let_was_bound {
            self.names.insert(NameKind::IntegerLet, binder.clone());
        }
        if c_was_bound {
            self.names.insert(NameKind::ContractBinding, binder.clone());
        }
        let (range, guard, elements) = parsed?;
        let [ResourceClause::OwnMemory(element)] = <[ResourceClause; 1]>::try_from(elements)
            .map_err(|elements| {
                self.error(format!(
                    "an iterated ownership clause owns exactly one element range per index, found {}",
                    elements.len()
                ))
            })?
        else {
            return Err(self.error(
                "an iterated ownership clause owns one memory range `base[start..end]` per index",
            ));
        };
        let clause = IteratedResourceClause {
            owner: resource_name.to_string(),
            binder: binder.into(),
            range,
            guard,
            element,
        };
        if clause.guard.is_none() {
            // Unconditional iterated ownership of one cell per index is the
            // plain range; it lowers to exactly the clause `owns base[lo..hi]`.
            return crate::surface::lowering::unguarded_iterated_clause_as_range(&clause)
                .map(ResourceClause::OwnMemory)
                .map_err(|message| self.error(message));
        }
        Ok(ResourceClause::Iterated(Box::new(clause)))
    }

    /// Records which of a declaration's parameters point at a value of an
    /// abstract type, for its clauses' `*p` (`abstract_pointer_params`).
    fn record_abstract_pointer_params(&mut self, parameters: &[FunctionParameter]) {
        self.abstract_pointer_params = parameters
            .iter()
            .filter_map(|parameter| match parameter.click_type {
                ClickType::Program(InterfaceType::Pointer(
                    interned!(InterfaceType::Parameter(parameter_type)),
                )) if parameter_type.has_abstract_size() => {
                    Some((parameter.name.clone(), *parameter_type))
                }
                // A reference to a value of an abstract type refers to its
                // whole object, as a pointer to one does.
                ClickType::Program(InterfaceType::Parameter(parameter_type))
                    if parameter.is_reference() && parameter_type.has_abstract_size() =>
                {
                    Some((parameter.name.clone(), parameter_type))
                }
                _ => None,
            })
            .collect();
    }

    /// The abstract type a pointer or reference parameter's binding refers
    /// to a value of (`abstract_pointer_params`).
    fn abstract_referent(
        &self,
        binding: &crate::kernel::BindingName,
    ) -> Option<crate::kernel::TypeParameterName> {
        let name = match binding {
            crate::kernel::BindingName::Named(name) => name.as_str(),
            crate::kernel::BindingName::ContractResult => "result",
            other => other.reference_referent()?.source_name(),
        };
        self.abstract_pointer_params.get(name).copied()
    }

    fn parse_click_parameters(&mut self) -> Result<ParsedParameters, ClickError> {
        self.parse_parameters_with_resources(false)
            .map(|(parameters, _)| parameters)
    }

    fn parse_resource_parameters(
        &mut self,
    ) -> Result<(ParsedParameters, Vec<ResourceClause>), ClickError> {
        self.parse_parameters_with_resources(true)
    }

    fn parse_parameters_with_resources(
        &mut self,
        allow_resources: bool,
    ) -> Result<(ParsedParameters, Vec<ResourceClause>), ClickError> {
        self.parse_parameters_with_resources_and_functions(allow_resources, false)
    }

    fn parse_parameters_with_resources_and_functions(
        &mut self,
        allow_resources: bool,
        allow_functions: bool,
    ) -> Result<(ParsedParameters, Vec<ResourceClause>), ClickError> {
        let mut resource_parameters = Vec::new();
        let mut parameters = Vec::new();
        let mut reference_params = BTreeSet::new();
        let mut declared_loadable_bytes = Vec::new();
        if self.peek() == Some(&Token::RParen) {
            return Ok((
                ParsedParameters {
                    parameters,
                    reference_params,
                    declared_loadable_bytes,
                },
                resource_parameters,
            ));
        }

        loop {
            let resource_parameter = allow_resources
                && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(name)) if !is_c_type_keyword(name))
                && self.tokens.get(self.position + 3) == Some(&Token::LParen);
            if resource_parameter {
                let parameter = self.parse_owned_resource_binding()?;
                if !matches!(parameter, ResourceClause::Named { .. }) {
                    return Err(self.error("resource parameters use `name: resource(...)`"));
                }
                resource_parameters.push(parameter);
            } else {
                if !resource_parameters.is_empty() {
                    return Err(self.error("ordinary parameters must precede resource parameters"));
                }
                let name = self.expect_ident("Click parameter name")?;
                self.refuse_bool_literal_binder(&name)?;
                if is_c_type_keyword(&name) {
                    return Err(self.error(
                        "Click-native binders use `name: type`, for example `value: int32`",
                    ));
                }
                self.expect(Token::Colon)?;
                {
                    let (click_type, parsed_c_type) = if allow_resources
                        && self.verifies_rust()
                        && let Some(parsed) = self.rust_enum_parameter()?
                    {
                        (ClickType::Program(parsed.interface_type), Some(parsed))
                    } else {
                        self.parse_click_type()?
                    };
                    if click_type == ClickType::Proposition
                        || (!allow_functions && matches!(click_type, ClickType::Function { .. }))
                    {
                        return Err(self.error(
                            "specification function declaration parameters are not supported yet",
                        ));
                    }

                    let parsed_parameter = if let Some(parsed_type) = parsed_c_type {
                        if self.peek() == Some(&Token::LParen) {
                            let interface_type =
                                self.parse_abstract_function_pointer_type(parsed_type)?;
                            ParsedParameter {
                                parameter: FunctionParameter {
                                    click_type: ClickType::Program(interface_type),
                                    name,
                                    constant: false,
                                    pointee_constant: false,
                                    reference: false,
                                },
                                declared_bytes: None,
                            }
                        } else {
                            self.parse_parameter_array_suffix(name, parsed_type)?
                        }
                    } else {
                        ParsedParameter {
                            parameter: FunctionParameter {
                                click_type,
                                name,
                                constant: false,
                                pointee_constant: false,
                                reference: false,
                            },
                            declared_bytes: None,
                        }
                    };
                    if parsed_parameter.parameter.is_reference() {
                        reference_params.insert(parsed_parameter.parameter.name.clone());
                    }
                    if let Some(bytes) = parsed_parameter.declared_bytes {
                        declared_loadable_bytes
                            .push((parsed_parameter.parameter.name.clone(), bytes));
                    }
                    parameters.push(parsed_parameter.parameter);
                }
            }

            match self.peek() {
                Some(Token::Comma) => {
                    self.position += 1;
                }
                Some(Token::RParen) => {
                    self.record_abstract_pointer_params(&parameters);
                    return Ok((
                        ParsedParameters {
                            parameters,
                            reference_params,
                            declared_loadable_bytes,
                        },
                        resource_parameters,
                    ));
                }
                Some(token) => {
                    return Err(self.error(format!("expected `,` or `)`, got {token}")));
                }
                None => return Err(self.error("expected `,` or `)`, got end of input")),
            }
        }
    }

    fn parse_theorem_definition(
        &mut self,
        law: Option<(&str, &str)>,
    ) -> Result<TheoremDefinition, ClickError> {
        let interface = self.in_interface_file();
        // `axiom` states a trusted fact about the library's primitive
        // operations; it has the shape of a theorem without proofs.
        let axiom = self.peek_ident() == Some("axiom");
        if axiom {
            if !self.library_primitives {
                return Err(self.error(
                    "an `axiom` is reserved for the Click library; state a `theorem` and prove it",
                ));
            }
            self.position += 1;
        } else {
            self.expect_ident_spelling(if law.is_some() { "law" } else { "theorem" })?;
        }
        let name_position = self.here();
        let mut name = self.expect_ident("theorem name")?;
        let (type_parameters, type_bounds) = if let Some((owner, parameter)) = law {
            if name.contains("::") {
                return Err(self.error("a bound declares an unqualified law name"));
            }
            name = format!("{owner}::{name}");
            bound_items::member_parameters(owner, parameter)
        } else {
            self.parse_click_type_parameters()?
        };
        let previous_type_parameters = self.names.replace(
            NameKind::TypeParameter,
            type_parameters.iter().cloned().collect(),
        );
        self.expect(Token::LParen)?;
        let (mut parsed_parameters, _) =
            self.parse_parameters_with_resources_and_functions(false, true)?;
        self.expect(Token::RParen)?;
        let previous_resource_parameters = std::mem::replace(
            &mut self.resource_parameters,
            parsed_parameters
                .parameters
                .iter()
                .enumerate()
                .filter(|(_, p)| p.click_type() == &ClickType::Resource)
                .map(|(i, p)| (p.name().to_string(), i))
                .collect(),
        );
        let previous_integer_params = self.names.replace(
            NameKind::IntegerParameter,
            parsed_parameters
                .parameters
                .iter()
                .filter(|parameter| matches!(parameter.click_type(), ClickType::Integer))
                .map(|parameter| parameter.name().to_string())
                .collect(),
        );
        let previous_integer_literal_context =
            std::mem::replace(&mut self.integer_literal_context, false);
        let previous_integer_lets = self.names.take(NameKind::IntegerLet);
        let previous_let_operands = self.take_let_operands();
        let mut execution_types = BinderMap::new();
        let mut executed_reference_params = BTreeSet::new();
        let executes = if self.peek_ident() == Some("executes") {
            self.position += 1;
            let callback = if self.is_qualified_program_name() {
                let (alias, name) = self.parse_c_source_member()?;
                let source = self
                    .lookup_source_alias(&alias)?
                    .expect("known source alias");
                let written = format!("{alias}::{name}");
                if self.qualified_objects.is_none() {
                    written
                } else {
                    self.qualified_functions
                        .get(&(source.clone(), name))
                        .ok_or_else(|| {
                            self.error(format!("no C definition for `{written}` in `{source}`"))
                        })?
                        .execution
                        .clone()
                }
            } else {
                self.expect_ident("callback parameter")?
            };
            self.expect(Token::LParen)?;
            let call_parameters = self.parse_parameters()?;
            self.expect(Token::RParen)?;
            execution_types = spec_parameter_types(&call_parameters.parameters);
            // The proof names the executed function's parameters, so its
            // references are referents there too.
            executed_reference_params = call_parameters.reference_params;
            Some(TheoremExecution {
                callback,
                parameters: call_parameters.parameters,
                target_instances: Vec::new(),
            })
        } else {
            None
        };
        if axiom && executes.is_some() {
            return Err(self.error(format!(
                "axiom `{name}` relates pure values; it cannot state an execution"
            )));
        }
        let previous_pure_theorem =
            std::mem::replace(&mut self.in_pure_theorem, executes.is_none());
        if executes.is_none() {
            self.theorem_element_types = parsed_parameters
                .parameters
                .iter()
                .filter_map(FunctionParameter::element_type_parameter)
                .collect();
        }
        let mut target_instances = Vec::new();
        let body_open = self.here();
        let first_implicit_proof = self.implicit_proof_spans.len();
        let first_proof_clause = self.proof_clause_spans.len();
        self.expect(Token::LBrace)?;

        let parameter_names = parsed_parameters
            .parameters
            .iter()
            .map(|parameter| parameter.name().to_string())
            .collect::<BTreeSet<_>>();
        let previous_theorem_param_names = self
            .names
            .replace(NameKind::TheoremParameter, parameter_names.clone());
        parsed_parameters
            .reference_params
            .extend(executed_reference_params);
        let (parameters, previous_parameters) = self.names.install_parameters(parsed_parameters);
        for parameter in &parameters {
            if matches!(parameter.click_type(), ClickType::Function { .. }) {
                if executes.is_some() {
                    return Err(ClickError::new(
                        "function parameters require a pure theorem",
                    ));
                }
                self.bind_let_operand(parameter.name(), Some(parameter.click_type()), None);
            }
        }
        let mut contract_lets = Vec::new();
        let mut contract_let_names = BTreeSet::new();
        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        let mut ensure_kinds = Vec::new();
        let mut clause_positions = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            let clause_start = self.here();
            match self.peek_ident() {
                Some("let") => {
                    let binding = self.parse_contract_let_binding()?;
                    if parameter_names.contains(binding.name.as_str()) {
                        return Err(self.error(format!(
                            "theorem `let` `{}` conflicts with a parameter in `{name}`",
                            binding.name
                        )));
                    }
                    if !contract_let_names.insert(binding.name.clone()) {
                        return Err(self.error(format!(
                            "duplicate theorem `let` `{}` in `{name}`",
                            binding.name
                        )));
                    }
                    self.bind_contract_let_operand(&binding);
                    if binding.kind == ContractLetBindingKind::Parameter {
                        return Err(self.error(
                                "`let name: type;` declares a value parameter of a function contract; a theorem takes its values as parameters",
                            ));
                    }
                    self.push_contract_let(&mut contract_lets, binding);
                }
                Some("requires") => {
                    let requirement = self.parse_requirement()?;
                    requires.push(
                        apply_contract_lets_to_requirement(requirement, &contract_lets)
                            .map_err(|message| self.error(message))?,
                    );
                }
                Some("owns") => {
                    self.position += 1;
                    let resource = self.parse_owned_resource_target()?;
                    let proof = self.parse_proof_clause_or_default()?;
                    let (resource, ensure) =
                        borrowed_resource_clauses(resource, proof, &contract_lets)
                            .map_err(|message| self.error(message))?;
                    requires.push(Requirement::Resource(resource));
                    ensure_kinds.push(ClaimClauseKind::Owns);
                    clause_positions.push(clause_start.clone());
                    ensures.push(ensure);
                }
                Some("views") => {
                    self.position += 1;
                    let resource = self.parse_resource_target(ResourceAccessMode::View)?;
                    self.expect(Token::Semicolon)?;
                    requires.push(
                        apply_contract_lets_to_requirement(
                            Requirement::Resource(resource),
                            &contract_lets,
                        )
                        .map_err(|message| self.error(message))?,
                    );
                }
                Some("consumes") => {
                    self.position += 1;
                    let resource = self.parse_owned_resource_binding()?;
                    self.expect(Token::Semicolon)?;
                    requires.push(
                        apply_contract_lets_to_requirement(
                            Requirement::Resource(resource),
                            &contract_lets,
                        )
                        .map_err(|message| self.error(message))?,
                    );
                }
                Some("produces") => {
                    self.position += 1;
                    let resource = self.parse_owned_resource_binding()?;
                    let proof = self.parse_proof_clause_or_default()?;
                    ensure_kinds.push(ClaimClauseKind::Produces);
                    clause_positions.push(clause_start.clone());
                    ensures.push(
                        apply_contract_lets_to_ensure_clause(
                            EnsureClause {
                                refinement: None,
                                proof_bindings: Vec::new(),
                                proof_goal: None,
                                name: None,
                                ensure: Ensure::Resource(resource),
                                proof,
                                borrowed: false,
                                view_source: None,
                                condition: None,
                            },
                            &contract_lets,
                        )
                        .map_err(|message| self.error(message))?,
                    );
                }
                Some("ensures") => {
                    let ensure = if let Some(execution) = &executes {
                        let mut names = parameter_names.clone();
                        names.extend(execution.parameters.iter().map(|p| p.name().to_string()));
                        names.extend(contract_let_names.iter().cloned());
                        // Executed arguments are in scope in this proof block,
                        // including the record metadata needed for field paths.
                        let scope = self.names.scope();
                        for (name, ty) in execution_types.iter() {
                            self.names.set_scoped_spec_type(name, Some(*ty));
                        }
                        let parsed = self.parse_ensure_clause_with_execution_scope(Some(&names));
                        self.names.end(scope);
                        let (ensure, introduced) = parsed?;
                        target_instances.extend(introduced);
                        ensure
                    } else {
                        self.parse_ensure_clause()?
                    };
                    ensure_kinds.push(ClaimClauseKind::Ensures);
                    clause_positions.push(clause_start.clone());
                    ensures.push(
                        apply_contract_lets_to_ensure_clause(ensure, &contract_lets)
                            .map_err(|message| self.error(message))?,
                    );
                }
                Some(keyword) => {
                    return Err(self.error(format!(
                        "expected `let`, `requires`, `ensures`, or `}}` in theorem `{name}`, got `{keyword}`"
                    )));
                }
                None => {
                    return Err(self.error(format!(
                        "expected `let`, `requires`, `ensures`, or `}}` in theorem `{name}`"
                    )));
                }
            }
        }
        self.in_pure_theorem = previous_pure_theorem;
        self.theorem_element_types.clear();
        let body_close = self.here();
        self.expect(Token::RBrace)?;
        self.names.replace_parameters(previous_parameters);
        self.names
            .replace(NameKind::TypeParameter, previous_type_parameters);
        self.names
            .replace(NameKind::TheoremParameter, previous_theorem_param_names);
        self.resource_parameters = previous_resource_parameters;
        self.names
            .replace(NameKind::IntegerParameter, previous_integer_params);
        self.names
            .replace(NameKind::IntegerLet, previous_integer_lets);
        self.restore_let_operands(previous_let_operands);
        self.integer_literal_context = previous_integer_literal_context;

        let requires: Vec<Requirement> = requires
            .into_iter()
            .flat_map(expand_aggregate_requirement)
            .collect();
        let mut ensure_source_clauses = Vec::new();
        let ensures: Vec<EnsureClause> = ensures
            .into_iter()
            .enumerate()
            .flat_map(|(source, ensure)| {
                let expanded = expand_aggregate_ensure_clause(ensure);
                ensure_source_clauses.extend(std::iter::repeat_n(source, expanded.len()));
                expanded
            })
            .collect();
        if axiom {
            if ensure_kinds
                .iter()
                .any(|kind| *kind != ClaimClauseKind::Ensures)
                || requires
                    .iter()
                    .any(|requirement| !matches!(requirement, Requirement::Proposition(_)))
            {
                return Err(self.error(format!(
                    "axiom `{name}` states only `requires` and `ensures` propositions"
                )));
            }
            if ensures
                .iter()
                .any(|ensure| !matches!(ensure.proof, SourceProof::Default))
            {
                return Err(self.error(format!(
                    "axiom `{name}` is trusted, so its clauses carry no proof"
                )));
            }
        }
        let kind = if law.is_some() {
            if executes.is_some()
                || parameters.iter().any(|p| {
                    !bound_items::value_type(p.click_type())
                        || parameter_carries_click_memory_state(p)
                })
                || ensure_kinds
                    .iter()
                    .any(|kind| *kind != ClaimClauseKind::Ensures)
                || requires
                    .iter()
                    .any(|r| !matches!(r, Requirement::Proposition(_)))
                || ensures.iter().any(|e| {
                    !matches!(e.ensure(), Ensure::Proposition(_))
                        || !matches!(e.proof, SourceProof::Default)
                        || e.condition.is_some()
                })
            {
                return Err(self.error(format!(
                    "law `{name}` requires a pure statement without a proof"
                )));
            }
            TheoremKind::BoundLaw
        } else if axiom {
            TheoremKind::Axiom
        } else if interface
            && ensures
                .iter()
                .all(|ensure| matches!(ensure.proof, SourceProof::Default))
        {
            if executes.is_some() {
                return Err(self.error("an interface theorem export must state a pure proposition"));
            }
            TheoremKind::InterfaceExport
        } else {
            TheoremKind::Proved
        };
        Ok(TheoremDefinition {
            kind,
            generic_pointer_parameters: parameters
                .iter()
                .filter(|parameter| parameter.type_parameter_pointed_to().is_some())
                .map(|parameter| parameter.name().to_owned())
                .collect(),
            body: DeclarationBody {
                name: name_position,
                grouped_proof: None,
                open: body_open,
                close: body_close,
                clauses: clause_positions,
                requirement_clauses: Vec::new(),
                exceptional_clauses: Vec::new(),
                implicit_proofs: self.implicit_proof_spans[first_implicit_proof..].to_vec(),
                proof_clauses: self.proof_clause_spans[first_proof_clause..].to_vec(),
            },
            name,
            type_parameters,
            type_bounds,
            parameters,
            executes: executes.map(|execution| TheoremExecution {
                target_instances,
                ..execution
            }),
            requires,
            ensures,
            ensure_source_clauses,
        })
    }

    /// A method of a class template verified once for every type argument,
    /// `template<class T> void Cell<T>::set(T v) { ... } by { ... }`: its
    /// type parameters are abstract types in its head, contract and proof.
    fn parse_cpp_template_method(&mut self) -> Result<FunctionBlock, ClickError> {
        let names = self.parse_cpp_template_parameters()?;
        let previous_abstract = self.rust_abstract_type_parameters.clone();
        self.rust_abstract_type_parameters.extend(names);
        // A pure virtual method of a class template has no body: its
        // interface is written `extern`.
        let external = self.peek_ident() == Some("extern") || self.in_interface_file();
        let block = self.parse_function_block_in_scope(external);
        self.rust_abstract_type_parameters = previous_abstract;
        block
    }

    /// Whether `template<...>` introduces a named contract, as a generic
    /// method's interface on its class's memory is written.
    fn cpp_template_contract_follows(&self) -> bool {
        let mut index = self.position + 1;
        if self.tokens.get(index) != Some(&Token::LessThan) {
            return false;
        }
        while let Some(token) = self.tokens.get(index) {
            index += 1;
            if *token == Token::GreaterThan {
                return matches!(self.tokens.get(index), Some(Token::Ident(word)) if word == "contract");
            }
        }
        false
    }

    /// A named contract of a class template's method, stated once for every
    /// type argument.
    fn parse_cpp_template_contract(&mut self) -> Result<ContractDefinition, ClickError> {
        let names = self.parse_cpp_template_parameters()?;
        let previous_abstract = self.rust_abstract_type_parameters.clone();
        self.rust_abstract_type_parameters.extend(names);
        let contract = self.parse_contract_definition();
        self.rust_abstract_type_parameters = previous_abstract;
        contract
    }

    /// `template<class T, ...>`, the names of its type parameters.
    fn parse_cpp_template_parameters(&mut self) -> Result<Vec<String>, ClickError> {
        self.expect_ident_spelling("template")?;
        self.expect(Token::LessThan)?;
        let mut names = Vec::new();
        loop {
            match self.peek_ident() {
                Some("class" | "typename") => self.position += 1,
                _ => return Err(self.error("a template parameter is a type, `class T`")),
            }
            names.push(self.expect_ident("template parameter name")?);
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        self.expect(Token::GreaterThan)?;
        Ok(names)
    }

    fn parse_function_block(&mut self, external: bool) -> Result<FunctionBlock, ClickError> {
        // A generic Rust function's abstract type parameters, which its
        // signature declares, are in scope for its contract too.
        let previous_abstract = self.rust_abstract_type_parameters.clone();
        let previous_copy = self.rust_copy_bounds.clone();
        let previous_entry_targets = std::mem::take(&mut self.entry_resource_targets);
        let block = self.parse_function_block_in_scope(external);
        self.rust_abstract_type_parameters = previous_abstract;
        self.rust_copy_bounds = previous_copy;
        self.entry_resource_targets = previous_entry_targets;
        block
    }

    fn parse_function_block_in_scope(
        &mut self,
        external: bool,
    ) -> Result<FunctionBlock, ClickError> {
        let previous_function_block = std::mem::replace(&mut self.in_function_block, true);
        let first_addressed = self.addressed_names.len();
        self.named_string_literals.clear();
        if !self.in_contract_definition {
            self.contract_value_parameters.clear();
        }
        let block_scope = self.names.scope();
        let previous_resource_targets = std::mem::take(&mut self.names.resource_targets);
        let previous_resource_bindings = std::mem::take(&mut self.names.resource_bindings);
        let written_instance = self.rust_written_instances.contains(&self.position);
        // A crate trait's method is declared without `extern`, as Rust
        // writes it in the `trait` block.
        if external && self.rust_trait_interface.is_none() && self.peek_ident() == Some("extern") {
            self.position += 1;
        }
        // Rust marks a generated instance at `fn`, after `extern`; C++
        // marks its declaration at `extern` itself.
        let written_instance =
            written_instance || self.rust_written_instances.contains(&self.position);
        let ParsedFunctionSignature {
            signature,
            mut reference_params,
            rust_shared_result,
        } = {
            let previous = std::mem::replace(&mut self.exact_long_rank, true);
            let signature = self.parse_function_signature();
            self.exact_long_rank = previous;
            signature?
        };
        let name_position = self.signature_name.take();
        if self.verifies_cpp()
            && !written_instance
            && let Some(generic) = self.cpp_generic_instances.get(signature.name())
        {
            // A sidecar states neither a library interface nor an instance of it.
            if crate::languages::cpp::standard_library::is_library_generic(generic) {
                return Err(self.error(format!(
                    "`{}` has the Click library's contract (`library/cpp/`); a sidecar does \
                     not restate a library interface",
                    crate::languages::display_source_names(signature.name())
                )));
            }
            return Err(self.error(format!(
                "`{}` is an instance of a generic class template's method, whose contract \
                 it has at its types; write the contract once, on the method in \
                 `template<class T>`",
                crate::languages::display_source_names(signature.name())
            )));
        }
        let table_name = (!self.in_override_contract).then(|| {
            signature
                .c_source
                .as_ref()
                .and_then(|path| {
                    let (_, name) = signature.name().rsplit_once("::")?;
                    self.qualified_functions
                        .get(&(path.clone(), name.to_string()))
                })
                .map(|target| target.execution.as_str())
                .unwrap_or_else(|| signature.name())
                .to_string()
        });
        // A local of reference type names its referent in this function's
        // proof, as a reference parameter does. The signature wins a shared
        // spelling: a parameter of that name that is not a reference keeps
        // its own reading.
        for name in table_name
            .as_ref()
            .and_then(|name| self.locals_by_function.get(name))
            .into_iter()
            .flat_map(|locals| locals.references.iter())
        {
            if !signature
                .parameters()
                .iter()
                .any(|parameter| parameter.name() == name)
            {
                reference_params.insert(name.clone());
            }
        }
        let body_open = self.here();
        let first_implicit_proof = self.implicit_proof_spans.len();
        let first_proof_clause = self.proof_clause_spans.len();
        self.expect(Token::LBrace)?;
        // A Rust function's loops each advance an iterator its proof names
        // `iter` there and `loop(i).iter` elsewhere.
        let loop_iterators = table_name
            .as_ref()
            .and_then(|name| self.locals_by_function.get(name))
            .map(|locals| locals.loop_iterators.clone())
            .unwrap_or_default();
        let signature = signature.with_rust_loop_iterators(&loop_iterators);
        let previous_loop_iterators =
            std::mem::replace(&mut self.rust_loop_iterators, loop_iterators);

        let parameter_names = signature
            .parameters()
            .iter()
            .map(|parameter| parameter.name().to_string())
            .collect::<BTreeSet<_>>();
        let parameter_names_in_order = signature
            .parameters()
            .iter()
            .map(|parameter| parameter.name().to_string())
            .collect::<Vec<_>>();
        let previous_integer_params = self.names.take(NameKind::IntegerParameter);
        let previous_integer_lets = self.names.take(NameKind::IntegerLet);
        let previous_let_operands = self.take_let_operands();
        let previous_integer_literal_context =
            std::mem::replace(&mut self.integer_literal_context, false);
        let mut contract_lets = Vec::new();
        let mut contract_let_names = BTreeSet::new();
        let mut requires = Vec::new();
        let mut moves_in = BTreeSet::new();
        let mut moves_out = BTreeMap::new();
        let mut requirement_positions: Vec<Option<SourcePosition>> = Vec::new();
        let mut view_inputs = BTreeMap::new();
        let mut loan_inputs = BTreeMap::new();
        let mut shared_object_view = None;
        let mut iterated_views = Vec::new();
        let mut decreases = None;
        let mut constructs = Vec::new();
        let mut ensures = Vec::new();
        // The kind each written postcondition clause was written as, which
        // its claim label counts it among.
        let mut allocates_result = false;
        let mut ensure_kinds = Vec::new();
        let mut clause_positions = Vec::new();
        let mut exceptional_ensures = Vec::new();
        let mut exceptional_positions = Vec::new();
        // Keep local declarations outside the parameter namespace. A
        // parameter wins if the source reuses a local spelling.
        let previous_spec_types = std::mem::take(&mut self.names.spec_types);
        let previous_c_object_names = std::mem::replace(
            &mut self.names.program_object_names,
            table_name
                .as_ref()
                .and_then(|name| self.program_object_names_by_function.get(name))
                .cloned(),
        );
        let previous_reference_binding_function =
            std::mem::replace(&mut self.reference_binding_function, table_name.clone());
        let previous_c_library_names = std::mem::replace(
            &mut self.c_library_names,
            table_name
                .as_ref()
                .and_then(|name| self.c_library_names_by_function.get(name))
                .cloned(),
        );
        // A pointer or reference to a value of an abstract type refers to
        // its whole object (`abstract_pointer_params`).
        let previous_abstract_pointer_params = std::mem::replace(
            &mut self.abstract_pointer_params,
            signature
                .parameters()
                .iter()
                .filter_map(|parameter| match parameter.interface_type() {
                    InterfaceType::Pointer(interned!(InterfaceType::Parameter(parameter_type)))
                        if parameter_type.has_abstract_size() =>
                    {
                        Some((parameter.name().to_string(), *parameter_type))
                    }
                    InterfaceType::Parameter(parameter_type)
                        if parameter.is_reference() && parameter_type.has_abstract_size() =>
                    {
                        Some((parameter.name().to_string(), parameter_type))
                    }
                    _ => None,
                })
                // A returned pointer to one, `Box<T>`, as well: `*result`.
                .chain(match signature.return_type() {
                    InterfaceType::Pointer(interned!(InterfaceType::Parameter(parameter_type)))
                        if parameter_type.has_abstract_size() =>
                    {
                        Some(("result".to_string(), *parameter_type))
                    }
                    _ => None,
                })
                .collect(),
        );
        let previous_c_parameter_types = std::mem::replace(
            &mut self.names.program_parameter_types,
            signature
                .parameters()
                .iter()
                .map(|parameter| (parameter.name().to_string(), parameter.interface_type()))
                .collect(),
        );
        let previous_parameter_struct_casts =
            std::mem::take(&mut self.names.parameter_struct_casts);
        // A parameter shadows a file-scope object for its whole contract.
        let objects = table_name
            .as_ref()
            .and_then(|name| self.object_declarations_by_function.get(name))
            .into_iter()
            .flat_map(|objects| objects.iter())
            .filter(|(name, _)| !parameter_names.contains(*name))
            .map(|(name, declaration)| (name.clone(), *declaration))
            .collect();
        let previous_objects = std::mem::replace(&mut self.names.object_declarations, objects);
        let boolean_objects = table_name
            .as_ref()
            .and_then(|name| self.boolean_objects_by_function.get(name))
            .into_iter()
            .flatten()
            .filter(|name| !parameter_names.contains(*name))
            .cloned()
            .collect();
        let previous_boolean_objects =
            std::mem::replace(&mut self.names.boolean_objects, boolean_objects);
        let previous_reference_params = self
            .names
            .replace(NameKind::ReferenceParameter, reference_params);
        let previous_reference_result = self.names.replace(
            NameKind::ReferenceResult,
            signature
                .returns_reference()
                .then(|| "result".to_string())
                .into_iter()
                .collect(),
        );
        let previous_result_c_type = self
            .current_result_interface_type
            .replace(signature.return_type());
        // The closing braces of `if` blocks whose condition the types fix,
        // `if sizeof(u32) != 0 { ... }` at an instance: their clauses are
        // the function's own.
        let mut folded_if_ends: Vec<usize> = Vec::new();
        while self.peek() != Some(&Token::RBrace) || folded_if_ends.last() == Some(&self.position) {
            if folded_if_ends.last() == Some(&self.position) {
                folded_if_ends.pop();
                self.position += 1;
                continue;
            }
            let clause_start = self.here();
            if self.parse_dependent_transfer(signature.name())? {
                continue;
            }
            let forwarded_move = self.peek() == Some(&Token::RustLoanMove);
            match self.peek_ident().or(forwarded_move.then_some("moves_out")) {
                Some("let") => {
                    let binding = self.parse_contract_let_binding()?;
                    if parameter_names.contains(binding.name.as_str()) {
                        return Err(self.error(format!(
                            "contract `let` `{}` conflicts with a C parameter in `{}`",
                            binding.name,
                            signature.name()
                        )));
                    }
                    // The contract already binds this name, as it does a
                    // parameter's.
                    if binding.name == "result" {
                        return Err(self.error(format!(
                            "contract `let` `result` conflicts with the result of `{}`",
                            signature.name()
                        )));
                    }
                    if !contract_let_names.insert(binding.name.clone()) {
                        return Err(self.error(format!(
                            "duplicate contract `let` `{}` in `{}`",
                            binding.name,
                            signature.name()
                        )));
                    }
                    self.bind_contract_let_operand(&binding);
                    if binding.kind == ContractLetBindingKind::Parameter {
                        // A clause would read the value where the body reads
                        // the program's variable.
                        if self.names.is_program_variable(&binding.name) {
                            return Err(self.error(format!(
                                "contract value parameter `{}` takes the name of a C variable; a clause would read the value where the body reads the variable; choose another name",
                                binding.name
                            )));
                        }
                        let click_type = match &binding.click_type {
                            Some(ClickType::Program(ty)) if !ty.is_thin_pointer() && *ty != InterfaceType::Void => ClickType::Program(*ty),
                            Some(ty @ ClickType::Algebraic(_)) => ty.clone(),
                            _ => return Err(self.error(format!(
                                "contract value parameter `{}` must have a scalar or algebraic type",
                                binding.name
                            ))),
                        };
                        // A contract value parameter remains in scope in the
                        // grouped proof, including loop initialization.
                        self.names
                            .set_scoped(NameKind::ContractBinding, &binding.name, true);
                        self.contract_value_parameters.push(FunctionParameter {
                            click_type,
                            name: binding.name.clone(),
                            constant: false,
                            pointee_constant: false,
                            reference: false,
                        });
                        // A caller's call map names an ordinary function's
                        // value parameter, `{ n: k }`.
                        if !self.in_contract_definition {
                            self.callee_resource_binders
                                .entry(signature.name().to_string())
                                .or_default()
                                .insert(
                                    binding.name.clone(),
                                    Self::value_parameter_callee_binder(),
                                );
                        }
                        continue;
                    }
                    self.push_contract_let(&mut contract_lets, binding);
                }
                Some("requires") => {
                    let requirement = self.parse_requirement()?;
                    requirement_positions.push(clause_start.clone());
                    requires.push(
                        apply_contract_lets_to_requirement(requirement, &contract_lets)
                            .map_err(|message| self.error(message))?,
                    );
                }
                Some("if") => {
                    self.position += 1;
                    let condition = self.parse_proposition()?;
                    self.expect(Token::LBrace)?;
                    // A condition of numbers alone, a layout the instance's
                    // types fix, is decided here: its clauses are written
                    // without it, or not at all.
                    if let Some(holds) = closed_contract_condition(&condition) {
                        let close = self.closing_brace()?;
                        if holds {
                            folded_if_ends.push(close);
                        } else {
                            self.position = close + 1;
                        }
                        continue;
                    }
                    while self.peek() != Some(&Token::RBrace) {
                        // `consumes R;` under the condition: consumed exactly
                        // when the condition holds at the call.
                        if self.peek_ident() == Some("consumes") {
                            self.position += 1;
                            let resource = self.parse_function_contract_memory_binding()?;
                            if matches!(resource, ResourceClause::Named { .. }) {
                                return Err(self.error(
                                    "conditional `consumes` clauses cannot name resource instances",
                                ));
                            }
                            self.expect(Token::Semicolon)?;
                            requirement_positions.push(clause_start.clone());
                            requires.push(
                                apply_contract_lets_to_requirement(
                                    Requirement::Resource(ResourceClause::Conditional {
                                        condition: condition.clone(),
                                        resource: Box::new(resource),
                                    }),
                                    &contract_lets,
                                )
                                .map_err(|message| self.error(message))?,
                            );
                            continue;
                        }
                        // `allocates(result, n);` under the condition: the
                        // result is a new block exactly when it holds.
                        let allocates = self.peek_ident() == Some("allocates")
                            && self.peek_next() == Some(&Token::LParen);
                        if allocates {
                            let at = self.position;
                            if !matches!(self.tokens.get(at + 2), Some(Token::Ident(word)) if word == "result")
                                || self.tokens.get(at + 3) != Some(&Token::Comma)
                            {
                                return Err(self.error(
                                    "`allocates` names the allocation the function returns: `allocates(result, n)`",
                                ));
                            }
                            if allocates_result {
                                return Err(self.error("a function states `allocates` once"));
                            }
                            allocates_result = true;
                            self.tokens[at] = Token::Ident("allocation".to_string());
                        } else if self.peek_ident() != Some("produces") {
                            let keyword = self.peek_ident().unwrap_or("end of input");
                            return Err(self.error(format!(
                                "conditional function contracts accept `produces`, `allocates` and `consumes`, got `{keyword}`"
                            )));
                        }
                        let produces_start = self.here();
                        let keyword_at = self.position;
                        if !allocates {
                            self.position += 1;
                        }
                        let resource = self.parse_function_contract_memory_binding();
                        if allocates {
                            self.tokens[keyword_at] = Token::Ident("allocates".to_string());
                        }
                        let resource = resource?;
                        if matches!(resource, ResourceClause::Named { .. }) {
                            return Err(self.error(
                                "conditional `produces` clauses cannot introduce named resource instances yet",
                            ));
                        }
                        let proof = self.parse_proof_clause_or_default()?;
                        ensure_kinds.push(ClaimClauseKind::Produces);
                        clause_positions.push(produces_start.clone());
                        ensures.push(
                            apply_contract_lets_to_ensure_clause(
                                EnsureClause {
                                    refinement: None,
                                    proof_bindings: Vec::new(),
                                    proof_goal: None,
                                    name: None,
                                    ensure: Ensure::Resource(resource),
                                    proof,
                                    borrowed: false,
                                    view_source: None,
                                    condition: Some(condition.clone()),
                                },
                                &contract_lets,
                            )
                            .map_err(|message| self.error(message))?,
                        );
                    }
                    self.expect(Token::RBrace)?;
                }
                Some("decreases") => {
                    self.position += 1;
                    if decreases.is_some() {
                        return Err(self.error(format!(
                            "duplicate `decreases` clause in `{}`",
                            signature.name()
                        )));
                    }
                    // D6: one expression, classified after resolution.
                    // `decreases n;`, `decreases list(node);`, and
                    // `decreases sub;` are the same syntax here; declared
                    // resource expansion decides which measure each one is.
                    // A parenthesized list of two or more components is a
                    // lexicographic tuple, the loop slot's syntax; a single
                    // parenthesized expression stays one expression.
                    // A measure reads the contract `let`s it names as
                    // bindings, lowered once where they are bound, as every
                    // other contract expression does.
                    let with_lets = |expression: SyntaxTerm| {
                        apply_contract_lets_to_expression(expression, &contract_lets)
                    };
                    let mut components = Vec::new();
                    if self.peek() == Some(&Token::LParen) {
                        let start = self.position;
                        self.position += 1;
                        let first = self.parse_measure_component()?;
                        if self.peek() == Some(&Token::Comma) {
                            components.push(first);
                            while self.peek() == Some(&Token::Comma) {
                                self.position += 1;
                                components.push(self.parse_measure_component()?);
                            }
                            self.expect(Token::RParen)?;
                        } else {
                            self.position = start;
                        }
                    }
                    if components.is_empty() {
                        let measure = self.parse_measure_component()?;
                        self.expect(Token::Semicolon)?;
                        decreases = Some(FunctionDecrease::Unresolved(
                            with_lets(measure).map_err(|message| self.error(message))?,
                        ));
                    } else {
                        self.expect(Token::Semicolon)?;
                        decreases = Some(FunctionDecrease::Lexicographic(
                            components
                                .iter()
                                .map(|component| with_lets(component.clone()))
                                .collect::<Result<Vec<_>, _>>()
                                .map_err(|message| self.error(message))?,
                        ));
                    }
                }
                Some("owns") => {
                    self.position += 1;
                    if self.value_binder_follows(false) {
                        return Err(self.value_binder_refusal(false));
                    }
                    let resource = self.parse_function_contract_memory_binding()?;
                    self.record_entry_resource_target(&resource);
                    let proof = self.parse_proof_clause_or_default()?;
                    let (resource, ensure) =
                        borrowed_resource_clauses(resource, proof, &contract_lets)
                            .map_err(|message| self.error(message))?;
                    self.record_callee_resource_binder(
                        signature.name(),
                        &resource,
                        &parameter_names_in_order,
                        CalleeResourceBinderKind::Supplied,
                    );
                    requirement_positions.push(clause_start.clone());
                    requires.push(Requirement::Resource(resource));
                    ensure_kinds.push(ClaimClauseKind::Owns);
                    clause_positions.push(clause_start.clone());
                    ensures.push(ensure);
                }
                Some("forall") => {
                    if !external {
                        return Err(
                            self.error("iterated views currently require an external contract")
                        );
                    }
                    self.position += 1;
                    self.expect(Token::LParen)?;
                    let index = self.expect_ident("iterated view index")?;
                    self.expect(Token::Colon)?;
                    if self.parse_click_type()?.0 != ClickType::Program(InterfaceType::Int32) {
                        return Err(self.error("an iterated view index must have type int32"));
                    }
                    self.expect(Token::RParen)?;
                    self.expect_ident_spelling("where")?;
                    let range = self.parse_proposition()?;
                    let (lower, upper) = crate::surface::lowering::written_index_bounds(
                        &index.clone().into(),
                        &range,
                    )
                    .ok_or_else(|| {
                        self.error("an iterated view needs bounds lo <= i and i < hi")
                    })?;
                    self.expect(Token::LBrace)?;
                    self.expect_ident_spelling("views")?;
                    let element = self.parse_resource_target(ResourceAccessMode::View)?;
                    self.expect(Token::Semicolon)?;
                    self.expect(Token::RBrace)?;
                    iterated_views.push(IteratedView {
                        index,
                        lower,
                        upper,
                        element,
                    });
                }
                Some("views") => {
                    self.position += 1;
                    if self.value_binder_follows(true) {
                        return Err(self.value_binder_refusal(true));
                    }
                    self.uninitialized_memory_allowed = true;
                    let resource = self.parse_resource_target(ResourceAccessMode::View);
                    self.uninitialized_memory_allowed = false;
                    let resource = resource?;
                    if self.peek_ident() == Some("as") {
                        self.position += 1;
                        if !matches!(
                            resource,
                            ResourceClause::ViewMemory(_) | ResourceClause::Declared { .. }
                        ) {
                            return Err(self.error(
                                "a named input view must name one memory range or composite",
                            ));
                        }
                        if self.peek() == Some(&Token::SharedObjectView) {
                            self.position += 1;
                            if shared_object_view.replace(requires.len()).is_some() {
                                return Err(self.error("duplicate shared object view"));
                            }
                        } else if let Some(Token::RustLoanSource(name)) = self.peek() {
                            if loan_inputs.insert(name.clone(), requires.len()).is_some() {
                                return Err(self.error("duplicate returned loan source"));
                            }
                            self.position += 1;
                        } else {
                            let name = self.expect_ident("input view name")?;
                            if view_inputs.insert(name.clone(), requires.len()).is_some() {
                                return Err(
                                    self.error(format!("duplicate input view name `{name}`"))
                                );
                            }
                        }
                    }
                    self.expect(Token::Semicolon)?;
                    requirement_positions.push(clause_start.clone());
                    requires.push(
                        apply_contract_lets_to_requirement(
                            Requirement::Resource(resource),
                            &contract_lets,
                        )
                        .map_err(|message| self.error(message))?,
                    );
                }
                Some(keyword @ ("moves_in" | "moves_out")) => {
                    // Authored move promises remain assumption-only.
                    if (!external && !forwarded_move)
                        || self.in_contract_definition
                        || self.in_override_contract
                        || self.rust_trait_interface.is_some()
                    {
                        return Err(self.error(
                            "moves_in and moves_out require an assumed function interface",
                        ));
                    }
                    let input = keyword == "moves_in";
                    self.position += 1;
                    let resource = self.parse_owned_resource_target()?;
                    if !matches!(
                        resource,
                        ResourceClause::Declared {
                            access: ResourceAccessMode::Own,
                            ..
                        }
                    ) {
                        return Err(self.error_at(
                            clause_start,
                            "moves_in and moves_out require an owned declared resource",
                        ));
                    }
                    self.expect(Token::Semicolon)?;
                    let resource = apply_contract_lets_to_resource_clause(resource, &contract_lets)
                        .map_err(|message| self.error(message))?;
                    if input {
                        self.record_entry_resource_target(&resource);
                        moves_in.insert(requires.len());
                        requirement_positions.push(clause_start);
                        requires.push(Requirement::Resource(resource));
                    } else {
                        moves_out.insert(
                            ensures.len(),
                            if forwarded_move {
                                crate::kernel::IntactTransfer::Forwarded
                            } else {
                                crate::kernel::IntactTransfer::Assumed
                            },
                        );
                        ensure_kinds.push(ClaimClauseKind::Produces);
                        clause_positions.push(clause_start);
                        ensures.push(resource_ensure(
                            resource,
                            SourceProof::Default,
                            &contract_lets,
                            false,
                            None,
                        ));
                    }
                }
                Some("consumes") => {
                    self.position += 1;
                    if self.value_binder_follows(false) {
                        return Err(self.value_binder_refusal(false));
                    }
                    let resource = self.parse_function_contract_memory_binding()?;
                    self.record_entry_resource_target(&resource);
                    if self.peek_ident() == Some("as") {
                        self.position += 1;
                        if !matches!(resource, ResourceClause::Declared { .. }) {
                            return Err(self.error("a named consumed borrow must be one composite"));
                        }
                        let name = self.expect_ident("borrow source name")?;
                        if view_inputs.insert(name.clone(), requires.len()).is_some() {
                            return Err(
                                self.error(format!("duplicate borrow source name `{name}`"))
                            );
                        }
                    }
                    self.expect(Token::Semicolon)?;
                    let resource = apply_contract_lets_to_resource_clause(resource, &contract_lets)
                        .map_err(|message| self.error(message))?;
                    self.record_callee_resource_binder(
                        signature.name(),
                        &resource,
                        &parameter_names_in_order,
                        CalleeResourceBinderKind::Supplied,
                    );
                    requirement_positions.push(clause_start.clone());
                    requires.push(Requirement::Resource(resource));
                }
                Some(keyword @ ("allocates" | "produces" | "projects"))
                    if keyword != "allocates" || self.peek_next() == Some(&Token::LParen) =>
                {
                    use crate::kernel::ResourceViewSource;
                    let projection = keyword == "projects";
                    if projection
                        && (!external
                            || self.in_contract_definition
                            || self.in_override_contract
                            || self.rust_trait_interface.is_some())
                    {
                        return Err(self.error("projects requires an assumed function interface"));
                    }
                    let (resource, view_source) = if keyword == "allocates" {
                        // `allocates(result, n)` is `produces allocation(result, n)`
                        // of an allocation the call creates: no pointer that existed
                        // before the call reaches it, as none reaches `malloc`'s.
                        let at = self.position;
                        if !matches!(self.tokens.get(at + 2), Some(Token::Ident(word)) if word == "result")
                            || self.tokens.get(at + 3) != Some(&Token::Comma)
                        {
                            return Err(self.error(
                                "`allocates` names the allocation the function returns: `allocates(result, n)`",
                            ));
                        }
                        if allocates_result {
                            return Err(self.error("a function states `allocates` once"));
                        }
                        allocates_result = true;
                        self.tokens[at] = Token::Ident("allocation".to_string());
                        let resource = self.parse_function_contract_memory_binding();
                        self.tokens[at] = Token::Ident("allocates".to_string());
                        (resource?, None)
                    } else {
                        self.position += 1;
                        if !projection
                            && self.peek_ident() == Some("view")
                            && self.peek_next() == Some(&Token::LParen)
                        {
                            let explicit_source = self.matching_parentheses[self.position + 1]
                                .is_some_and(|close| matches!(self.tokens.get(close + 1), Some(Token::Ident(keyword)) if keyword == "from"));
                            let declared_resource = self
                                .symbols
                                .declares(names::DeclarationKind::Resource, "view")
                                || self.declared_resource_fields.contains_key("view");
                            if explicit_source || !declared_resource {
                                self.position += 2;
                                let resource =
                                    self.parse_resource_target(ResourceAccessMode::View)?;
                                if !matches!(resource, ResourceClause::ViewMemory(_)) {
                                    return Err(
                                        self.error("a produced view must name one memory range")
                                    );
                                }
                                self.expect(Token::RParen)?;
                                let source = if explicit_source {
                                    self.expect_ident_spelling("from")?;
                                    Some(self.parse_view_source(&view_inputs, shared_object_view)?)
                                } else {
                                    None
                                };
                                let proof = self.parse_proof_clause_or_default()?;
                                ensure_kinds.push(ClaimClauseKind::Produces);
                                clause_positions.push(clause_start.clone());
                                ensures.push(
                                    apply_contract_lets_to_ensure_clause(
                                        EnsureClause {
                                            refinement: None,
                                            proof_bindings: Vec::new(),
                                            proof_goal: None,
                                            name: None,
                                            ensure: Ensure::Resource(resource),
                                            proof,
                                            borrowed: false,
                                            view_source: source.map(ResourceViewSource::Covered),
                                            condition: None,
                                        },
                                        &contract_lets,
                                    )
                                    .map_err(|message| self.error(message))?,
                                );
                                continue;
                            }
                        }
                        let resource = self.parse_function_contract_memory_binding()?;
                        let view_source = if self.peek_ident() == Some("from") {
                            if !matches!(resource, ResourceClause::Declared { .. }) {
                                return Err(self.error(
                                    "`from` requires a produced view or an unnamed composite resource",
                                ));
                            }
                            self.position += 1;
                            Some(if let Some(Token::RustLoanSource(name)) = self.peek() {
                                let source = loan_inputs
                                    .get(name)
                                    .copied()
                                    .ok_or_else(|| self.error("missing returned loan source"))?;
                                self.position += 1;
                                ResourceViewSource::ForwardedProjection(source)
                            } else {
                                let source =
                                    self.parse_view_source(&view_inputs, shared_object_view)?;
                                if projection {
                                    ResourceViewSource::Projection(source)
                                } else {
                                    ResourceViewSource::Covered(source)
                                }
                            })
                        } else if projection {
                            return Err(
                                self.error("projects requires a named input view after `from`")
                            );
                        } else {
                            None
                        };
                        (resource, view_source)
                    };
                    let proof = self.parse_proof_clause_or_default()?;
                    let resource = apply_contract_lets_to_resource_clause(resource, &contract_lets)
                        .map_err(|message| self.error(message))?;
                    self.record_callee_resource_binder(
                        signature.name(),
                        &resource,
                        &parameter_names_in_order,
                        CalleeResourceBinderKind::Produced,
                    );
                    ensure_kinds.push(ClaimClauseKind::Produces);
                    clause_positions.push(clause_start.clone());
                    ensures.push(resource_ensure(
                        resource,
                        proof,
                        &contract_lets,
                        false,
                        view_source,
                    ));
                }
                Some("constructs") => {
                    self.position += 1;
                    let resource = self.parse_owned_resource_target()?;
                    self.expect(Token::Semicolon)?;
                    constructs.push(
                        apply_contract_lets_to_resource_clause(resource, &contract_lets)
                            .map_err(|message| self.error(message))?,
                    );
                }
                Some("ensures") => {
                    let ensure = self.parse_ensure_clause()?;
                    if let Ensure::Proposition(proposition) = ensure.ensure() {
                        let mut variables = BTreeSet::new();
                        collect_current_proposition_variables(proposition, &mut variables);
                        if variables.contains("exception") {
                            return Err(self.error(
                                "`exception` is available only in an `exceptional ensures` clause",
                            ));
                        }
                    }
                    ensure_kinds.push(ClaimClauseKind::Ensures);
                    clause_positions.push(if ensure.refinement.is_some() {
                        None
                    } else {
                        clause_start.clone()
                    });
                    ensures.push(
                        apply_contract_lets_to_ensure_clause(ensure, &contract_lets)
                            .map_err(|message| self.error(message))?,
                    );
                }
                Some("exceptional") => {
                    if signature.exceptional_type().is_none() {
                        return Err(self.error(format!(
                            "`exceptional ensures` requires `throws` in the signature of `{}`",
                            signature.name()
                        )));
                    }
                    exceptional_positions.push(clause_start.clone());
                    self.position += 1;
                    self.expect_ident_spelling("ensures")?;
                    let ensure = self.parse_ensure_clause_after_keyword()?;
                    let Ensure::Proposition(proposition) = ensure.ensure() else {
                        return Err(
                            self.error("exceptional postconditions must be pure propositions")
                        );
                    };
                    let mut variables = BTreeSet::new();
                    collect_current_proposition_variables(proposition, &mut variables);
                    if variables.contains("result") {
                        return Err(self.error(
                            "`result` is not available in an `exceptional ensures` clause; use `exception` for the thrown payload",
                        ));
                    }
                    exceptional_ensures.push(
                        apply_contract_lets_to_ensure_clause(ensure, &contract_lets)
                            .map_err(|message| self.error(message))?,
                    );
                }
                Some(keyword) => {
                    return Err(self.error(format!(
                        "expected `let`, `requires`, `decreases`, `owns`, `views`, `consumes`, `produces`, `constructs`, `ensures`, `exceptional ensures`, or `}}` in `{}`, got `{keyword}`",
                        signature.name()
                    )));
                }
                None => {
                    return Err(self.error(format!(
                        "expected `let`, `requires`, `decreases`, `owns`, `views`, `consumes`, `produces`, `constructs`, `ensures`, or `}}` in `{}`",
                        signature.name()
                    )));
                }
            }
        }
        let body_close = self.here();
        self.expect(Token::RBrace)?;
        let named_string_literals = std::mem::take(&mut self.named_string_literals);
        let grouped_proof_position = self.here();
        let grouped_proof = if self.peek_ident() == Some("by") {
            let proof = self.parse_by_clause()?;
            // The grouped proof proves every claim without its own `by`; one
            // that would prove none is refused rather than silently unused.
            let mut claims = ensures.iter().chain(exceptional_ensures.iter()).peekable();
            if claims.peek().is_some()
                && claims.all(|clause| !matches!(clause.proof(), SourceProof::Default))
            {
                return Err(self.error(
                    "this grouped function proof proves no claim: every postcondition has its own `by`",
                ));
            }
            Some(proof)
        } else {
            None
        };
        if external && written_instance {
            // Generated externs inherit the generic declaration's contract at
            // concrete types. Its clause proofs are checked on the generic
            // body, not copied into the extern contracts of its instances.
            for clause in ensures.iter_mut().chain(exceptional_ensures.iter_mut()) {
                clause.proof = SourceProof::Default;
            }
        }
        if external
            && (decreases.is_some()
                || grouped_proof.is_some()
                || ensures
                    .iter()
                    .chain(exceptional_ensures.iter())
                    .any(|ensure| !matches!(ensure.proof(), SourceProof::Default)))
        {
            return Err(
                self.error("external function contracts cannot carry proof or decreases clauses")
            );
        }
        if signature.exceptional_type().is_some()
            && (!constructs.is_empty()
                || requires.iter().any(|requirement| matches!(requirement, Requirement::Resource(resource)
                    if !matches!(resource, ResourceClause::OwnMemory(_) | ResourceClause::ViewMemory(_) | ResourceClause::MemoryAggregate { .. })))
                || ensures.iter().any(|ensure| {
                    matches!(ensure.ensure(), Ensure::Resource(_)) && !ensure.borrowed
                })
                || requires
                    .iter()
                    .filter(|requirement| matches!(requirement, Requirement::Resource(_)))
                    .count()
                    != ensures.iter().filter(|ensure| ensure.borrowed).count()
                        + requires
                            .iter()
                            .filter(|requirement| {
                                matches!(
                                    requirement,
                                    Requirement::Resource(
                                        ResourceClause::ViewMemory(_)
                                            | ResourceClause::MemoryAggregate {
                                                access: ResourceAccessMode::View,
                                                ..
                                            }
                                    )
                                )
                            })
                            .count())
        {
            return Err(self.error("throwing contracts support borrowed memory `owns` and `views`, not resource transitions"));
        }
        // `diverges` says the function may not return, so it cannot also ask
        // for the termination evidence a `decreases` clause requests, and
        // every loop that says it may not exit needs the function to say so.
        if signature.diverges() && decreases.is_some() {
            return Err(self.error(format!(
                "`{}` is declared `diverges` and cannot also carry a function-level `decreases` clause",
                signature.name()
            )));
        }
        if !signature.diverges() {
            let mut loop_clauses = Vec::new();
            if let Some(proof) = &grouped_proof {
                proof.collect_termination_loop_clauses(&mut loop_clauses);
            }
            for ensure in ensures.iter().chain(exceptional_ensures.iter()) {
                ensure
                    .proof()
                    .collect_termination_loop_clauses(&mut loop_clauses);
            }
            if let Some(clause) = loop_clauses.iter().find(|clause| clause.diverges()) {
                if self.language == SourceLanguage::Cpp {
                    return Err(self.error(format!(
                        "{} in `{}` is declared `diverges`, but a C++ function requires a terminating contract: C++ makes an endless loop undefined behavior, so rank the loop with `decreases`",
                        loop_clause_description(clause.label()),
                        signature.name()
                    )));
                }
                return Err(self.error(format!(
                    "{} in `{}` is declared `diverges`, so `{}` must be declared `diverges` too",
                    loop_clause_description(clause.label()),
                    signature.name(),
                    signature.name()
                )));
            }
        }
        let local_object_names = table_name
            .as_ref()
            .and_then(|name| self.local_object_names_by_function.get(name))
            .cloned()
            .unwrap_or_default();
        let program_object_names = table_name
            .as_ref()
            .and_then(|name| self.program_object_names_by_function.get(name))
            .cloned()
            .unwrap_or_else(|| {
                std::sync::Arc::new(self.names.object_declarations.keys().cloned().collect())
            });
        self.names.spec_types = previous_spec_types;
        self.names.program_parameter_types = previous_c_parameter_types;
        self.abstract_pointer_params = previous_abstract_pointer_params;
        self.names.program_object_names = previous_c_object_names;
        self.reference_binding_function = previous_reference_binding_function;
        self.c_library_names = previous_c_library_names;
        self.rust_loop_iterators = previous_loop_iterators;
        let parameter_struct_casts = std::mem::replace(
            &mut self.names.parameter_struct_casts,
            previous_parameter_struct_casts,
        );
        self.in_function_block = previous_function_block;
        if let Some(function) = &table_name
            && !self.in_contract_definition
            && !self.verifies_rust()
            && !self.verifies_cpp()
        {
            self.name_addressed_declarations(first_addressed, function);
        }
        self.names.end_declaration(block_scope);
        self.names.resource_bindings = previous_resource_bindings;
        self.names.resource_targets = previous_resource_targets;
        self.names.object_declarations = previous_objects;
        self.names.boolean_objects = previous_boolean_objects;
        self.names
            .replace(NameKind::ReferenceParameter, previous_reference_params);
        self.names
            .replace(NameKind::ReferenceResult, previous_reference_result);
        self.current_result_interface_type = previous_result_c_type;
        self.names
            .replace(NameKind::IntegerParameter, previous_integer_params);
        self.names
            .replace(NameKind::IntegerLet, previous_integer_lets);
        self.restore_let_operands(previous_let_operands);
        self.integer_literal_context = previous_integer_literal_context;

        // Flattening an aggregate clause keeps the clause the author wrote
        // beside each member, so diagnostics number clauses as written.
        let mut requirement_source_clauses = Vec::new();
        let requires: Vec<Requirement> = requires
            .into_iter()
            .enumerate()
            .flat_map(|(source, requirement)| {
                let expanded = expand_aggregate_requirement(requirement);
                requirement_source_clauses.extend(std::iter::repeat_n(source, expanded.len()));
                expanded
            })
            .collect();
        let constructs: Vec<ResourceClause> = constructs
            .into_iter()
            .flat_map(expand_aggregate_resource_clause)
            .collect();
        let mut ensure_source_clauses = Vec::new();
        let ensures: Vec<EnsureClause> = ensures
            .into_iter()
            .enumerate()
            .flat_map(|(source, ensure)| {
                let expanded = expand_aggregate_ensure_clause(ensure);
                ensure_source_clauses.extend(std::iter::repeat_n(source, expanded.len()));
                expanded
            })
            .collect();

        if self.verifies_rust()
            && !self.rust_abstract_type_parameters.is_empty()
            && rust_generic_states::reads_value_not_held(&ensures, signature.parameters())
        {
            return Err(self.error(format!(
                "`{}`: a clause reads a quantified value at another program point, where a \
                 type parameter can own memory; say which parameter it came from, and compare \
                 `old(v)` with `result` or a place, not with `v`: \
                 `o == Option<T>::Some(v) implies result == old(v)`",
                signature.name(),
            )));
        }

        let mut object_alignment_facts = Vec::new();
        for requirement in &requires {
            requirement_object_alignment_facts(requirement, &mut object_alignment_facts);
            if let Requirement::Resource(clause) = requirement {
                object_alignment_facts.extend(object_boolean_facts(clause));
            }
        }
        let mut ensures = ensures;
        for index in 0..ensures.len() {
            let facts = match &ensures[index].ensure {
                Ensure::Resource(clause @ ResourceClause::OwnMemory(_)) => {
                    object_boolean_facts(clause)
                }
                // A projected Rust `&bool` lends a live bool just as a direct
                // `views *b` does. The projection holds the view inside its
                // composite, so no separate memory clause names the byte.
                Ensure::Resource(_)
                    if rust_shared_result
                        && boolean_referent(Some(signature.return_type())).is_some()
                        && matches!(
                            ensures[index].view_source,
                            Some(
                                crate::kernel::ResourceViewSource::Projection(_)
                                    | crate::kernel::ResourceViewSource::ForwardedProjection(_)
                            )
                        ) =>
                {
                    vec![boolean_byte_fact(
                        ProgramExpression::Variable("result".into()),
                        0,
                    )]
                }
                _ => continue,
            };
            for fact in facts {
                let mut stated = ensures[index].clone();
                stated.ensure = Ensure::Proposition(fact);
                stated.borrowed = false;
                stated.view_source = None;
                ensure_source_clauses.push(ensure_source_clauses[index]);
                ensures.push(stated);
            }
        }
        let mut requires = requires;
        requires.extend(
            object_alignment_facts
                .into_iter()
                .map(Requirement::Proposition),
        );

        let mut parameter_field_places: BTreeMap<_, _> = signature
            .parameters()
            .iter()
            .filter_map(|parameter| {
                let layout = self.struct_layouts.get(parameter.struct_name()?)?;
                Some((
                    crate::kernel::BindingName::from(parameter.name()),
                    super::scalar_field_places(layout, &self.struct_layouts),
                ))
            })
            .collect();
        // A local of struct-pointer type is printed as a parameter is. The
        // signature wins a shared spelling.
        for (name, struct_name) in table_name
            .as_ref()
            .and_then(|name| self.locals_by_function.get(name))
            .into_iter()
            .flat_map(|locals| locals.types.iter())
            .filter_map(|(name, ty)| Some((name, ty.pointee()?.struct_name()?)))
        {
            if signature
                .parameters()
                .iter()
                .all(|parameter| parameter.name() != name)
                && let Some(layout) = self.struct_layouts.get(struct_name)
            {
                parameter_field_places.insert(
                    crate::kernel::BindingName::from(name),
                    super::scalar_field_places(layout, &self.struct_layouts),
                );
            }
        }
        if let Some(places) = table_name
            .as_ref()
            .and_then(|name| self.local_bindings.field_places.get(name))
        {
            parameter_field_places.extend(
                places
                    .iter()
                    .map(|(binding, fields)| (binding.clone(), fields.clone())),
            );
        }
        let pointee_field_places =
            super::pointee_field_places(parameter_field_places.values(), &self.struct_layouts);
        let recursion_peers = table_name
            .as_ref()
            .and_then(|name| self.recursion_peers_by_function.get(name))
            .cloned()
            .unwrap_or_default();
        // A named contract's value parameters follow its C parameters, so its
        // clauses read them as they read the C parameters.
        let mut signature = signature;
        if self.in_contract_definition {
            signature
                .parameters
                .extend(self.contract_value_parameters.iter().cloned());
        }
        // An ordinary function's value parameters follow its C parameters
        // too, as the contract value parameters a call supplies and its body
        // is proved for every value of.
        let witness_count = if self.in_contract_definition {
            0
        } else {
            let value_parameters = std::mem::take(&mut self.contract_value_parameters);
            let count = value_parameters.len();
            signature.parameters.extend(value_parameters);
            count
        };
        // A closure's captures lead its signature, as they lead its function.
        if !external
            && let Some(captures) = table_name
                .as_ref()
                .and_then(|name| self.closure_captures.get(name))
        {
            let mut parameters = captures.clone();
            parameters.append(&mut signature.parameters);
            signature.parameters = parameters;
        }
        let dependent_transfers: Vec<_> = self
            .callee_resource_binders
            .get(signature.name())
            .into_iter()
            .flat_map(|bindings| bindings.values())
            .filter_map(|b| b.transfer.clone())
            .collect();
        if !self.deferred_types
            && !dependent_transfers.is_empty()
            && (external || self.in_contract_definition || self.in_override_contract)
        {
            return Err(self.error("abstract resource transfers require a checked C function body"));
        }
        Ok(FunctionBlock {
            dependent_transfers,
            body: DeclarationBody {
                name: name_position,
                grouped_proof: grouped_proof.as_ref().and(grouped_proof_position),
                open: body_open,
                close: body_close,
                clauses: clause_positions,
                requirement_clauses: requirement_positions,
                exceptional_clauses: exceptional_positions,
                implicit_proofs: self.implicit_proof_spans[first_implicit_proof..].to_vec(),
                proof_clauses: self.proof_clause_spans[first_proof_clause..].to_vec(),
            },
            program_object_names,
            local_object_names,
            recursion_peers,
            signature,
            external,
            one_call_proof: false,
            tactic_procedure: false,
            requires,
            unnamed_entry_resource_calls: {
                let calls = self.entry_resource_targets.unnamed_call_spellings();
                (!calls.is_empty()).then(|| std::sync::Arc::new(calls))
            },
            requirement_source_clauses,
            moves_in,
            moves_out,
            iterated_views,
            decreases,
            structural_clauses: StructuralClauses::default(),
            constructs,
            ensures,
            exceptional_ensures,
            named_string_literals: std::sync::Arc::new(named_string_literals),
            ensure_source_clauses,
            grouped_proof: grouped_proof.map(std::sync::Arc::new),
            parameter_struct_casts,
            parameter_field_places,
            pointee_field_places,
            witness_count,
            allocates_result,
        })
    }

    fn push_contract_let(
        &mut self,
        bindings: &mut Vec<ContractLetBinding>,
        binding: ContractLetBinding,
    ) {
        // Keep the integer literal context active for clauses that use this binding.
        if matches!(binding.click_type, Some(ClickType::Integer)) {
            self.integer_literal_context = true;
            self.names
                .insert(NameKind::IntegerLet, binding.name.clone());
        }
        bindings.push(binding);
    }

    fn parse_contract_let_binding(&mut self) -> Result<ContractLetBinding, ClickError> {
        self.expect_ident_spelling("let")?;
        let name = self.expect_ident("let binding name")?;
        self.refuse_bool_literal_binder(&name)?;
        let mut click_type = if self.peek() == Some(&Token::Colon) {
            self.position += 1;
            let (click_type, _) = self.parse_click_type()?;
            if matches!(click_type.interface_type(), Some(InterfaceType::Struct(_))) {
                return Err(self.error("only pointer-to-struct types are supported"));
            }
            Some(click_type)
        } else {
            None
        };
        let kind = if self.peek() == Some(&Token::Equal) {
            self.position += 1;
            let previous_integer_literal_context = std::mem::replace(
                &mut self.integer_literal_context,
                matches!(click_type.as_ref(), Some(ClickType::Integer)),
            );
            let value = self.parse_contract_expression();
            self.integer_literal_context = previous_integer_literal_context;
            let value = value?;
            // The annotation is the value's expected type; without one,
            // arithmetic on a machine value has no meaning.
            let value = match &click_type {
                Some(ClickType::Integer) => self.integer_type_context(value, ClickType::Integer)?,
                Some(ClickType::Program(ty)) => {
                    // Retain the binding-specific literal diagnostic and plain char's byte type.
                    let value = self.typed_let_literal(&name, *ty, value)?;
                    if integer_conversions::machine_integer_source_type(*ty) {
                        self.integer_type_context(value, ClickType::Program(*ty))?
                    } else {
                        value
                    }
                }
                Some(_) => value,
                None => {
                    click_type = integer_inference::infer(
                        &value,
                        integer_inference::Context::Binding,
                        &|term| {
                            Ok::<_, ClickError>(
                                self.integer_operand(term).then_some(ClickType::Integer),
                            )
                        },
                    )?;
                    if click_type == Some(ClickType::Integer)
                        && !matches!(value, SyntaxTerm::IntegerContext(_))
                    {
                        // Retain the inferred type on the value as well as
                        // its name, including through old, at and nested lets.
                        self.integer_type_context(value, ClickType::Integer)?
                    } else {
                        value
                    }
                }
            };
            ContractLetBindingKind::Value(value)
        } else if self.peek_ident() == Some("where") {
            self.position += 1;
            if click_type.is_none() {
                return Err(self.error("`let ... where` requires an explicit type annotation"));
            }
            let names = self.names.scope();
            self.names.shadow_outer_value(&name);
            let condition = self.parse_proposition();
            self.names.end(names);
            ContractLetBindingKind::Where(condition?)
        } else if self.peek() == Some(&Token::Semicolon) && click_type.is_some() {
            ContractLetBindingKind::Parameter
        } else {
            return Err(self.error("expected `=` or `where` in `let` binding"));
        };
        self.expect(Token::Semicolon)?;
        Ok(ContractLetBinding {
            name,
            click_type,
            kind,
        })
    }

    fn parse_function_signature(&mut self) -> Result<ParsedFunctionSignature, ClickError> {
        if std::mem::take(&mut self.pending_tactic_signature) {
            self.signature_name = self.here();
            let name = self.expect_ident("tactic name")?;
            self.expect(Token::LParen)?;
            let parsed_parameters = self.parse_click_parameters()?;
            self.expect(Token::RParen)?;
            if let Some(parameter) = parsed_parameters
                .parameters
                .iter()
                .find(|parameter| parameter.click_type().interface_type().is_none())
            {
                return Err(self.error(format!(
                    "tactic parameter `{}` has a mathematical type; tactic parameters are C \
                     scalars and pointers in this release",
                    parameter.name()
                )));
            }
            if matches!(self.peek_ident(), Some("throws" | "diverges")) {
                return Err(self.error(format!(
                    "a tactic runs no code, so its signature cannot declare `{}`",
                    self.peek_ident().unwrap_or_default()
                )));
            }
            return Ok(ParsedFunctionSignature {
                signature: FunctionSignature {
                    c_source: None,
                    origin: None,
                    return_type: InterfaceType::Void,
                    return_pointee_constant: false,
                    return_reference: false,
                    name,
                    parameters: parsed_parameters.parameters,
                    exceptional_type: None,
                    diverges: false,
                    declared_loadable_bytes: parsed_parameters.declared_loadable_bytes,
                    rust_spelling: Default::default(),
                },
                reference_params: parsed_parameters.reference_params,
                rust_shared_result: false,
            });
        }
        self.rust_vec_params.clear();
        self.rust_declared_values.clear();
        if self.peek_ident() == Some("fn") {
            return self.parse_rust_function_signature();
        }
        // A C++ head is the C++ declaration: `static` marks a static member,
        // and a constructor or destructor has no return type.
        let is_static = self.verifies_cpp() && self.peek_ident() == Some("static");
        if is_static {
            self.position += 1;
        }
        let returnless = self.verifies_cpp() && self.cpp_returnless_declarator_follows();
        let parsed_return_type = if returnless {
            ParsedType {
                interface_type: InterfaceType::Void,
                constant: false,
                pointee_constant: false,
                reference: false,
            }
        } else {
            self.parse_type()?
        };
        if parsed_return_type.constant {
            return Err(
                self.error("const-qualified function return types are not supported in this slice")
            );
        }
        let return_type = if let Some(struct_name) = parsed_return_type.interface_type.struct_name()
        {
            self.scalar_struct_value_type(struct_name)?
        } else {
            parsed_return_type.interface_type
        };
        let mut c_source = None;
        self.signature_name = self.here();
        let (name, receiver) = if let Some(binding) = &self.current_reference_binding {
            (binding.to_string(), None)
        } else if self.verifies_cpp() {
            let declarator = self.parse_cpp_declarator(is_static)?;
            if declarator.returnless != returnless {
                return Err(self.error(if declarator.returnless {
                    "a constructor or destructor has no return type"
                } else {
                    "a C++ head needs its return type"
                }));
            }
            (declarator.name, declarator.receiver)
        } else {
            let alias = self.expect_c_declaration_ident("function name")?;
            let name =
                if let Some((alias, name)) = alias.split_once("::") {
                    c_source =
                        Some(self.lookup_source_alias(alias)?.cloned().ok_or_else(|| {
                            self.error(format!("unknown C source alias `{alias}`"))
                        })?);
                    format!("{alias}::{name}")
                } else if self.peek() == Some(&Token::ColonColon) {
                    self.position += 1;
                    let name = self.expect_ident("C function name")?;
                    c_source =
                        Some(self.lookup_source_alias(&alias)?.cloned().ok_or_else(|| {
                            self.error(format!("unknown C source alias `{alias}`"))
                        })?);
                    format!("{alias}::{name}")
                } else {
                    alias
                };
            (name, None)
        };
        self.expect(Token::LParen)?;
        let mut parsed_parameters = self.parse_parameters()?;
        self.expect(Token::RParen)?;
        // A named contract describes a function type, whose receiver is an
        // ordinary parameter; a verified or `extern` head leaves `this`
        // implicit. A member of a class template instance, whose mangled
        // name (`__`) a head does not yet spell natively, keeps its explicit
        // receiver.
        if self.verifies_cpp()
            && !self.in_contract_definition
            && !name.contains("__")
            && parsed_parameters
                .parameters
                .iter()
                .any(|parameter| parameter.name == "this")
        {
            return Err(self.error(
                "a C++ member function's `this` is implicit; write the C++ declaration, as \
                 `void Rec::method(int x)`, `Rec::Rec(int x)` or `Rec::~Rec()`",
            ));
        }
        let mut receiver_constant = false;
        let has_receiver = receiver.is_some();
        if let Some(record) = receiver {
            // `Rec::m(...) const` reads through a `const Rec* this`.
            let constant = self.peek_ident() == Some("const");
            if constant {
                self.position += 1;
            }
            receiver_constant = constant;
            let interface_type = InterfaceType::struct_type(&record).ptr();
            let this = self.parse_parameter_array_suffix(
                "this".into(),
                ParsedType {
                    interface_type,
                    constant: false,
                    pointee_constant: constant,
                    reference: false,
                },
            )?;
            parsed_parameters.parameters.insert(0, this.parameter);
        }
        // A path several C++ declarations share, as overloads do, names the
        // one whose receiver constness and parameter types the head writes.
        let name = match self.cpp_overloads.get(&name) {
            Some(overloads) => {
                let written = &parsed_parameters.parameters[usize::from(has_receiver)..];
                let mut selected =
                    overloads.iter().filter(|overload| {
                        overload.constant == receiver_constant
                            && overload.parameters.len() == written.len()
                            && overload.parameters.iter().zip(written).all(
                                |(expected, parameter)| *expected == parameter.interface_type(),
                            )
                    });
                match (selected.next(), selected.next()) {
                    (Some(overload), None) => overload.name.clone(),
                    (selected, _) => {
                        return Err(self.error(format!(
                            "`{}` names C++ overloads, {} this head's receiver constness \
                             and parameter types",
                            crate::languages::display_source_names(&name),
                            if selected.is_some() {
                                "more than one with"
                            } else {
                                "none with"
                            }
                        )));
                    }
                }
            }
            None => name,
        };
        let exceptional_type = if self.peek_ident() == Some("throws") {
            self.position += 1;
            let parsed = self.parse_type()?;
            if parsed.constant
                || parsed.pointee_constant
                || parsed.reference
                || parsed.interface_type.is_pointer()
            {
                return Err(self.error("an exception payload is an unqualified value type"));
            }
            match parsed.interface_type {
                InterfaceType::Struct(id) if self.verifies_cpp() => Some(InterfaceType::Parameter(
                    crate::languages::cpp::names::opaque_exception_type(id.name()),
                )),
                ty @ (InterfaceType::Int32 | InterfaceType::Parameter(_)) => Some(ty),
                _ => {
                    return Err(self.error(
                        "the exceptional payload must be int32 or a resolved opaque value type",
                    ));
                }
            }
        } else {
            None
        };
        // `diverges` is contextual: only the position right after the
        // parameter list, or right after a `throws` payload type, gives the
        // spelling its meaning. The order is fixed so one signature has one
        // spelling.
        let diverges = if self.peek_ident() == Some("diverges") {
            self.position += 1;
            true
        } else {
            false
        };
        if diverges && self.peek_ident() == Some("throws") {
            return Err(self.error("`throws` must come before `diverges` in a signature"));
        }
        let reference_params = parsed_parameters.reference_params;

        let parsed = ParsedFunctionSignature {
            signature: FunctionSignature {
                c_source,
                origin: None,
                return_type,
                return_pointee_constant: parsed_return_type.pointee_constant,
                return_reference: parsed_return_type.reference,
                name,
                parameters: parsed_parameters.parameters,
                exceptional_type,
                diverges,
                declared_loadable_bytes: parsed_parameters.declared_loadable_bytes,
                rust_spelling: Default::default(),
            },
            reference_params,
            rust_shared_result: false,
        };
        if self.verifies_rust() && !self.in_contract_definition {
            let replacement = rust_signature_hint(&parsed)
                .map(|signature| format!("write `{signature}`"))
                .unwrap_or_else(|| {
                    "write a `fn` signature, with methods in an `impl` block".into()
                });
            return Err(self.error(format!(
                "a Rust source's function contract uses Rust syntax; {replacement}"
            )));
        }
        Ok(parsed)
    }

    /// The index between brackets. Out of line, with the two helpers below:
    /// their callers are the recursive expression parsers, whose frames every
    /// temporary enlarges.
    #[inline(never)]
    fn parse_place_index(&mut self) -> Result<SyntaxTerm, ClickError> {
        let index = self.parse_contract_expression()?;
        Ok(index)
    }

    /// The right operand of a binary operator, with any `as` casts.
    #[inline(never)]
    fn parse_binary_operand(&mut self) -> Result<SyntaxTerm, ClickError> {
        // A declared call becomes a resource during declaration expansion.
        // In `R(p) * memory(*q)`, keep the right operand as a descriptor
        // until then. Parse one atom so the product stays left associative.
        if self.peek_ident() == Some("memory") && self.peek_next() == Some(&Token::LParen) {
            return self
                .parse_resource_subject_atom(false)
                .map(|r| SyntaxTerm::Resource(Box::new(r)));
        }
        let operand = self.parse_contract_unary()?;
        self.parse_casts(operand)
    }

    /// `true` and `false` are `bool` literals unless a C name in scope, or a
    /// proof binder, spells them; such a name keeps its meaning, as C's own
    /// `true` and `false` are conveniences rather than reserved words.
    fn bool_literal_spelling(&self, name: &str) -> Option<bool> {
        let value = match name {
            "true" => true,
            "false" => false,
            _ => return None,
        };
        let shadowed = self.names.program_parameter_types.contains_key(name)
            || self
                .names
                .program_object_names
                .as_ref()
                .is_some_and(|names| names.contains(name))
            || self.names.contains(NameKind::ProofBinder, name)
            || self.names.arm_binding_types.contains_key(name);
        (!shadowed).then_some(value)
    }

    /// Refuse a Click binder spelled `true` or `false`: inside Click those
    /// spellings are the `bool` literals, so the binder could never be read.
    fn refuse_bool_literal_binder(
        &self,
        name: &(impl binders::BinderKey + ?Sized),
    ) -> Result<(), ClickError> {
        let Some(binders::BinderKeyRef::Written(name)) = name.binder_key() else {
            return Ok(());
        };
        if matches!(name, "true" | "false") {
            return Err(self.error(format!(
                "`{name}` is a `Bool` literal and cannot name a Click binder"
            )));
        }
        Ok(())
    }

    /// Refuse an unbound loop value only when the frontend supplied the
    /// function's complete object-name table.
    fn refuse_unknown_loop_value(&self, name: &str) -> Result<(), ClickError> {
        if let Some(context) = &self.loop_name_context
            && self.names.program_object_names.is_some()
            // A loop's returning arm may close the function's postcondition.
            // Execution checking decides when this built-in value exists.
            && name != "result"
            // A loop's pass count is built in.
            && name != crate::surface::LOOP_ITERATIONS_NAME
            && !self.names.is_bound(name)
            && !self.quantifier_binders.iter().any(|bound| bound == name)
            && !self.loop_proof_value_names.contains(name)
        {
            return Err(self
                .error(format!("unknown name `{name}` in {context}"))
                .with_kind(ClickErrorKind::Type));
        }
        Ok(())
    }

    /// A program variable, or the length a slice's `name.len()` denotes.
    #[inline(never)]
    fn c_variable_expression(&mut self, name: String) -> Result<SyntaxTerm, ClickError> {
        if let Some(expression) = self.take_rust_iterator_method(&name, None)? {
            return Ok(expression);
        }
        if let Some(component) = self.take_rust_slice_method(&name, false) {
            return Ok(component);
        }
        self.refuse_unknown_loop_value(&name)?;
        if let Some(expression) = self.take_rust_vec_method(&name)? {
            return Ok(expression);
        }
        if let Some(declaration) = self.c_library_values.get(&name)
            && (self.in_pure_theorem
                || self
                    .c_library_names
                    .as_ref()
                    .is_some_and(|names| names.contains(&name)))
            && !self.names.contains(NameKind::TheoremParameter, &name)
            && !self.names.program_parameter_types.contains_key(&name)
        {
            let Some(value) = &declaration.linked_value else {
                return Err(self
                    .error(format!(
                        "C library value `{name}` requires a matching linked const declaration"
                    ))
                    .with_kind(ClickErrorKind::Type));
            };
            return Ok(SyntaxTerm::QualifiedC {
                name,
                lowered: ProgramExpression::value(value.clone()),
            });
        }
        Ok(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.into(),
        )))
    }

    fn parse_parameters(&mut self) -> Result<ParsedParameters, ClickError> {
        let mut parameters = Vec::new();
        let mut reference_params = BTreeSet::new();
        let mut declared_loadable_bytes = Vec::new();
        if self.peek() == Some(&Token::RParen) {
            return Ok(ParsedParameters {
                parameters,
                reference_params,
                declared_loadable_bytes,
            });
        }

        loop {
            // `...args`: a C variadic function's variable arguments, one
            // `List<VarArg>` (`crate::languages::c::variadic`). It is the
            // last parameter.
            if self.peek() == Some(&Token::DotDot) && self.peek_next() == Some(&Token::Dot) {
                self.position += 2;
                let name = self.expect_ident("variable-argument parameter name after `...`")?;
                self.implied_library_modules
                    .insert(crate::languages::c::variadic::STDARG_MODULE);
                parameters.push(FunctionParameter {
                    click_type: ClickType::Program(InterfaceType::Parameter(
                        crate::surface::validation::variadic_types()
                            .map_err(ClickError::new)?
                            .constructors
                            .list,
                    )),
                    name,
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                });
                if self.peek() != Some(&Token::RParen) {
                    return Err(self.error("`...args` must be the last parameter"));
                }
                return Ok(ParsedParameters {
                    parameters,
                    reference_params,
                    declared_loadable_bytes,
                });
            }
            // `const std::function<int(int)>& f` or `std::function<int(int)> f`:
            // a callable value, as a function pointer is; so is `unary f` for a
            // C function-pointer typedef.
            let callable = match self.parse_cpp_std_function_type()? {
                Some(callable) => Some(callable),
                None => self.parse_program_function_pointer_typedef()?,
            };
            if let Some(interface_type) = callable {
                let name = self.expect_ident("parameter name")?;
                parameters.push(FunctionParameter {
                    click_type: ClickType::Program(interface_type),
                    name,
                    constant: false,
                    pointee_constant: false,
                    reference: false,
                });
                match self.peek() {
                    Some(Token::Comma) => {
                        self.position += 1;
                        continue;
                    }
                    Some(Token::RParen) => {
                        return Ok(ParsedParameters {
                            parameters,
                            reference_params,
                            declared_loadable_bytes,
                        });
                    }
                    _ => return Err(self.error("expected `,` or `)` after a parameter")),
                }
            }
            // `triple values` for a C array typedef, `int values[3]`.
            if let Some((element, length, constant)) = self.parse_c_array_typedef()? {
                let name = self.expect_ident("parameter name")?;
                let parsed_type = ParsedType {
                    interface_type: element,
                    constant,
                    pointee_constant: false,
                    reference: false,
                };
                let parsed_parameter = self
                    .array_parameter_type(parsed_type, Some(length))?
                    .with_name(name);
                if let Some(bytes) = parsed_parameter.declared_bytes {
                    declared_loadable_bytes.push((parsed_parameter.parameter.name.clone(), bytes));
                }
                parameters.push(parsed_parameter.parameter);
                match self.peek() {
                    Some(Token::Comma) => {
                        self.position += 1;
                        continue;
                    }
                    Some(Token::RParen) => {
                        return Ok(ParsedParameters {
                            parameters,
                            reference_params,
                            declared_loadable_bytes,
                        });
                    }
                    _ => {
                        return Err(self.error(
                            "expected `,` or `)` after a parameter of an array typedef, \
                             which already has its length",
                        ));
                    }
                }
            }
            let parsed_type = self.parse_type()?;
            let parsed_parameter = if self.peek() == Some(&Token::LParen) {
                let (name, interface_type) =
                    self.parse_function_pointer_declarator(parsed_type.clone())?;
                ParsedParameter {
                    parameter: FunctionParameter {
                        click_type: ClickType::Program(interface_type),
                        name,
                        constant: false,
                        pointee_constant: false,
                        reference: false,
                    },
                    declared_bytes: None,
                }
            } else {
                let name = self.expect_ident("parameter name")?;
                self.parse_parameter_array_suffix(name, parsed_type)?
            };
            if parsed_parameter.parameter.is_reference() {
                reference_params.insert(parsed_parameter.parameter.name.clone());
            }
            if let Some(bytes) = parsed_parameter.declared_bytes {
                declared_loadable_bytes.push((parsed_parameter.parameter.name.clone(), bytes));
            }
            parameters.push(parsed_parameter.parameter);

            match self.peek() {
                Some(Token::Comma) => {
                    self.position += 1;
                }
                Some(Token::RParen) => {
                    return Ok(ParsedParameters {
                        parameters,
                        reference_params,
                        declared_loadable_bytes,
                    });
                }
                Some(token) => {
                    return Err(self.error(format!("expected `,` or `)`, got {token}")));
                }
                None => return Err(self.error("expected `,` or `)`, got end of input")),
            }
        }
    }

    /// A typedef name of the verified source is written only in a function
    /// head, which restates the declaration.
    fn check_head_typedef(&self, spelling: &str) -> Result<(), ClickError> {
        if self.exact_long_rank {
            return Ok(());
        }
        Err(self.error(format!(
            "`{spelling}` is a typedef name of the verified source, which a function head \
             may write; a specification writes Click's type, such as `int32`"
        )))
    }

    /// Read an abstract value or pointer with its binder still in scope.
    /// Resource annotations and layout operands must refer to the same T.
    fn parse_bound_program_type(&mut self, parameter: &str) -> InterfaceType {
        let mut ty = InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(parameter));
        self.position += 1;
        while self.peek() == Some(&Token::Star) {
            self.position += 1;
            ty = ty.ptr();
        }
        ty
    }

    fn parse_type(&mut self) -> Result<ParsedType, ClickError> {
        let mut is_constant = if self.peek_ident() == Some("const") {
            self.position += 1;
            true
        } else {
            false
        };
        // In a Click resource, sizeof(T) and alignof(T) are symbolic
        // until the resource is instantiated at a concrete type.
        if self.in_resource_definition
            && self.language == SourceLanguage::C
            && let Some(name) = self.peek_ident()
            && self.names.contains(NameKind::TypeParameter, name)
        {
            let name = name.to_owned();
            return Ok(ParsedType {
                interface_type: self.parse_bound_program_type(&name),
                constant: is_constant,
                pointee_constant: false,
                reference: false,
            });
        }
        // Opaque standard exception values have no addressable layout.
        if self.verifies_cpp()
            && (self.peek_ident() == Some("std::ios_base::failure")
                || (self.peek_ident() == Some("std")
                    && self.tokens.get(self.position + 1) == Some(&Token::ColonColon)
                    && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(name)) if name == "ios_base")
                    && self.tokens.get(self.position + 3) == Some(&Token::ColonColon)
                    && matches!(self.tokens.get(self.position + 4), Some(Token::Ident(name)) if name == "failure")))
        {
            self.position += if self.peek_ident() == Some("std::ios_base::failure") {
                1
            } else {
                5
            };
            if matches!(self.peek(), Some(Token::Amp | Token::Star)) {
                return Err(self.error("opaque exception payloads have no addressable layout"));
            }
            return Ok(ParsedType {
                interface_type: InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(
                    "std::ios_base::failure",
                )),
                constant: is_constant,
                pointee_constant: false,
                reference: false,
            });
        }
        // A generic class template's type parameter in its method's head,
        // `T`, `T&` or `T*`: a value of the abstract type, or its address.
        if self.verifies_cpp()
            && let Some(name) = self.peek_ident()
            && self.rust_abstract_type_parameters.contains(name)
        {
            let parameter = crate::kernel::TypeParameterName::intern(name);
            self.position += 1;
            let indirection = match self.peek() {
                Some(Token::Amp) => Some(true),
                Some(Token::Star) => Some(false),
                _ => None,
            };
            if let Some(reference) = indirection {
                self.position += 1;
                return Ok(ParsedType {
                    interface_type: InterfaceType::Parameter(parameter).ptr(),
                    constant: false,
                    pointee_constant: is_constant,
                    reference,
                });
            }
            return Ok(ParsedType {
                interface_type: InterfaceType::Parameter(parameter),
                constant: is_constant,
                pointee_constant: false,
                reference: false,
            });
        }
        // C++'s `std::byte` is a byte, Click's `uint8`.
        let std_byte = self.verifies_cpp()
            && self.peek_ident() == Some("std")
            && self.tokens.get(self.position + 1) == Some(&Token::ColonColon)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(word)) if word == "byte");
        // C++ names a record by its own name or path, `std::span<int>`; C
        // writes `struct name`.
        let qualified_record = if self.verifies_cpp() && !std_byte {
            self.parse_cpp_record_type()
        } else {
            None
        };
        let spelling = match &qualified_record {
            Some(record) => record.clone(),
            None if std_byte => {
                self.position += 3;
                "uint8".to_string()
            }
            None => self.expect_ident("type")?,
        };
        let cpp_record = qualified_record.is_some()
            || (self.verifies_cpp()
                && (self.struct_layouts.contains_key(&spelling)
                    || self.record_spellings.contains_key(&spelling)));
        let integer = crate::languages::c::integer_specifiers::parse(
            std::iter::once(spelling.as_str()).chain(
                self.tokens[self.position..]
                    .iter()
                    .map_while(|token| match token {
                        Token::Ident(word) => Some(word.as_str()),
                        _ => None,
                    }),
            ),
            self.plain_char,
        )
        .map_err(|message| self.error(message))?;
        // A specification type names a representation: a sidecar's `long
        // long` is `int64`, which matches a C `long` or `long long` alike. A
        // function head restates a C declaration and keeps its rank.
        let integer = integer.map(|(interface_type, count)| {
            if self.exact_long_rank {
                (interface_type, count)
            } else {
                (interface_type.erase_long_rank(), count)
            }
        });
        let typedef_rank = if self.exact_long_rank {
            self.int64_t_rank
        } else {
            LongRank::Long
        };
        // Parse one base type. A typedef supplies exactly the type denoted
        // by its declaration, including any pointer constructors.
        let mut alias_pointer = None;
        let mut interface_type = if cpp_record {
            let name = self.record_spellings.get(&spelling).unwrap_or(&spelling);
            InterfaceType::struct_type(name)
        } else if let Some((interface_type, count)) = integer {
            self.position += count - 1;
            interface_type
        } else {
            match spelling.as_str() {
                "struct" => InterfaceType::struct_type(&self.expect_ident("struct name")?),
                "union" => InterfaceType::union_type(&self.expect_ident("union name")?),
                "void" => InterfaceType::Void,
                // Stage 5 (decision D4): a function head restates its
                // language's declaration, `bool` or `_Bool`; Click's own
                // positions write `Bool`, and a Rust sidecar writes Rust's
                // `bool` there as it writes `i32`.
                "_Bool" | "bool" => {
                    if !self.exact_long_rank && !self.verifies_rust() {
                        return Err(
                            self.error(format!("`{spelling}` is not a Click type; write `Bool`"))
                        );
                    }
                    InterfaceType::Bool
                }
                "Bool" => InterfaceType::Bool,
                // Click's untyped pointer, an address and a provenance with
                // no pointee type. A function head writes its language's
                // type, so there the name is left to a C typedef.
                UNTYPED_POINTER_TYPE if !self.exact_long_rank => InterfaceType::Opaque.ptr(),
                "int8" | "int8_t" => InterfaceType::Int8,
                "int16" | "int16_t" => InterfaceType::Int16,
                "int32" | "int32_t" => InterfaceType::Int32,
                "uint8" | "uint8_t" => InterfaceType::UInt8,
                "uint16" | "uint16_t" => InterfaceType::UInt16,
                "uint32" | "uint32_t" => InterfaceType::UInt32,
                "int64" | "ssize_t" => InterfaceType::Int64(LongRank::Long),
                "int64_t" => InterfaceType::Int64(typedef_rank),
                "uint64" | "size_t" | "uintptr_t" => InterfaceType::UInt64(LongRank::Long),
                "uint64_t" => InterfaceType::UInt64(typedef_rank),
                "int128" => InterfaceType::Int128,
                "uint128" => InterfaceType::UInt128,
                "float" => InterfaceType::Float32,
                "double" => InterfaceType::Float64,
                "volatile" => {
                    return Err(self.error("the `volatile` qualifier is not supported by Click"));
                }
                _ if let Some(typedef) = self.c_typedefs.get(&spelling) => {
                    self.check_head_typedef(&spelling)?;
                    let Some((interface_type, constant, pointee_constant)) = typedef.object()
                    else {
                        return Err(self.error(format!(
                            "the typedef `{spelling}` stands for a volatile or aligned \
                             type, or for different types in two verified sources, or is an array \
                             or function pointer written other than as a parameter's type; a head \
                             writes its C type"
                        )));
                    };
                    is_constant |= constant;
                    if interface_type.is_thin_pointer() {
                        alias_pointer = Some(pointee_constant);
                    }
                    interface_type
                }
                _ => {
                    return Err(self.error(format!(
                    "unknown C type `{spelling}`; expected a supported standard spelling or `struct`"
                )));
                }
            }
        };
        let mut object_constant = is_constant;
        let mut pointee_constant = alias_pointer.unwrap_or(false);
        if self.peek_ident() == Some("const") {
            self.position += 1;
            object_constant = true;
        }
        let mut saw_pointer = alias_pointer.is_some();
        // `T&` is carried by a pointer to `T`. A reference to a pointer is
        // not supported.
        let mut reference = false;
        while self.peek() == Some(&Token::Star)
            || (self.peek() == Some(&Token::Amp) && !saw_pointer && !reference)
        {
            reference = self.peek() == Some(&Token::Amp);
            if saw_pointer && pointee_constant {
                return Err(self
                    .error("const qualification beyond the first pointer level is not supported"));
            }
            let base_constant = object_constant;
            object_constant = false;
            self.position += 1;
            interface_type = match interface_type {
                InterfaceType::Void if reference => {
                    return Err(self.error("a reference to `void` is not a type"));
                }
                InterfaceType::Void => InterfaceType::Void.ptr(),
                InterfaceType::Struct(_) | InterfaceType::Union(_) => interface_type.ptr(),
                ty if ty.is_object_pointer()
                    || crate::kernel::MachineIntegerType::from_program_type(
                        ty.to_kernel_type(),
                    )
                    .is_some()
                    || (!reference
                        && matches!(ty, InterfaceType::Float32 | InterfaceType::Float64)) =>
                {
                    ty.ptr()
                }
                _ => return Err(self.error("unsupported pointee in this declaration")),
            };
            if base_constant {
                pointee_constant = true;
            }
            if reference {
                break;
            }
            if self.peek_ident() == Some("const") {
                self.position += 1;
                object_constant = true;
            }
            saw_pointer = true;
        }
        if matches!(interface_type, InterfaceType::Union(_)) {
            return Err(
                self.error("a union value has no scalar representation; use a union pointer")
            );
        }
        Ok(ParsedType {
            interface_type,
            constant: object_constant,
            pointee_constant,
            reference,
        })
    }

    /// The class of the object a pointer of the declared type `parsed`
    /// designates (`design/effective-types.md`), as a C parameter of that
    /// type gets it, at every pointer depth. A bare `struct tag` designates
    /// nothing.
    fn declared_object_class(
        &self,
        parsed: &ParsedType,
    ) -> Option<crate::kernel::effective_type::CAccessClass> {
        syntax::declared_pointee_class(parsed.interface_type, &self.struct_layouts)
    }

    fn parse_click_type(&mut self) -> Result<(ClickType, Option<ParsedType>), ClickError> {
        if self.reading_instance {
            match self.tokens.get(self.position..self.position + 4) {
                Some(
                    [
                        Token::LBracket,
                        Token::Ident(tag),
                        Token::Ident(name),
                        Token::RBracket,
                    ],
                ) if tag == "rigid" || tag == "element" => {
                    self.position += 4;
                    if tag == "element" {
                        let mut ty = InterfaceType::Parameter(
                            crate::kernel::TypeParameterName::intern(name),
                        );
                        if self.peek() == Some(&Token::Star) {
                            self.position += 1;
                            ty = ty.ptr();
                        }
                        return Ok((ClickType::Program(ty), None));
                    }
                    return Ok((
                        ClickType::Algebraic(AlgebraicTypeApplication {
                            rigid: true,
                            name: name.clone(),
                            arguments: Vec::new(),
                        }),
                        None,
                    ));
                }
                Some(
                    [
                        Token::LParen,
                        Token::Ident(tag),
                        Token::RParen,
                        Token::Number(arity),
                    ],
                ) if tag == "tuple" => {
                    let name = tuples::type_name(*arity as usize);
                    self.position += 3;
                    self.tokens[self.position] = Token::Ident(name);
                }
                _ => {}
            }
        }
        // A tuple type, `(A, B)`, `(A,)` or `()` (`design/tuples.md`).
        if self.peek() == Some(&Token::LParen) {
            if self.algebraic_type_nesting >= MATCH_NESTING_LIMIT {
                return Err(self.error("tuple type nesting exceeds Click's supported depth"));
            }
            self.algebraic_type_nesting += 1;
            let components = self.parse_tuple_components(|parser| {
                parser.parse_click_type().map(|(component, _)| component)
            });
            self.algebraic_type_nesting -= 1;
            return Ok((crate::surface::tuples::click_type(components?), None));
        }
        if self.peek_ident() == Some("Prop") {
            self.position += 1;
            return Ok((ClickType::Proposition, None));
        }
        if self.peek_ident() == Some("fn") && self.peek_next() == Some(&Token::LParen) {
            if self.algebraic_type_nesting >= MATCH_NESTING_LIMIT {
                return Err(self
                    .error("specification function type nesting exceeds Click's supported depth"));
            }
            self.algebraic_type_nesting += 1;
            self.position += 2;
            let mut parameters = Vec::new();
            if self.peek() != Some(&Token::RParen) {
                loop {
                    parameters.push(self.parse_click_type()?.0);
                    if self.peek() != Some(&Token::Comma) {
                        break;
                    }
                    self.position += 1;
                }
            }
            self.expect(Token::RParen)?;
            self.expect(Token::Arrow)?;
            let (result, _) = self.parse_click_type()?;
            self.algebraic_type_nesting -= 1;
            return Ok((
                ClickType::Function {
                    parameters,
                    result: Box::new(result),
                },
                None,
            ));
        }
        if let Some(slice) = self.take_rust_slice_value_type()? {
            return Ok((ClickType::Program(slice), None));
        }
        if let Some(parsed) = self.parse_rust_click_type()? {
            return Ok((ClickType::Program(parsed.interface_type), Some(parsed)));
        }
        let Some(name) = self.peek_ident() else {
            return Err(self.error("expected Click type"));
        };
        // A C++ generic method's or resource's abstract type parameter.
        let interface_type = is_c_type_keyword(name)
            || (self.verifies_cpp() && self.rust_abstract_type_parameters.contains(name));
        if interface_type || self.at_cpp_record_type() {
            let parsed = self.parse_type()?;
            return Ok((ClickType::Program(parsed.interface_type), Some(parsed)));
        }
        if let Some(slice) = self.take_builtin_slice_type()? {
            return Ok((ClickType::Program(slice), None));
        }
        let Some(name) = self.peek_ident() else {
            return Err(self.error("expected Click type"));
        };
        if name == "Resource" {
            self.position += 1;
            return Ok((ClickType::Resource, None));
        }
        if name == "Integer" {
            self.position += 1;
            return Ok((ClickType::Integer, None));
        }
        if self.names.contains(NameKind::TypeParameter, name) {
            let name = name.to_string();
            if self.in_resource_definition || self.peek_next() == Some(&Token::Star) {
                return Ok((
                    ClickType::Program(self.parse_bound_program_type(&name)),
                    None,
                ));
            }
            self.position += 1;
            return Ok((ClickType::Parameter(name), None));
        }
        let application = self.parse_algebraic_type_application()?;
        Ok((ClickType::Algebraic(application), None))
    }

    /// The components of a tuple type, value or pattern from its `(`: a
    /// comma-separated list with an optional trailing comma, which a single
    /// component requires, as in Rust: `(a,)` is a tuple and `(a)` is `a`.
    /// Here the parenthesized form is always a tuple; callers that also
    /// read a parenthesized expression decide that before calling.
    fn parse_tuple_components<T>(
        &mut self,
        mut component: impl FnMut(&mut Self) -> Result<T, ClickError>,
    ) -> Result<Vec<T>, ClickError> {
        self.expect(Token::LParen)?;
        let mut components = Vec::new();
        let mut trailing_comma = false;
        while self.peek() != Some(&Token::RParen) {
            components.push(component(self)?);
            trailing_comma = self.peek() == Some(&Token::Comma);
            if trailing_comma {
                self.position += 1;
            } else if self.peek() != Some(&Token::RParen) {
                return Err(self.error("expected `,` or `)` in a tuple"));
            }
        }
        self.expect(Token::RParen)?;
        if components.len() == 1 && !trailing_comma {
            return Err(self.error(
                "a one-component tuple is written with a trailing comma, `(a,)`, as in Rust",
            ));
        }
        if components.len() > crate::surface::tuples::MAX_ARITY {
            return Err(self.error(format!(
                "a tuple has at most {} components",
                crate::surface::tuples::MAX_ARITY
            )));
        }
        Ok(components)
    }

    /// The arity of the tuple pattern at this `(`, read ahead without
    /// consuming it: its names up to the matching `)`.
    fn tuple_pattern_arity(&self) -> Result<usize, ClickError> {
        let mut arity = 0;
        let mut trailing_comma = false;
        for token in &self.tokens[self.position + 1..] {
            match token {
                Token::Ident(_) => {
                    arity += 1;
                    trailing_comma = false;
                }
                Token::Comma => trailing_comma = true,
                Token::RParen => break,
                _ => return Err(self.error("a tuple pattern binds names: `(a, b)`")),
            }
        }
        if arity == 1 && !trailing_comma {
            return Err(self.error(
                "a one-component tuple is written with a trailing comma, `(a,)`, as in Rust",
            ));
        }
        Ok(arity)
    }

    /// The built-in slice type spelled `Slice<T>`, a slice of the scalar or
    /// type parameter `T`, or `Str`, a string slice
    /// (`design/rust-slice-values.md`). Nothing is consumed otherwise.
    fn take_builtin_slice_type(&mut self) -> Result<Option<InterfaceType>, ClickError> {
        match self.peek_ident() {
            Some("Str") if !self.names.contains(NameKind::TypeParameter, "Str") => {
                self.position += 1;
                Ok(Some(InterfaceType::Str.ptr()))
            }
            Some("Slice")
                if self.peek_next() == Some(&Token::LessThan)
                    && !self.names.contains(NameKind::TypeParameter, "Slice") =>
            {
                self.position += 2;
                let (element, _) = self.parse_click_type()?;
                let slice =
                    crate::surface::generics::slice_of_element(&element).ok_or_else(|| {
                        self.error(format!(
                            "a slice's element type must be a scalar or a type parameter, not `{}`",
                            crate::surface::validation::describe_click_type(&element)
                        ))
                    })?;
                match self.peek() {
                    Some(Token::GreaterThan) => self.position += 1,
                    // `>>` closes this list and the one around it.
                    Some(Token::ShiftRight) => self.tokens[self.position] = Token::GreaterThan,
                    _ => return Err(self.error("expected `>` after the slice's element type")),
                }
                Ok(Some(slice))
            }
            _ => Ok(None),
        }
    }

    fn parse_click_type_parameters(&mut self) -> Result<(Vec<String>, TypeBounds), ClickError> {
        let mut bounds = TypeBounds::new();
        if self.peek() != Some(&Token::LessThan) {
            return Ok((Vec::new(), bounds));
        }
        self.position += 1;
        let mut parameters = Vec::new();
        loop {
            let parameter = self.expect_ident("type parameter")?;
            if self.peek() == Some(&Token::Colon) {
                self.position += 1;
                let mut required = TypeBound::new();
                loop {
                    let name = self.expect_ident("type parameter bound")?;
                    if !required.insert(name.clone()) {
                        return Err(
                            self.error(format!("duplicate bound `{name}` on `{parameter}`"))
                        );
                    }
                    if self.peek() != Some(&Token::Plus) {
                        break;
                    }
                    self.position += 1;
                }
                bounds.insert(parameter.clone(), required);
            }
            parameters.push(parameter);
            match self.peek() {
                Some(Token::Comma) => self.position += 1,
                Some(Token::GreaterThan) => {
                    self.position += 1;
                    break;
                }
                Some(token) => {
                    return Err(self.error(format!(
                        "expected `,` or `>` after type parameter, got {}",
                        token.describe()
                    )));
                }
                None => return Err(self.error("expected `>` after type parameters")),
            }
        }
        Ok((parameters, bounds))
    }

    fn scalar_struct_value_type(&self, struct_name: &str) -> Result<InterfaceType, ClickError> {
        let layout = self
            .struct_layouts
            .get(struct_name)
            .ok_or_else(|| self.error(format!("unknown struct declaration `{struct_name}`")))?;
        for field in layout.fields().values() {
            if field.union_name().is_some() {
                continue;
            }
            if let Some(nested_name) = field.struct_name()
                && field.array_element_width().is_some()
                && field.array_shape().is_some()
            {
                self.scalar_struct_value_type(nested_name)?;
                continue;
            }
            if matches!(field.interface_type(), InterfaceType::Struct(_))
                && field.array_element_width().is_none()
            {
                self.scalar_struct_value_type(
                    field
                        .struct_name()
                        .expect("embedded struct field has a struct name"),
                )?;
                continue;
            }
            if !matches!(
                field.interface_type(),
                InterfaceType::Int8 | InterfaceType::Int16
                        | InterfaceType::Int32
                        | InterfaceType::Char(_)
                        | InterfaceType::UInt8
                        | InterfaceType::UInt16
                        | InterfaceType::UInt32
                        | InterfaceType::Int64(_)
                        | InterfaceType::UInt64(_)
                        | InterfaceType::Float32
                        | InterfaceType::Float64
                        | InterfaceType::Array(..) | InterfaceType::Pointer(_)
                        // A generic Rust struct's field of a type parameter.
                        | InterfaceType::Parameter(_)
            ) {
                return Err(self.error(format!(
                    "struct-by-value currently supports modeled integer and floating-point fields, fixed scalar arrays, fixed-dimensional embedded-struct arrays, data-pointer fields, function-pointer fields, embedded struct fields, and named union fields; `struct {struct_name}` contains an unsupported field shape"
                )));
            }
        }
        Ok(InterfaceType::struct_type(struct_name))
    }

    fn parse_function_pointer_declarator(
        &mut self,
        return_type: ParsedType,
    ) -> Result<(String, InterfaceType), ClickError> {
        if return_type.interface_type.struct_name().is_some() {
            return Err(self.error(
                "function-pointer return values must use modeled scalars or struct pointers",
            ));
        }
        self.expect(Token::LParen)?;
        self.expect(Token::Star)?;
        let name = self.expect_ident("function-pointer parameter name")?;
        self.expect(Token::RParen)?;
        let interface_type = self.parse_function_pointer_signature_tail(return_type)?;
        Ok((name, interface_type))
    }

    /// A callable parameter type from a verified C source's typedef. A
    /// function-type alias requires a star, as in `unary *f`. A pointer-type
    /// alias stands alone, as in `unary_ptr f`. Other types consume nothing.
    fn parse_program_function_pointer_typedef(
        &mut self,
    ) -> Result<Option<InterfaceType>, ClickError> {
        let Some(name) = self.peek_ident() else {
            return Ok(None);
        };
        let Some(syntax::CHeadTypedef::Type { interface_type, .. }) = self.c_typedefs.get(name)
        else {
            return Ok(None);
        };
        let (callable, type_tokens) = match *interface_type {
            ty @ InterfaceType::Function(_) if self.peek_next() == Some(&Token::Star) => {
                (ty.ptr(), 2)
            }
            ty if ty.is_function_pointer() && matches!(self.peek_next(), Some(Token::Ident(_))) => {
                (ty, 1)
            }
            _ => return Ok(None),
        };
        self.check_head_typedef(name)?;
        self.position += type_tokens;
        Ok(Some(callable))
    }

    /// A parameter type that is a scalar array typedef name of the verified
    /// C source, `triple values`: its element type, length and element
    /// `const`. `None`, with nothing consumed, for any other type.
    fn parse_c_array_typedef(&mut self) -> Result<Option<(InterfaceType, u32, bool)>, ClickError> {
        let Some(name) = self.peek_ident() else {
            return Ok(None);
        };
        let Some(syntax::CHeadTypedef::Type {
            interface_type,
            constant,
            ..
        }) = self.c_typedefs.get(name)
        else {
            return Ok(None);
        };
        let Some((element, length)) = interface_type.array_parts() else {
            return Ok(None);
        };
        if !matches!(self.peek_next(), Some(Token::Ident(_))) {
            return Ok(None);
        }
        let array = (element, length, *constant);
        self.check_head_typedef(name)?;
        self.position += 1;
        Ok(Some(array))
    }

    /// A C++ `std::function<R(A...)>` parameter type, possibly `const` and
    /// taken by reference: the callable type of its signature. `None`, with
    /// nothing consumed, when the type is not one.
    fn parse_cpp_std_function_type(&mut self) -> Result<Option<InterfaceType>, ClickError> {
        if !self.verifies_cpp() {
            return Ok(None);
        }
        let start = self.position;
        if self.peek_ident() == Some("const") {
            self.position += 1;
        }
        if !(self.peek_ident() == Some("std")
            && self.peek_next() == Some(&Token::ColonColon)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(word)) if word == "function")
            && self.tokens.get(self.position + 3) == Some(&Token::LessThan))
        {
            self.position = start;
            return Ok(None);
        }
        self.position += 4;
        let return_type = self.parse_type()?;
        let callable = self.parse_function_pointer_signature_tail(return_type)?;
        self.expect(Token::GreaterThan)?;
        if self.peek() == Some(&Token::Amp) {
            self.position += 1;
        }
        Ok(Some(callable))
    }

    /// Parses the nameless C declarator used as a Click-native binder type:
    /// `callback: int32 (*)(int32, int32)`.
    fn parse_abstract_function_pointer_type(
        &mut self,
        return_type: ParsedType,
    ) -> Result<InterfaceType, ClickError> {
        if return_type.interface_type.struct_name().is_some() {
            return Err(self.error(
                "function-pointer return values must use modeled scalars or struct pointers",
            ));
        }
        self.expect(Token::LParen)?;
        self.expect(Token::Star)?;
        self.expect(Token::RParen)?;
        self.parse_function_pointer_signature_tail(return_type)
    }

    fn parse_function_pointer_signature_tail(
        &mut self,
        return_type: ParsedType,
    ) -> Result<InterfaceType, ClickError> {
        self.expect(Token::LParen)?;
        let mut parameters = Vec::new();
        if self.peek() != Some(&Token::RParen) {
            loop {
                let parsed_type = self.parse_type()?;
                if parsed_type.interface_type == InterfaceType::Void {
                    return Err(self.error("function-pointer parameters cannot have type `void`"));
                }
                if parsed_type.interface_type.struct_name().is_some() {
                    return Err(
                        self.error("function-pointer parameters cannot pass structs by value")
                    );
                }
                if matches!(self.peek(), Some(Token::Ident(_))) {
                    self.expect_ident("function-pointer parameter name")?;
                }
                let parameter = self.parse_parameter_type_suffix(parsed_type)?.ty;
                parameters.push(crate::languages::interface::CallbackParameter::new(
                    parameter.interface_type,
                    parameter.pointee_constant,
                ));
                match self.peek() {
                    Some(Token::Comma) => self.position += 1,
                    Some(Token::RParen) => break,
                    Some(token) => {
                        return Err(self.error(format!(
                            "expected `,` or `)` in function-pointer parameter list, got {token}"
                        )));
                    }
                    None => return Err(self.error(
                        "expected `,` or `)` in function-pointer parameter list, got end of input",
                    )),
                }
            }
        }
        self.expect(Token::RParen)?;
        if parameters.len() > 13 {
            return Err(self.error("function-pointer signatures support at most 13 parameters"));
        }
        let signature = crate::languages::interface::CallbackInterface::new(
            return_type.interface_type,
            parameters,
            return_type.pointee_constant,
        );
        if signature.kernel_signature() == crate::kernel::CallbackSignature::UNSPECIFIED {
            return Err(self.error("function-pointer signature uses an unsupported modeled type"));
        }
        Ok(signature.pointer_type())
    }

    fn parse_parameter_array_suffix(
        &mut self,
        name: String,
        parsed_type: ParsedType,
    ) -> Result<ParsedParameter, ClickError> {
        Ok(self
            .parse_parameter_type_suffix(parsed_type)?
            .with_name(name))
    }

    /// Parse parameter type and array adjustment before associating a name.
    fn parse_parameter_type_suffix(
        &mut self,
        mut ty: ParsedType,
    ) -> Result<ParsedParameterType, ClickError> {
        if ty.interface_type == InterfaceType::Void {
            return Err(self.error("parameters cannot have type `void`"));
        }
        if self.peek() != Some(&Token::LBracket) {
            if let Some(struct_name) = ty.interface_type.struct_name() {
                ty.interface_type = self.scalar_struct_value_type(struct_name)?;
            }
            return Ok(ParsedParameterType {
                ty,
                declared_bytes: None,
            });
        }
        let struct_array = ty.interface_type.struct_name().is_some();
        self.position += 1;
        let length = match self.peek() {
            Some(Token::Number(length)) => {
                let length = *length;
                self.position += 1;
                Some(length)
            }
            _ => None,
        };
        self.expect(Token::RBracket)?;
        if struct_array {
            ty.interface_type = ty.interface_type.ptr();
            ty.pointee_constant |= ty.constant;
            ty.constant = false;
            ty.reference = false;
            return Ok(ParsedParameterType {
                ty,
                declared_bytes: None,
            });
        }
        self.array_parameter_type(ty, length)
    }

    /// A scalar array parameter, `int values[3]`, which C passes as a
    /// pointer to its first element; `length`, when written, bounds the
    /// bytes the head declares.
    fn array_parameter_type(
        &self,
        parsed_type: ParsedType,
        length: Option<u32>,
    ) -> Result<ParsedParameterType, ClickError> {
        let element = parsed_type.interface_type;
        if parsed_type.pointee_constant && element.is_pointer() {
            return Err(self.error(
                "const qualification beyond the first pointer level in an array parameter is not supported",
            ));
        }
        if !element.is_object_pointer()
            && crate::kernel::MachineIntegerType::from_program_type(element.to_kernel_type())
                .is_none()
        {
            return Err(self.error("only scalar array parameters are supported"));
        }
        let pointer_type = element.ptr();
        let element_width = element.abi_size_bytes();
        let declared_bytes = length.and_then(|length| length.checked_mul(element_width));
        Ok(ParsedParameterType {
            ty: ParsedType {
                interface_type: pointer_type,
                constant: false,
                pointee_constant: parsed_type.constant,
                reference: false,
            },
            declared_bytes,
        })
    }

    /// A field after `.` or `->`: an identifier, or in a Rust sidecar a tuple
    /// field's position, `self.0`, which names the field the importer calls
    /// `_0`.
    fn expect_field_name(&mut self) -> Result<String, ClickError> {
        if self.verifies_rust()
            && self.position > 0
            && self.tokens.get(self.position - 1) == Some(&Token::Arrow)
        {
            return Err(
                self.error("a Rust reference field is written `p.f`; replace `p->f` with `p.f`")
            );
        }
        if self.verifies_rust()
            && let Some(Token::Number(position)) = self.peek()
        {
            let name = format!("_{position}");
            self.position += 1;
            return Ok(name);
        }
        self.expect_ident("field name")
    }

    /// A clause's optional `name:` prefix, as `ensures` takes.
    fn parse_clause_label(&mut self, what: &str) -> Result<Option<String>, ClickError> {
        if matches!(self.peek(), Some(Token::Ident(_))) && self.peek_next() == Some(&Token::Colon) {
            let name = self.expect_ident(what)?;
            self.expect(Token::Colon)?;
            return Ok(Some(name));
        }
        Ok(None)
    }

    fn parse_requirement(&mut self) -> Result<Requirement, ClickError> {
        self.expect_ident_spelling("requires")?;
        // A proof cites a precondition by its proposition and nothing names
        // one, so a label here would be read by nothing.
        if matches!(self.peek(), Some(Token::Ident(_))) && self.peek_next() == Some(&Token::Colon) {
            return Err(self.error(
                "a `requires` clause takes no label; a proof cites a precondition by its proposition",
            ));
        }
        let requirement = match (self.peek_ident(), self.peek_next()) {
            (Some("viewable"), Some(Token::LParen)) => self.parse_loadable_requirement()?,
            _ => {
                let proposition = self.parse_proposition()?;
                self.expect(Token::Semicolon)?;
                Requirement::Proposition(proposition)
            }
        };
        if !matches!(requirement, Requirement::Proposition(_)) {
            self.expect(Token::Semicolon)?;
        }
        Ok(requirement)
    }

    fn parse_loadable_requirement(&mut self) -> Result<Requirement, ClickError> {
        match self.parse_viewable_proposition()? {
            SyntaxProposition::Loadable { segment } => Ok(Requirement::LoadableSegment { segment }),
            proposition => {
                self.expect(Token::Semicolon)?;
                Ok(Requirement::Proposition(proposition))
            }
        }
    }

    /// `is_a<T>(p)`: the object `p` points to is a `T`, a struct type or a
    /// pointer to one. Its class is the one a `T*` parameter gives its
    /// argument, so it names the same type evidence.
    fn parse_is_a_proposition(&mut self) -> Result<SyntaxProposition, ClickError> {
        self.position += 2;
        let parsed = self.parse_type()?;
        self.expect(Token::GreaterThan)?;
        if !matches!(
            parsed.interface_type,
            InterfaceType::Struct(_) | InterfaceType::Pointer(interned!(InterfaceType::Struct(_)))
        ) {
            return Err(self.error(
                "`is_a<T>(p)` names a struct type `struct S` or a pointer to one, `struct S*`",
            ));
        }
        let class =
            syntax::declared_pointee_class(parsed.interface_type.ptr(), &self.struct_layouts)
                .ok_or_else(|| self.error("`is_a<T>(p)` has no object class for this type"))?;
        self.expect(Token::LParen)?;
        let pointer = self.parse_contract_expression()?;
        self.expect(Token::RParen)?;
        Ok(SyntaxProposition::IsA { class, pointer })
    }

    fn parse_viewable_proposition(&mut self) -> Result<SyntaxProposition, ClickError> {
        let saved = self.position;
        self.expect_ident_spelling("viewable")?;
        self.expect(Token::LParen)?;
        if let Ok(resource) = self.parse_resource_subject()
            && self.peek() == Some(&Token::RParen)
        {
            self.position += 1;
            return Ok(SyntaxProposition::ResourceViewable { resource });
        }
        self.position = saved;
        Ok(SyntaxProposition::Loadable {
            segment: self.parse_loadable_segment()?,
        })
    }

    fn parse_resource_subject_pair(
        &mut self,
        relation: &str,
    ) -> Result<(ResourceSubject, ResourceSubject), ClickError> {
        self.expect_ident_spelling(relation)?;
        self.expect(Token::LParen)?;
        let left = self.parse_resource_subject()?;
        self.expect(Token::Comma)?;
        let right = self.parse_resource_subject()?;
        self.expect(Token::RParen)?;
        Ok((left, right))
    }

    fn parse_resource_subject(&mut self) -> Result<ResourceSubject, ClickError> {
        self.parse_resource_subject_in_state(false)
    }

    fn parse_resource_subject_in_state(
        &mut self,
        at_function_entry: bool,
    ) -> Result<ResourceSubject, ClickError> {
        let mut left = self.parse_resource_subject_atom(at_function_entry)?;
        let mut operands = 1;
        while self.peek() == Some(&Token::Star) {
            self.check_expression_chain_limit(operands)?;
            operands += 1;
            self.position += 1;
            left = ResourceSubject::Star(
                Box::new(left),
                Box::new(self.parse_resource_subject_atom(at_function_entry)?),
            );
        }
        Ok(left)
    }

    fn empty_resource_token_len(&self, position: usize) -> Option<usize> {
        let mut start = position;
        if self.tokens.get(start) == Some(&Token::Ident("click".into()))
            && self.tokens.get(start + 1) == Some(&Token::ColonColon)
        {
            start += 2;
        }
        (self.tokens.get(start) == Some(&Token::Ident("separation".into()))
            && self.tokens.get(start + 1) == Some(&Token::ColonColon)
            && self.tokens.get(start + 2) == Some(&Token::Ident("emp".into())))
        .then_some(start + 3 - position)
    }

    fn parse_resource_subject_atom(
        &mut self,
        at_function_entry: bool,
    ) -> Result<ResourceSubject, ClickError> {
        if self.peek() == Some(&Token::LParen) {
            self.position += 1;
            let resource = self.parse_resource_subject_in_state(at_function_entry)?;
            self.expect(Token::RParen)?;
            return Ok(resource);
        }
        if self.starts_shadowed() {
            let (depth, name) = self.parse_shadowed()?;
            return Ok(ResourceSubject::Shadowed { depth, name });
        }
        if let Some(length) = self.empty_resource_token_len(self.position) {
            self.position += length;
            return Ok(ResourceSubject::Emp);
        }
        if let Some((receiver, width)) = self.object_resource_selector() {
            let name = object_model::object_resource_spelling(receiver);
            if let Some(identity) = self
                .names
                .resource_bindings
                .get(&name)
                .and_then(|(identity, _)| identity.instance())
            {
                self.position += width;
                return Ok(ResourceSubject::Instance {
                    name,
                    identity,
                    at: None,
                });
            }
        }
        if let Some(name) = self.peek_ident()
            && self.peek_next() != Some(&Token::LParen)
            && let Some(identity) = self
                .names
                .resource_bindings
                .get(name)
                .and_then(|(identity, _)| identity.instance())
        {
            let subject = ResourceSubject::Instance {
                name: name.to_string(),
                identity,
                at: None,
            };
            self.position += 1;
            return Ok(subject);
        }
        if self.peek_ident() == Some("at") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let selector = self.parse_program_point_selector()?;
            self.expect(Token::Comma)?;
            let at_function_entry = matches!(
                selector,
                ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                })
            );
            self.at_depth += 1;
            let resource = self.parse_resource_subject_in_state(at_function_entry);
            self.at_depth -= 1;
            let resource = resource?;
            self.expect(Token::RParen)?;
            let mut names = BTreeSet::new();
            collect_current_resource_subject_variables(&resource, &mut names);
            self.refuse_result_in_program_point(Some(&selector), names.contains("result"))?;
            return Ok(ResourceSubject::At {
                selector,
                resource: Box::new(resource),
            });
        }
        if let Some(name) = self.peek_ident()
            && let Some(index) = self.resource_parameters.get(name).copied()
        {
            let name = name.to_string();
            self.position += 1;
            return Ok(ResourceSubject::Parameter { name, index });
        }
        if self.peek_ident() == Some("memory") && self.peek_next() == Some(&Token::LParen) {
            self.position += 1;
            self.expect(Token::LParen)?;
            if self.peek() == Some(&Token::LBrace) {
                let span = self.parse_field_span()?;
                self.expect(Token::RParen)?;
                return Ok(ResourceSubject::Memory(span));
            }
            // `memory(R.parameter(name))` denotes the call's whole parameter object.
            if self.looks_like_region_result() {
                let saved = self.position;
                if let Ok(SyntaxTerm::RegionParameter { region, name }) =
                    self.parse_contract_primary()
                    && self.peek() == Some(&Token::RParen)
                {
                    self.position += 1;
                    return Ok(ResourceSubject::ParameterObject { region, name });
                }
                self.position = saved;
            }
            if matches!(self.peek_ident(), Some("at" | "old"))
                && self.peek_next() == Some(&Token::LParen)
            {
                let subject = self.parse_saved_memory_subject()?;
                self.expect(Token::RParen)?;
                return Ok(subject);
            }
            let start = self.position;
            let subject = match self.parse_current_contract_segment() {
                Ok(segment) => ResourceSubject::Memory(segment),
                Err(error) => {
                    self.position = start;
                    match self.parse_contract_primary() {
                        Ok(base)
                            if Self::is_recorded_pointer_source(&base)
                                || (self.peek() == Some(&Token::LBracket)
                                    && self.contract_bracket_is_range()) =>
                        {
                            let saved = self.parse_saved_memory_range(base)?;
                            match &saved {
                                ResourceSubject::SavedMemory { base, start, end }
                                    if Self::is_recorded_pointer_source(base)
                                        || contract_expression_as_program_expression(base)
                                            .is_none()
                                        || contract_expression_as_program_expression(start)
                                            .is_none()
                                        || end.as_ref().is_some_and(|end| {
                                            contract_expression_as_program_expression(end).is_none()
                                        }) =>
                                {
                                    saved
                                }
                                _ => return Err(error),
                            }
                        }
                        _ => {
                            self.position = start;
                            // A pointer can be current even when its subscript
                            // is a proof expression such as `old(i)`.
                            match self.parse_contract_postfix() {
                                Ok(SyntaxTerm::Index(base, index))
                                    if contract_expression_as_program_expression(&index)
                                        .is_none() =>
                                {
                                    ResourceSubject::SavedMemory {
                                        base: *base,
                                        start: *index,
                                        end: None,
                                    }
                                }
                                _ => return Err(error),
                            }
                        }
                    }
                }
            };
            self.expect(Token::RParen)?;
            return Ok(subject);
        }

        let saved = self.position;
        if let Ok(region) = self.parse_code_region_ref()
            && self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("footprint".into()))
        {
            self.position += 2;
            return Ok(ResourceSubject::Footprint(region));
        }
        self.position = saved;
        if self.peek_ident() == Some("authority") && self.peek_next() == Some(&Token::LParen) {
            // The contract clause's parser: `authority(R(anchor, _, ...))`.
            return match self.parse_declared_resource_call_with_access(ResourceAccessMode::Own)? {
                ResourceClause::Declared {
                    mut resource_type_arguments,
                    ..
                } if resource_type_arguments.len() == 1 => Ok(ResourceSubject::Authority(
                    Box::new(resource_type_arguments.remove(0)),
                )),
                _ => Err(self.error("authority expects one declared resource type")),
            };
        }
        let name = self.expect_reference_name("resource subject name")?;
        let values = self.parse_call_argument_list()?;
        let arguments = self.observe_integer_arguments(&name, Box::default(), values)?;
        let whole_iterated = self.peek() == Some(&Token::LBracket);
        if whole_iterated {
            self.position += 1;
            self.expect(Token::DotDot)?;
            self.expect(Token::RBracket)?;
        }
        let hidden_record_call = !whole_iterated && self.is_hidden_record(&name);
        let call = SyntaxTerm::Call { name, arguments };
        if hidden_record_call {
            let targets = if at_function_entry {
                &self.entry_resource_targets
            } else {
                &self.names.resource_targets
            };
            let target = targets.select(&call).map_err(|()| {
                self.error(format!(
                    "resource selector `{}` is ambiguous; use an instance name",
                    crate::surface::diagnostics::describe_contract_expression(&call)
                ))
            })?;
            if let Some(ResourceClause::Named { binding, .. }) = target {
                return Ok(ResourceSubject::Instance {
                    name: crate::surface::diagnostics::describe_contract_expression(&call),
                    identity: binding.instance()?,
                    at: None,
                });
            }
        }
        let SyntaxTerm::Call { name, arguments } = call else {
            unreachable!();
        };
        Ok(ResourceSubject::Declared {
            kind: ResourceKind::Token,
            name,
            arguments: arguments.values,
            parameter_types: Vec::new(),
            whole_iterated,
        })
    }

    fn parse_saved_memory_subject(&mut self) -> Result<ResourceSubject, ClickError> {
        let base = self.parse_contract_primary()?;
        self.parse_saved_memory_range(base)
    }

    fn parse_saved_memory_range(
        &mut self,
        base: SyntaxTerm,
    ) -> Result<ResourceSubject, ClickError> {
        self.expect(Token::LBracket)?;
        let start = self.parse_contract_expression()?;
        let end = if self.peek() == Some(&Token::DotDot) {
            self.position += 1;
            Some(self.parse_contract_expression()?)
        } else {
            None
        };
        self.expect(Token::RBracket)?;
        Ok(ResourceSubject::SavedMemory { base, start, end })
    }

    fn parse_resource_target(
        &mut self,
        access: ResourceAccessMode,
    ) -> Result<ResourceClause, ClickError> {
        if self.peek_ident() == Some("uninitialized") && self.peek_next() == Some(&Token::LParen) {
            return self.parse_uninitialized_memory_target(access);
        }
        if matches!(
            self.peek(),
            Some(Token::Ident(_) | Token::RustSharedReferenceLoan(_))
        ) && self.peek_ident() != Some("object")
            && self.peek_next() == Some(&Token::LParen)
        {
            return self.parse_declared_resource_call_with_access(access);
        }
        let segments = self.parse_current_contract_segments_inner(true)?;
        if segments.len() > 1 {
            return Ok(ResourceClause::MemoryAggregate { access, segments });
        }
        let segment = segments
            .into_iter()
            .next()
            .expect("resource target parser returns at least one segment");
        Ok(match access {
            ResourceAccessMode::Own => ResourceClause::OwnMemory(segment),
            ResourceAccessMode::View => ResourceClause::ViewMemory(segment),
        })
    }

    /// `uninitialized(p[a..b])`: memory held with no claim that its bytes
    /// are initialized. A raw view authorizes a snapshot, never a load.
    fn parse_uninitialized_memory_target(
        &mut self,
        access: ResourceAccessMode,
    ) -> Result<ResourceClause, ClickError> {
        if !self.uninitialized_memory_allowed {
            return Err(self.error(
                "`uninitialized(p[a..b])` is accepted only in a function contract's `views`, `owns`, `consumes`, or `produces` clause",
            ));
        }
        self.position += 2;
        self.uninitialized_memory_allowed = false;
        let segments = self.parse_current_contract_segments_inner(true);
        self.uninitialized_memory_allowed = true;
        let segments = segments?
            .into_iter()
            .map(ContractSegment::into_uninitialized)
            .collect::<Vec<_>>();
        self.expect(Token::RParen)?;
        if segments.len() > 1 {
            return Ok(ResourceClause::MemoryAggregate { access, segments });
        }
        let segment = segments
            .into_iter()
            .next()
            .expect("resource target parser returns at least one segment");
        Ok(match access {
            ResourceAccessMode::View => ResourceClause::ViewMemory(segment),
            ResourceAccessMode::Own => ResourceClause::OwnMemory(segment),
        })
    }

    fn parse_named_call_step(
        &mut self,
        output: Option<CallOutputPattern>,
    ) -> Result<ProofTactic, ClickError> {
        let call = self.parse_call_binder_transport(output, false)?;
        if call.is_named_contract()
            && call.binders.is_empty()
            && call.produced.is_empty()
            && call.type_arguments.is_empty()
            && call.value_arguments.is_empty()
            && call.result.is_none()
        {
            return Ok(ProofTactic::StepContract(call.callee.into()));
        }
        Ok(ProofTactic::StepCall(call))
    }

    fn parse_step_callee(
        &mut self,
    ) -> Result<(String, Option<String>, Option<CodeRegionRef>), ClickError> {
        let source_binding = if matches!(self.peek_ident(), Some("call" | "statement"))
            && self.peek_next() == Some(&Token::LParen)
        {
            let region = self.parse_code_region_ref()?;
            if !matches!(
                &region,
                CodeRegionRef::Path(steps)
                    if matches!(steps.last(), Some(SourcePathStep::Binding { .. }))
            ) {
                return Err(self.error("`step` needs a callee or a reference binding"));
            }
            Some(region)
        } else {
            None
        };
        let mut callee = if let Some(region) = &source_binding {
            super::diagnostics::describe_code_region_ref(region)
        } else {
            self.expect_ident("call step callee")?
        };
        let mut source_callee = None;
        if source_binding.is_none() && self.verifies_rust() {
            (callee, source_callee) = self.rust_step_callee(callee)?;
        } else {
            while self.peek() == Some(&Token::ColonColon) {
                self.position += 1;
                callee.push_str("::");
                callee.push_str(&self.expect_ident("called function")?);
                if !self.verifies_cpp() {
                    break;
                }
            }
        }
        if self.verifies_cpp() && source_binding.is_none() {
            source_callee = crate::languages::source_display_name(&callee);
        }
        Ok((callee, source_callee, source_binding))
    }

    /// Parse a selected call with an optional input map, or a user tactic
    /// application. The surrounding `let` pattern introduces outputs.
    fn parse_call_binder_transport(
        &mut self,
        output: Option<CallOutputPattern>,
        tactic: bool,
    ) -> Result<CallBinderTransport, ClickError> {
        let (callee, source_callee, source_binding) = if tactic {
            (self.expect_ident("tactic name")?, None, None)
        } else {
            self.parse_grouped_argument(Self::parse_step_callee)?
        };
        let binding_contract = if let Some(CodeRegionRef::Path(steps)) = &source_binding {
            let function = self
                .reference_binding_function
                .as_ref()
                .ok_or_else(|| self.error("a reference binding needs a function proof"))?;
            if !self.reference_binding_layouts.contains_key(function) {
                let imported = self
                    .reference_binding_functions
                    .get(function)
                    .ok_or_else(|| {
                        self.error("a reference binding needs an imported function body")
                    })?;
                let layout = super::lowering::SourceExecutionLayout::for_function(imported)?;
                self.reference_binding_layouts
                    .insert(function.clone(), layout);
            }
            Some(
                self.reference_binding_layouts[function]
                    .reference_binding_target(steps)
                    .map_err(|message| self.error(message))?
                    .clone(),
            )
        } else {
            None
        };
        let callee_spelling = source_callee.as_deref().unwrap_or(&callee);
        let form = if tactic { "name(...)" } else { "step(...)" };
        // Select the declared named contract when present. Otherwise the name
        // must match the call at the frontier, which supplies the arguments.
        let named_contract = !tactic
            && source_binding.is_none()
            && self.contract_resource_binders.contains_key(&callee);
        let named_function = !tactic && !named_contract;
        if !tactic && self.peek() == Some(&Token::LParen) {
            let followed_by_map = self.matching_parentheses[self.position]
                .is_some_and(|close| self.tokens.get(close + 1) == Some(&Token::Comma));
            return Err(self.error(if followed_by_map {
                format!(
                    "`step({callee_spelling}(...), {{ ... }})` is retired: write `step({callee_spelling}, {{ ... }})`; the call's arguments come from the call at the frontier"
                )
            } else {
                format!(
                    "`step({callee_spelling}(...))` is retired; select a named contract with `step({callee_spelling})`, or `step({callee_spelling}, {{ handle: instance }})` when its body declares resource handles"
                )
            }));
        }
        let mut arguments = Vec::new();
        let mut has_map = !tactic && self.peek() == Some(&Token::Comma);
        if tactic {
            self.expect(Token::LParen)?;
            while self.peek() != Some(&Token::RParen) {
                if self.peek() == Some(&Token::LBrace) {
                    has_map = true;
                    break;
                }
                arguments.push(self.parse_contract_expression()?);
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
        } else if has_map {
            self.position += 1;
        }
        let mut declared = if let Some(binding) = &binding_contract {
            self.reference_binding_binders.get(binding)
        } else if named_contract {
            self.contract_resource_binders.get(&callee)
        } else {
            self.callee_resource_binders.get(&callee)
        }
        .cloned()
        .unwrap_or_default();
        if has_map && binding_contract.is_none() && !named_contract && declared.is_empty() {
            declared = self.library_callee_value_parameters(&callee)?;
        }
        if has_map {
            self.expect(Token::LBrace)?;
        }
        let mut binders: Vec<CallBinderBinding> = Vec::new();
        let mut bound = BTreeSet::new();
        let mut instances = BTreeSet::new();
        let mut type_arguments = Vec::new();
        let mut value_arguments = Vec::new();
        while has_map && self.peek() != Some(&Token::RBrace) {
            let binder = self.expect_resource_binder("callee resource binder")?;
            self.expect(Token::Colon)?;
            if let Some(declaration) = declared.get(&binder)
                && declaration.kind == CalleeResourceBinderKind::Value
            {
                if !bound.insert(binder.clone()) {
                    return Err(self.error(format!("duplicate binder `{binder}` in the call map")));
                }
                // A `let` value parameter takes a value.
                let argument = self.parse_contract_expression()?;
                value_arguments.push((binder, argument));
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
                continue;
            }
            if let Some(declaration) = declared.get(&binder)
                && declaration.kind == CalleeResourceBinderKind::Type
            {
                if !bound.insert(binder.clone()) {
                    return Err(self.error(format!("duplicate binder `{binder}` in the call map")));
                }
                type_arguments.push((
                    binder.clone(),
                    declaration.identity.variable(),
                    self.parse_declared_resource_call()?,
                ));
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
                continue;
            }
            let instance = self.expect_resource_path()?;
            crate::instrumentation::record_deterministic_work(1);
            let Some(declaration) = declared.get(&binder) else {
                return Err(self.error(format!(
                    "`{callee_spelling}` declares no resource instance binder `{binder}`"
                )));
            };
            if declaration.kind == CalleeResourceBinderKind::Produced {
                return Err(self.error(format!(
                    "`{callee_spelling}` produces `{binder}`; introduce it with `let {{ {binder}: name }} = {form}`"
                )));
            }
            if !bound.insert(binder.clone()) {
                return Err(self.error(format!("duplicate binder `{binder}` in the call map")));
            }
            let (root, path) = instance.split_once('.').unwrap_or((&instance, ""));
            let Some((identity, root_family)) = self.names.resource_bindings.get(root).cloned()
            else {
                return Err(self.unknown_instance(root, "resource instance"));
            };
            let slots = path
                .split('.')
                .filter(|slot| !slot.is_empty())
                .map(str::to_owned)
                .collect::<Vec<_>>();
            let family = self.resource_path_family(&root_family, &slots);
            if let Some(expected) = &declaration.family
                && let Some(family) = family
                && family != expected
                && !(expected == "mutex_use" && family == "mutex_live")
                && !self.child_slot_identities.contains(&identity)
            {
                return Err(self.error(format!(
                    "binder `{binder}` expects resource `{expected}`, but `{instance}` is `{family}`"
                )));
            }
            if !instances.insert((identity, path.to_owned())) {
                return Err(self.error(format!(
                    "resource instance `{instance}` cannot supply two binders of `{callee_spelling}`"
                )));
            }
            binders.push(CallBinderBinding {
                binder,
                binder_identity: declaration.identity,
                instance,
                identity,
                family: None,
            });
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        if has_map {
            self.expect(Token::RBrace)?;
        }
        if tactic {
            self.expect(Token::RParen)?;
            if self.peek() == Some(&Token::LBrace)
                && !matches!(self.peek_next(), Some(Token::Ident(name)) if name == "requires")
                && self.peek_next() != Some(&Token::RBrace)
            {
                return Err(self.error(format!(
                    "the binder map is the last argument of a tactic application: write `{callee_spelling}(..., {{ binder: instance }})`"
                )));
            }
        }
        self.instantiate_transfer_types(&mut declared, &binders)?;
        // Omitted memory selections use the ordinary address-based rule.
        // An optional declaration participates only when explicitly named.
        let output_keys: BTreeSet<_> = match &output {
            Some(CallOutputPattern::Named(names)) => names.iter().map(|(key, _)| key).collect(),
            _ => BTreeSet::new(),
        };
        declared.retain(|name, entry| {
            let implicit_memory = matches!(&entry.resource,
                Some(ResourceClause::Named { resource, .. }) if matches!(resource.as_ref(), ResourceClause::OwnMemory(_)));
            let optional = entry.transfer.as_ref().is_some_and(|t| t.optional);
            (!implicit_memory && !optional) || bound.contains(name) || output_keys.contains(name)
        });
        // An unbound named-contract step uses the ordinary contract checker,
        // which can give a combined input-map and output-pattern hint.
        let plain_contract_step = named_contract && output.is_none() && bound.is_empty();
        // Direct named steps and tactic calls with no input entries use
        // the same unique-instance binding as a bare step.
        let infer_inputs =
            (tactic || named_function) && binding_contract.is_none() && bound.is_empty();
        if !plain_contract_step
            && let Some((missing, _)) = declared.iter().find(|(name, entry)| {
                (entry.kind == CalleeResourceBinderKind::Type
                    || entry.kind == CalleeResourceBinderKind::Supplied && !infer_inputs)
                    && !bound.contains(*name)
            })
        {
            return Err(self.error(format!(
                "call map omits `{callee_spelling}` binder `{missing}`"
            )));
        }
        let produced_declarations = declared
            .iter()
            .filter(|(_, entry)| entry.kind == CalleeResourceBinderKind::Produced);
        let produced_declarations = produced_declarations.collect::<Vec<_>>();
        let mut result = None;
        let mut produced = Vec::new();
        match (output, produced_declarations.as_slice()) {
            (None, []) => {}
            (None, _) if plain_contract_step => {}
            (None, _) => {
                let names = produced_declarations
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(self.error(format!(
                    "`{callee_spelling}` produces named resource instance(s) `{names}`; bind them with `let {{ ... }} = {form}`"
                )));
            }
            (Some(CallOutputPattern::Single(_)), _) if tactic => {
                return Err(self.error(format!(
                    "user-defined tactic outputs require named bindings: write `let {{ binder: name }} = {callee_spelling}(...)`"
                )));
            }
            (Some(CallOutputPattern::Single(_)), _) => {
                return Err(self.error(
                    "step outputs require named bindings: write `let { result: name } = step(...)` for a C value, or `let { binder: name } = step(...)` for a produced resource"
                ));
            }
            (Some(CallOutputPattern::Named(bindings)), _) => {
                let mut bound = BTreeSet::new();
                let mut names = BTreeSet::new();
                for (binder, name) in bindings {
                    if !bound.insert(binder.clone()) {
                        return Err(self.error(format!(
                            "duplicate output key `{binder}` in the call output pattern"
                        )));
                    }
                    if !names.insert(name.clone()) {
                        return Err(self.error(format!(
                            "call output pattern introduces name `{name}` twice"
                        )));
                    }
                    if binder == "result" && !tactic {
                        if declared
                            .get("result")
                            .is_some_and(|entry| entry.kind == CalleeResourceBinderKind::Produced)
                        {
                            return Err(self.error("`result` is reserved for the C value in a step output pattern; rename the produced resource binder"));
                        }
                        if self.names.contains_any(NameKind::INTEGERS, &name) {
                            return Err(self
                                .error(format!("call result name `{name}` is already in scope")));
                        }
                        self.bind_proof_name(&name, false)?;
                        result = Some(name);
                        continue;
                    }
                    let Some((_, declaration)) = produced_declarations
                        .iter()
                        .find(|(declared, _)| *declared == &binder)
                    else {
                        return Err(self.error(format!(
                            "`{callee_spelling}` does not produce named resource `{binder}`"
                        )));
                    };
                    // A step that names its function takes the call's
                    // arguments from the frontier. A produced clause over
                    // the callee's parameters has the values that call took
                    // as its resource arguments, which the held instance
                    // records, so its target names it by binder only. A
                    // clause with no parameters, such as a lock's state, is
                    // the caller's own.
                    let call_arguments = (!named_function
                        || declaration.parameter_names.is_empty())
                    .then_some(arguments.as_slice());
                    produced.push(self.bind_produced_call_instance(
                        &name,
                        &binder,
                        declaration,
                        call_arguments,
                    )?);
                }
                if bound.len() != produced_declarations.len() + usize::from(result.is_some()) {
                    let missing = produced_declarations
                        .iter()
                        .filter(|(name, _)| !bound.contains(*name))
                        .map(|(name, _)| name.as_str())
                        .collect::<Vec<_>>()
                        .join(", ");
                    return Err(self.error(format!(
                        "call output pattern omits produced resource binder(s) `{missing}`"
                    )));
                }
            }
        }
        Ok(CallBinderTransport {
            callee,
            source_callee,
            source_binding,
            named_contract,
            // A named function's arguments are the frontier call's.
            frontier: named_function,
            arguments,
            binders,
            produced,
            type_arguments,
            value_arguments,
            result,
        })
    }

    fn bind_produced_call_instance(
        &mut self,
        name: &str,
        produced: &str,
        declaration: &CalleeResourceBinder,
        arguments: Option<&[SyntaxTerm]>,
    ) -> Result<CallBinderBinding, ClickError> {
        if self.names.contains_any(NameKind::VALUES, name) {
            return Err(self.error("produced instance conflicts with a C or pure binding"));
        }
        self.bind_proof_name(name, true)?;
        let family = declaration.family.as_ref().ok_or_else(|| {
            self.error("produced resource assertion parameter has not been instantiated")
        })?;
        let resource = declaration.resource.as_ref().ok_or_else(|| {
            self.error("produced resource assertion parameter has no instantiated target")
        })?;
        if declaration.identity.authority().is_some()
            && self.names.resource_bindings.contains_key(name)
        {
            return Err(self.error(format!(
                "produced authority requires a fresh name; `{name}` is already bound"
            )));
        }
        let identity = match self.names.resource_bindings.get(name) {
            Some((identity, family)) => {
                if Some(family) != declaration.family.as_ref()
                    && !self.child_slot_identities.contains(identity)
                {
                    return Err(self.error("produced instance changes the named resource family"));
                }
                *identity
            }
            None if declaration.identity.authority().is_some() => {
                crate::kernel::ResourceBinder::Authority(self.resource_ids.authority())
            }
            None => self.fresh_resource_identity(declaration.family.as_deref()),
        };
        self.names
            .bind_instance(name.to_string(), (identity, family.clone()));
        let target = match arguments {
            Some(arguments) => {
                let substitutions = declaration
                    .parameter_names
                    .iter()
                    .zip(arguments.iter())
                    .map(|(parameter, argument)| (parameter.clone(), argument.clone()))
                    .collect::<BTreeMap<_, _>>();
                substitute_resource_clause_bindings(resource, &substitutions.into())
                    .map_err(|message| self.error(message))?
            }
            None => resource.clone(),
        };
        let ResourceClause::Named {
            binding,
            mut resource,
        } = target
        else {
            return Err(self.error(format!(
                "produced resource binder `{produced}` has no named resource target"
            )));
        };
        // The callee's parameter names mean nothing at the caller: a target
        // whose arguments came from the call carries none.
        let from_call = arguments.is_none();
        if from_call && let ResourceClause::Declared { arguments, .. } = resource.as_mut() {
            arguments.clear();
        }
        self.names.set_instance_target(
            name.to_string(),
            ResourceClause::Named {
                binding: ResourceInstanceBinding {
                    unnamed: false,
                    name: name.to_string(),
                    identity,
                    children: binding.children,
                    schema: binding.schema,
                    fields: binding.fields,
                    fold_fields: None,
                    child_bindings: binding.child_bindings,
                    from_call,
                },
                resource,
            },
        );
        Ok(CallBinderBinding {
            binder: produced.to_string(),
            binder_identity: declaration.identity,
            instance: name.to_string(),
            identity,
            family: Some(family.clone()),
        })
    }

    /// The value parameters of the C library function `callee`, such as
    /// `strlen`'s `n`, for a call map in a program's sidecar. The library's
    /// declarations are parsed apart from the sidecar, so its parameters are
    /// not in the sidecar's registry. A library module itself never asks:
    /// the library is not loaded while it is being parsed.
    fn library_callee_value_parameters(
        &self,
        callee: &str,
    ) -> Result<BTreeMap<String, CalleeResourceBinder>, ClickError> {
        if self.library_module
            || crate::languages::c::syntax::library_contract_module_named(callee).is_none()
        {
            return Ok(BTreeMap::new());
        }
        crate::instrumentation::record_deterministic_work(1);
        Ok(
            super::validation::library_program_function_value_parameters(callee)?
                .into_iter()
                .map(|name| (name, Self::value_parameter_callee_binder()))
                .collect(),
        )
    }

    /// A callee's value parameter, `let n: uint64;`, as its callers' call maps
    /// name it: the map gives its value.
    fn value_parameter_callee_binder() -> CalleeResourceBinder {
        CalleeResourceBinder {
            transfer: None,
            identity: crate::kernel::ResourceBinder::Instance(InstanceId::from_variable(Variable(
                0,
            ))),
            family: None,
            resource: None,
            parameter_names: Vec::new(),
            kind: CalleeResourceBinderKind::Value,
        }
    }

    /// Whether a retired value binder follows: `name: R(...)` where the
    /// clause is a `views` clause, or one of `R`'s arguments is `_`. An
    /// `owns` or `consumes` binder without `_` names an instance.
    fn value_binder_follows(&self, view: bool) -> bool {
        let open = self.position + 3;
        if !matches!(self.peek(), Some(Token::Ident(_)))
            || self.peek_next() != Some(&Token::Colon)
            || !matches!(self.tokens.get(self.position + 2), Some(Token::Ident(_)))
            || self.tokens.get(open) != Some(&Token::LParen)
        {
            return false;
        }
        if view {
            return true;
        }
        let Some(close) = self.matching_parentheses.get(open).cloned().flatten() else {
            return false;
        };
        self.tokens[open + 1..close]
            .iter()
            .any(|token| matches!(token, Token::Ident(name) if name == "_"))
    }

    /// The refusal of a value binder, `owns s: R(a, _)` or `views s: R(a)`:
    /// a contract declares a value its clauses take as `let n: T;`.
    fn value_binder_refusal(&self, view: bool) -> ClickError {
        if view {
            self.error(
                "a `views` clause is not named; declare each value it fixes as `let n: type;` and write `views resource(..., n);`",
            )
        } else {
            self.error(
                "`_` leaves a resource argument open only in a count pattern; declare the value as `let n: type;` and write `resource(..., n)`",
            )
        }
    }

    /// Records an instance binder in the selected function/interface registry.
    /// Call maps name those declarations, including produced identities.
    fn record_callee_resource_binder(
        &mut self,
        function: &str,
        resource: &ResourceClause,
        parameter_names: &[String],
        kind: CalleeResourceBinderKind,
    ) {
        if self.in_override_contract {
            return;
        }
        let ResourceClause::Named { binding, resource } = resource else {
            return;
        };
        let family = match resource.as_ref() {
            ResourceClause::Declared { name, .. } => name.clone(),
            ResourceClause::OwnMemory(_) => "memory".into(),
            _ => return,
        };
        crate::instrumentation::record_deterministic_work(1);
        let binders = if let Some(binding) = &self.current_reference_binding {
            self.reference_binding_binders
                .entry(binding.clone())
                .or_default()
        } else if self.in_contract_definition {
            self.contract_resource_binders
                .entry(function.to_string())
                .or_default()
        } else {
            self.callee_resource_binders
                .entry(function.to_string())
                .or_default()
        };
        binders.insert(
            binding.name.clone(),
            CalleeResourceBinder {
                transfer: None,
                identity: binding.identity,
                family: Some(family.clone()),
                resource: Some(ResourceClause::Named {
                    binding: binding.clone(),
                    resource: resource.clone(),
                }),
                parameter_names: parameter_names.to_vec(),
                kind,
            },
        );
    }

    /// A function contract's `owns`, `consumes`, or `produces` target, which
    /// may be `uninitialized(p[a..b])`.
    fn parse_view_source(
        &mut self,
        inputs: &BTreeMap<String, usize>,
        shared_object_view: Option<usize>,
    ) -> Result<usize, ClickError> {
        if self.peek() == Some(&Token::SharedObjectView) {
            self.position += 1;
            return shared_object_view.ok_or_else(|| self.error("missing shared object view"));
        }
        let name = self.expect_ident("input view name")?;
        inputs
            .get(&name)
            .copied()
            .ok_or_else(|| self.error(format!("unknown input view `{name}`")))
    }

    fn parse_function_contract_memory_binding(&mut self) -> Result<ResourceClause, ClickError> {
        self.uninitialized_memory_allowed = true;
        let resource = self.parse_owned_resource_binding();
        self.uninitialized_memory_allowed = false;
        resource
    }

    fn parse_owned_resource_binding(&mut self) -> Result<ResourceClause, ClickError> {
        self.parse_owned_resource_binding_allowing_rebinding(false)
    }

    /// A loop header binder, which may reuse an enclosing binder's name. The
    /// loop rebinds that name to the instance it selects at entry, so a reused
    /// name keeps the enclosing instance identity and must name the same
    /// resource family.
    fn parse_loop_resource_binding(&mut self) -> Result<ResourceClause, ClickError> {
        self.parse_owned_resource_binding_allowing_rebinding(true)
    }

    fn parse_owned_resource_binding_allowing_rebinding(
        &mut self,
        rebinding: bool,
    ) -> Result<ResourceClause, ClickError> {
        let named =
            matches!(self.peek(), Some(Token::Ident(_))) && self.peek_next() == Some(&Token::Colon);
        let object = self.object_resource_selector().is_some_and(|(_, width)| {
            self.tokens.get(self.position + width) == Some(&Token::Colon)
        });
        if !named && !object {
            let target = self.parse_owned_resource_target()?;
            return Ok(self.hold_a_hidden_record_unnamed(target));
        }
        let name = self.expect_resource_binder("resource instance name")?;
        self.expect(Token::Colon)?;
        let rebound = rebinding
            .then(|| self.names.resource_bindings.get(&name).cloned())
            .flatten();
        if (rebound.is_none() && self.names.resource_bindings.contains_key(&name))
            || self.names.contains(NameKind::ContractBinding, &name)
        {
            return Err(self.error(format!("duplicate resource instance binding `{name}`")));
        }
        let resource =
            if self.peek_ident() == Some("type_of") && self.peek_next() == Some(&Token::LParen) {
                self.project_input_type()?
            } else {
                self.parse_resource_target(ResourceAccessMode::Own)?
            };
        if matches!(resource, ResourceClause::OwnMemory(_))
            && self.in_function_block
            && !self.in_resource_definition
            && !self.in_contract_definition
            && !rebinding
        {
            let id = crate::kernel::ResourceBinder::Authority(self.resource_ids.authority());
            return Ok(self.bind_named_resource(name, "memory".into(), id, resource));
        }
        let ResourceClause::Declared {
            name: resource_name,
            ..
        } = &resource
        else {
            return Err(
                self.error("named ownership requires one memory segment or a declared resource")
            );
        };
        if resource_name == "authority" {
            return Err(self.error(
                "named authority binders are unsupported; use an ordinary unnamed authority clause",
            ));
        }
        if matches!(
            resource_name.as_str(),
            "mutex_live" | "mutex_guard" | "mutex_use"
        ) && (!self.in_function_block
            || self.in_contract_definition
            || self.in_resource_definition
            || rebinding)
        {
            return Err(self.error(format!(
                "named {resource_name} is currently supported only in C function contracts"
            )));
        }
        let identity = match rebound {
            Some((identity, family)) => {
                if &family != resource_name && !self.child_slot_identities.contains(&identity) {
                    return Err(self.error(format!(
                        "loop binder `{name}` rebinds an instance of resource `{family}`, not `{resource_name}`"
                    )));
                }
                identity
            }
            None => self.fresh_resource_identity(Some(resource_name)),
        };
        Ok(self.bind_named_resource(name, resource_name.clone(), identity, resource))
    }

    fn bind_named_resource(
        &mut self,
        name: String,
        resource_name: String,
        identity: crate::kernel::ResourceBinder,
        resource: ResourceClause,
    ) -> ResourceClause {
        self.names
            .bind_instance(name.clone(), (identity, resource_name));
        let target = ResourceClause::Named {
            binding: ResourceInstanceBinding {
                unnamed: false,
                name: name.clone(),
                identity,
                children: vec![],
                schema: None,
                fields: None,
                fold_fields: None,
                child_bindings: None,
                from_call: false,
            },
            resource: Box::new(resource),
        };
        self.names.set_instance_target(name, target.clone());
        target
    }

    /// Whether every field of `resource` is hidden: it declares none and
    /// holds its named children's fields in a record the author does not
    /// write.
    fn is_hidden_record(&self, resource: &str) -> bool {
        self.declared_resource_fields
            .get(resource)
            .is_some_and(|fields| {
                !fields.is_empty() && fields.iter().all(|field| field.name.contains('.'))
            })
    }

    fn record_entry_resource_target(&mut self, target: &ResourceClause) {
        if let ResourceClause::Named { binding, resource } = target {
            if matches!(resource.as_ref(), ResourceClause::Declared { name, .. } if self.is_hidden_record(name))
            {
                self.entry_resource_targets.insert_contract_input(target);
            } else if !binding.unnamed {
                self.entry_resource_targets
                    .insert(binding.name.clone(), target.clone(), false);
            }
        }
    }

    /// The binder an unnamed hidden-record resource is held under, if this
    /// exact resource is held.
    fn hidden_binder(&self, resource: &ResourceClause) -> Option<ResourceClause> {
        self.names.resource_targets.hidden(resource).cloned()
    }

    /// A resource whose every field is retained from children may be held
    /// without an explicit binder: `owns pair(p);`. Its internal instance
    /// name is unwritable; field paths use the resource call. Naming
    /// the same resource again, in a loop header or a proof step, is the
    /// same binder.
    #[inline(never)]
    fn hold_a_hidden_record_unnamed(&mut self, target: ResourceClause) -> ResourceClause {
        let ResourceClause::Declared { name, .. } = &target else {
            return target;
        };
        if !self.is_hidden_record(name) {
            return target;
        }
        if let Some(held) = self.hidden_binder(&target) {
            return held;
        }
        let identity = self.fresh_instance_identity();
        let name = crate::surface::printing::format_resource_call(&target);
        let named = ResourceClause::Named {
            binding: ResourceInstanceBinding {
                unnamed: true,
                name,
                identity: crate::kernel::ResourceBinder::Instance(identity),
                children: vec![],
                schema: None,
                fields: None,
                fold_fields: None,
                child_bindings: None,
                from_call: false,
            },
            resource: Box::new(target),
        };
        self.names
            .set_unnamed_instance_target(identity, named.clone());
        named
    }

    /// Skip only groups enclosing a complete argument. In `(p + i)[lo..hi]`
    /// the first pair belongs to the base expression and stays with its parser.
    fn ungrouped_argument_start(&self) -> usize {
        let mut start = self.position;
        if self.peek() == Some(&Token::LParen)
            && let Some(mut close) = self.matching_parentheses[start]
            && matches!(
                self.tokens.get(close + 1),
                Some(Token::RParen | Token::Comma)
            )
        {
            while self.tokens.get(start) == Some(&Token::LParen)
                && self.matching_parentheses[start] == Some(close)
            {
                start += 1;
                close -= 1;
            }
        }
        start
    }

    fn parse_grouped_argument<T>(
        &mut self,
        parse: impl FnOnce(&mut Self) -> Result<T, ClickError>,
    ) -> Result<T, ClickError> {
        let start = self.position;
        self.position = self.ungrouped_argument_start();
        let groups = self.position - start;
        let argument = parse(self)?;
        for _ in 0..groups {
            self.expect(Token::RParen)?;
        }
        Ok(argument)
    }

    fn quantified_resource_target_follows(&self) -> bool {
        let mut depth = 0usize;
        let target = &self.tokens[self.position..];
        for (index, token) in target.iter().enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            match token {
                Token::LParen | Token::LBracket | Token::LBrace => depth += 1,
                // An `of` in another clause or argument does not quantify
                // this target. A field or first identifier can itself be `of`.
                Token::Semicolon | Token::Comma if depth == 0 => break,
                Token::RParen | Token::RBracket | Token::RBrace if depth == 0 => break,
                Token::RParen | Token::RBracket | Token::RBrace => depth -= 1,
                Token::Ident(name)
                    if depth == 0
                        && name == "of"
                        && index > 0
                        && !matches!(
                            target[index - 1],
                            Token::Dot | Token::Arrow | Token::ColonColon
                        ) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    fn parse_observation(&mut self) -> Result<ProofTactic, ClickError> {
        let start = self.position;
        if matches!(self.peek_ident(), Some("at" | "old"))
            && self.peek_next() == Some(&Token::LParen)
            && let Ok(resource) = self.parse_saved_memory_subject()
        {
            return Ok(ProofTactic::ObserveSubject(resource));
        }
        self.position = start;
        if matches!(self.peek_ident(), Some("at" | "memory"))
            && self.peek_next() == Some(&Token::LParen)
        {
            return self
                .parse_resource_subject()
                .map(ProofTactic::ObserveSubject);
        }
        let resource =
            if self.starts_named_resource_target() || self.quantified_resource_target_follows() {
                self.parse_owned_resource_target()?
            } else {
                self.parse_resource_target(ResourceAccessMode::View)?
            };
        Ok(ProofTactic::ObserveResource(resource))
    }

    fn parse_apply_target(&mut self) -> Result<ProofTactic, ClickError> {
        // A whole call names a proof callable. A call inside a larger expression
        // belongs to the proposition, as in `apply(p(x) implies q(x))`.
        // A whole `exact(x)` can name a theorem. The memory expression
        // `exact(x)` alone cannot be an implication fact.
        if let Some(name) = self.peek_ident()
            && !matches!(name, "at" | "old" | "forall" | "exists")
            && let Some(open) = self.call_open()
            && self.matching_parentheses[open]
                .is_some_and(|end| self.tokens.get(end + 1) == Some(&Token::RParen))
        {
            if open == self.position + 1 && self.names.contains(NameKind::InductionHypothesis, name)
            {
                let hypothesis = self.expect_ident("induction hypothesis")?;
                let arguments = self.parse_call_argument_list()?;
                return Ok(ProofTactic::ApplyInduction {
                    hypothesis,
                    arguments,
                });
            }
            let (name, arguments) = self.parse_call_arguments("theorem name")?;
            return Ok(ProofTactic::ApplyTheorem(TheoremApplication {
                name,
                arguments,
            }));
        }
        self.parse_proposition().map(ProofTactic::ApplyFact)
    }

    fn parse_reveal_target(&mut self) -> Result<SyntaxProposition, ClickError> {
        if matches!(self.peek_ident(), Some("old" | "at"))
            && self.peek_next() == Some(&Token::LParen)
        {
            let old = self.peek_ident() == Some("old");
            self.position += 2;
            let selector = if old {
                ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                })
            } else {
                let selector = self.parse_program_point_selector()?;
                self.expect(Token::Comma)?;
                selector
            };
            let proposition = self.parse_grouped_argument(Self::parse_reveal_application)?;
            self.expect(Token::RParen)?;
            return Ok(SyntaxProposition::At {
                selector,
                proposition: Box::new(proposition),
            });
        }
        self.parse_reveal_application()
    }

    // Existing declarations with these names keep their ordinary call
    // grammar, including when the call is the target of `reveal`.
    fn package_builtin(&self, name: &str) -> bool {
        matches!(name, "pack" | "tag" | "type_of")
            && !self.symbols.is_pure_function(name)
            && !self
                .symbols
                .declares(names::DeclarationKind::Resource, name)
            && !self
                .symbols
                .declares(names::DeclarationKind::Predicate, name)
    }

    fn parse_reveal_application(&mut self) -> Result<SyntaxProposition, ClickError> {
        match self.parse_proposition_or_call()? {
            PropositionOrCall::Call(call) => Ok(SyntaxProposition::PredicateCall {
                name: call.name,
                arguments: call.arguments,
            }),
            PropositionOrCall::Proposition(target @ SyntaxProposition::PredicateCall { .. }) => {
                Ok(target)
            }
            _ => Err(self.error("reveal requires one defined function or predicate application")),
        }
    }

    fn parse_unfold_target(&mut self) -> Result<ProofTactic, ClickError> {
        let start = self.position;
        self.position = self.ungrouped_argument_start();
        let indexed = self.indexed_resource_target_follows();
        self.position = start;
        if indexed {
            let target = self.parse_grouped_argument(Self::parse_iterated_target)?;
            return Ok(ProofTactic::Iterated(IteratedTactic::Unfold(target)));
        }
        let resource = self.parse_grouped_argument(Self::parse_owned_resource_target)?;
        if let ResourceClause::Declared {
            name,
            arguments,
            resource_type_arguments,
            resource_arguments,
            ..
        } = &resource
            && resource_type_arguments.is_empty()
            && resource_arguments.is_empty()
            && self
                .declared_resource_witnesses
                .get(name)
                .is_some_and(|witnesses| !witnesses.is_empty())
        {
            self.names.open_composite_call(SyntaxTerm::Call {
                name: name.clone(),
                arguments: arguments.clone().into(),
            });
        }
        Ok(ProofTactic::UnfoldResource(resource))
    }

    /// A resource path, application, or saved application followed by a selector.
    fn indexed_resource_target_follows(&self) -> bool {
        if self.starts_named_resource_target() {
            let mut end = self.position + 1;
            while self.tokens.get(end) == Some(&Token::Dot)
                && matches!(self.tokens.get(end + 1), Some(Token::Ident(_)))
            {
                end += 2;
            }
            return self.tokens.get(end) == Some(&Token::LBracket);
        }
        self.peek_ident().is_some()
            && self.peek_next() == Some(&Token::LParen)
            && self.matching_parentheses[self.position + 1]
                .is_some_and(|close| self.tokens.get(close + 1) == Some(&Token::LBracket))
    }

    fn parse_iterated_target(&mut self) -> Result<Box<IteratedTarget>, ClickError> {
        let point = if self.peek_ident() == Some("at") && self.peek_next() == Some(&Token::LParen) {
            self.position += 1;
            self.expect(Token::LParen)?;
            let point = self.parse_program_point_selector()?;
            self.expect(Token::Comma)?;
            Some(point)
        } else {
            None
        };
        let resource = if point.is_none() && self.starts_named_resource_target() {
            self.parse_owned_resource_target()?
        } else {
            self.parse_declared_resource_call_with_access(ResourceAccessMode::Own)?
        };
        if point.is_some() {
            self.expect(Token::RParen)?;
        }
        self.expect(Token::LBracket)?;
        let index = if self.peek() == Some(&Token::DotDot) {
            self.position += 1;
            None
        } else {
            Some(self.parse_contract_expression()?)
        };
        self.expect(Token::RBracket)?;
        Ok(Box::new(IteratedTarget {
            resource,
            point,
            index,
        }))
    }

    fn starts_named_resource_target(&self) -> bool {
        self.peek_ident()
            .is_some_and(|name| self.names.resource_targets.contains_key(name))
            && self.peek_next() != Some(&Token::LParen)
    }

    fn parse_owned_resource_target(&mut self) -> Result<ResourceClause, ClickError> {
        if self.starts_named_resource_target()
            && let Some(mut target) = self
                .peek_ident()
                .and_then(|name| self.names.resource_targets.get(name))
                .cloned()
        {
            self.position += 1;
            while self.peek() == Some(&Token::Dot) {
                self.position += 1;
                let child = self.expect_ident("child resource name")?;
                let ResourceClause::Named { binding, .. } = &mut target else {
                    return Err(self.error("child access requires a named resource"));
                };
                binding.name.push('.');
                binding.name.push_str(&child);
                binding.children.push(child);
            }
            return Ok(target);
        }
        // Parsing a nested type can split >>. Look ahead for a
        // quantity before reading the target so its type is read once.
        if self.quantified_resource_target_follows() {
            let quantity = self.parse_contract_expression()?;
            self.expect_ident_spelling("of")?;
            let resource = self.parse_resource_target(ResourceAccessMode::Own)?;
            return Ok(ResourceClause::Quantified {
                quantity,
                resource: Box::new(resource),
            });
        }
        self.parse_resource_target(ResourceAccessMode::Own)
    }

    fn expect_resource_path(&mut self) -> Result<String, ClickError> {
        let mut name = self.expect_resource_binder("resource instance")?;
        while self.peek() == Some(&Token::Dot) {
            self.position += 1;
            name.push('.');
            name.push_str(&self.expect_ident("child resource name")?);
        }
        Ok(name)
    }

    fn resource_path_family<'a>(&'a self, family: &'a str, path: &[String]) -> Option<&'a str> {
        path.iter().try_fold(family, |family, slot| {
            self.declared_resource_child_slots
                .get(family)?
                .get(slot)?
                .as_deref()
        })
    }

    fn parse_region_proof_items(&mut self) -> Result<Vec<StructuralItem>, ClickError> {
        match self.next() {
            Some(Token::Ident(kind)) if kind == "invariant" => {
                let name = self.parse_clause_label("invariant name")?;
                let proposition = self.parse_proposition()?;
                if self.peek_ident() == Some("by") {
                    return Err(self.error(
                        "invariant proofs belong to the loop; use `initialize by ...` and `maintain by ...`",
                    ));
                }
                self.expect(Token::Semicolon)?;
                Ok(vec![StructuralItem {
                    claim: proposition,
                    name,
                }])
            }
            Some(Token::Ident(kind)) => {
                Err(self.error(format!("expected `invariant`, got `{kind}`")))
            }
            Some(token) => Err(self.error(format!("expected `invariant`, got {token}"))),
            None => Err(self.error("expected `invariant`, got end of input")),
        }
    }

    fn parse_ensure_clause(&mut self) -> Result<EnsureClause, ClickError> {
        self.expect_ident_spelling("ensures")?;
        self.parse_ensure_clause_after_keyword()
    }

    fn parse_ensure_clause_after_keyword(&mut self) -> Result<EnsureClause, ClickError> {
        Ok(self.parse_ensure_clause_body(None)?.0)
    }

    /// Parse one `ensures` clause, returning the conclusion's `as` instance
    /// map alongside it when the clause belongs to an `executes` theorem.
    fn parse_ensure_clause_with_execution_scope(
        &mut self,
        execution_names: Option<&BTreeSet<String>>,
    ) -> Result<(EnsureClause, Vec<(String, String)>), ClickError> {
        self.expect_ident_spelling("ensures")?;
        self.parse_ensure_clause_body(execution_names)
    }

    fn parse_ensure_clause_body(
        &mut self,
        execution_names: Option<&BTreeSet<String>>,
    ) -> Result<(EnsureClause, Vec<(String, String)>), ClickError> {
        let refinement = match self.peek().cloned() {
            Some(Token::RefinementClaim(origin)) => {
                self.position += 1;
                Some(origin)
            }
            _ => None,
        };
        let name = if matches!(self.peek(), Some(Token::Ident(_)))
            && self.peek_next() == Some(&Token::Colon)
        {
            let name = self.expect_ident("ensure name")?;
            self.expect(Token::Colon)?;
            Some(name)
        } else {
            None
        };
        let ensure = self.parse_ensure_condition()?;
        let scope = self.names.scope();
        let previous = execution_names.map(|_| {
            (
                std::mem::take(&mut self.names.resource_bindings),
                std::mem::take(&mut self.names.resource_targets),
            )
        });
        let introduced = match execution_names {
            Some(names) => self.introduce_execution_target_instances(&ensure, names)?,
            None => Vec::new(),
        };
        // The proof that a function meets a named contract is written in the
        // contract's scope.
        if self.in_pure_theorem
            && let Ensure::Proposition(SyntaxProposition::PredicateCall { name, .. }) = &ensure
            && let Some(parameters) = self.contract_parameter_types.get(name).cloned()
        {
            for (name, ty) in parameters.iter() {
                self.names.set_scoped_spec_type(name, Some(*ty));
            }
        }
        let proof = self.parse_proof_clause_or_default();
        self.names.end_declaration(scope);
        let proof = proof?;
        if let Some((bindings, targets)) = previous {
            self.names.resource_bindings = bindings;
            self.names.resource_targets = targets;
        }

        Ok((
            EnsureClause {
                refinement,
                proof_bindings: Vec::new(),
                proof_goal: None,
                name,
                ensure,
                proof,
                borrowed: false,
                view_source: None,
                condition: None,
            },
            introduced,
        ))
    }

    /// Bind the target contract's resource proof parameters for an `executes`
    /// proof block. Every instance name is introduced by the conclusion's
    /// `as { parameter: name }` map; the contract's own parameter spelling is
    /// never in scope, so the block has exactly one way to name an instance.
    fn introduce_execution_target_instances(
        &mut self,
        ensure: &Ensure,
        names: &BTreeSet<String>,
    ) -> Result<Vec<(String, String)>, ClickError> {
        let target = match ensure {
            Ensure::Proposition(SyntaxProposition::PredicateCall { name, .. }) => {
                Some(name.clone())
            }
            _ => None,
        };
        let declared = target
            .as_deref()
            .and_then(|target| self.contract_proof_bindings.get(target))
            .cloned()
            .unwrap_or_default();
        let mut introduced: Vec<(String, String)> = Vec::new();
        let wrote_map = self.peek_ident() == Some("as");
        if wrote_map {
            self.position += 1;
            self.expect(Token::LBrace)?;
            while self.peek() != Some(&Token::RBrace) {
                crate::instrumentation::record_deterministic_work(1);
                let slot = self.expect_ident("target proof parameter")?;
                self.expect(Token::Colon)?;
                let name = self.expect_ident("introduced instance name")?;
                introduced.push((slot, name));
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
            self.expect(Token::RBrace)?;
        }
        let Some(target) = target else {
            if wrote_map {
                return Err(
                    self.error("an `as` instance map requires a target contract as the conclusion")
                );
            }
            return Ok(Vec::new());
        };
        if declared.is_empty() && !introduced.is_empty() {
            return Err(self.error(format!(
                "contract `{target}` declares no proof parameters, so its conclusion takes no `as` map"
            )));
        }
        let mut bound: BTreeMap<&str, &str> = BTreeMap::new();
        let mut used: BTreeSet<&str> = BTreeSet::new();
        for (slot, name) in &introduced {
            crate::instrumentation::record_deterministic_work(1);
            if !declared
                .iter()
                .any(|parameter| matches!(parameter, ResourceClause::Named { binding, .. } if binding.name == *slot))
            {
                return Err(self.error(format!(
                    "contract `{target}` does not declare a proof parameter `{slot}`"
                )));
            }
            if bound.insert(slot.as_str(), name.as_str()).is_some() {
                return Err(self.error(format!(
                    "duplicate `as` entry for proof parameter `{slot}` of contract `{target}`"
                )));
            }
            if !used.insert(name.as_str()) {
                return Err(self.error(format!("`as` introduces the name `{name}` twice")));
            }
            if name == "result" || names.contains(name.as_str()) {
                return Err(self.error(format!(
                    "`as` name `{name}` conflicts with an execution proof binding"
                )));
            }
        }
        let mut bindings = Vec::new();
        let mut ordered = Vec::new();
        for parameter in declared {
            crate::instrumentation::record_deterministic_work(1);
            let ResourceClause::Named {
                mut binding,
                resource,
            } = parameter
            else {
                unreachable!()
            };
            let ResourceClause::Declared { name: family, .. } = resource.as_ref() else {
                unreachable!()
            };
            let parameter = binding.name.clone();
            let Some(name) = bound.get(parameter.as_str()) else {
                return Err(self.error(format!(
                    "contract `{target}` proof parameter `{parameter}` needs an introduced name; \
                     write `ensures {target}(...) as {{ {parameter}: <name> }}`"
                )));
            };
            bindings.push(((*name).to_string(), (binding.identity, family.clone())));
            binding.name = (*name).to_string();
            self.names.set_instance_target(
                binding.name.clone(),
                ResourceClause::Named { binding, resource },
            );
            ordered.push((parameter, (*name).to_string()));
        }
        for (name, binding) in bindings {
            self.names.bind_instance(name, binding);
        }
        Ok(ordered)
    }

    fn parse_ensure_condition(&mut self) -> Result<Ensure, ClickError> {
        Ok(Ensure::Proposition(self.parse_proposition()?))
    }

    fn parse_proposition(&mut self) -> Result<SyntaxProposition, ClickError> {
        Ok(self.parse_proposition_or_call()?.into_proposition(self))
    }

    fn parse_proposition_or_call(&mut self) -> Result<PropositionOrCall, ClickError> {
        if self.proposition_nesting > STRUCTURAL_NESTING_LIMIT {
            return Err(self.error(format!(
                "structural proposition nesting exceeds Click's supported depth of {STRUCTURAL_NESTING_LIMIT}"
            )));
        }
        self.proposition_nesting += 1;
        let result = self.parse_proposition_implies();
        self.proposition_nesting -= 1;
        result
    }

    fn parse_proposition_implies(&mut self) -> Result<PropositionOrCall, ClickError> {
        // `implies` is right associative, but parsing it recursively makes a
        // short source-level chain consume one Rust frame per link. Collect
        // the operands iteratively and fold them from the right instead.
        let mut operands = vec![self.parse_proposition_or()?];
        while self.peek_ident() == Some("implies") {
            if operands.len() >= EXPRESSION_CHAIN_LIMIT {
                return Err(self.error(format!(
                    "proposition operator nesting exceeds Click's supported depth of {EXPRESSION_CHAIN_LIMIT}"
                )));
            }
            self.position += 1;
            operands.push(self.parse_proposition_or()?);
        }
        let mut propositions = operands.into_iter().rev();
        let mut proposition = propositions
            .next()
            .expect("an implication chain always has one operand");
        for left in propositions {
            proposition = PropositionOrCall::Proposition(SyntaxProposition::Implies(
                Box::new(left.into_proposition(self)),
                Box::new(proposition.into_proposition(self)),
            ));
        }
        Ok(proposition)
    }

    fn parse_proposition_or(&mut self) -> Result<PropositionOrCall, ClickError> {
        self.parse_proposition_chain("or", Self::parse_proposition_and, SyntaxProposition::Or)
    }

    fn parse_proposition_and(&mut self) -> Result<PropositionOrCall, ClickError> {
        self.parse_proposition_chain("and", Self::parse_proposition_not, SyntaxProposition::And)
    }

    fn parse_proposition_chain(
        &mut self,
        operator: &str,
        operand: fn(&mut Self) -> Result<PropositionOrCall, ClickError>,
        combine: fn(Box<SyntaxProposition>, Box<SyntaxProposition>) -> SyntaxProposition,
    ) -> Result<PropositionOrCall, ClickError> {
        let mut proposition = operand(self)?;
        let mut operands = 1;
        while self.peek_ident() == Some(operator) {
            if operands >= EXPRESSION_CHAIN_LIMIT {
                return Err(self.error(format!(
                    "proposition operator nesting exceeds Click's supported depth of {EXPRESSION_CHAIN_LIMIT}"
                )));
            }
            self.position += 1;
            let right = operand(self)?;
            proposition = PropositionOrCall::Proposition(combine(
                Box::new(proposition.into_proposition(self)),
                Box::new(right.into_proposition(self)),
            ));
            operands += 1;
        }
        Ok(proposition)
    }

    fn parse_proposition_not(&mut self) -> Result<PropositionOrCall, ClickError> {
        // Unlike `implies`, unary negation has no intervening delimiter that
        // the tokenizer preflight can use as a structural bound. Consume the
        // prefix iteratively and rebuild it after parsing the atom.
        let mut negations = 0;
        while self.peek_ident() == Some("not") {
            if negations >= UNARY_NESTING_LIMIT {
                return Err(self.error(format!(
                    "proposition unary nesting exceeds Click's supported depth of {UNARY_NESTING_LIMIT}"
                )));
            }
            self.position += 1;
            negations += 1;
        }
        let mut proposition = self.parse_proposition_atom()?;
        for _ in 0..negations {
            proposition = PropositionOrCall::Proposition(SyntaxProposition::Not(Box::new(
                proposition.into_proposition(self),
            )));
        }
        Ok(proposition)
    }

    /// The name at the cursor when it stands alone as a proposition, as a
    /// cited fact name does.
    fn standalone_proposition_name(&self) -> Option<&str> {
        let Some(Token::Ident(name)) = self.peek() else {
            return None;
        };
        let standalone = matches!(
            self.peek_next(),
            None | Some(
                Token::Semicolon
                    | Token::RParen
                    | Token::RBrace
                    | Token::Comma
                    | Token::LBrace
                    | Token::FatArrow
            )
        ) || matches!(
            self.tokens.get(self.position + 1),
            Some(Token::Ident(next)) if matches!(next.as_str(), "and" | "or" | "implies" | "by" | "ensuring")
        );
        standalone.then_some(name.as_str())
    }

    fn parse_proposition_atom(&mut self) -> Result<PropositionOrCall, ClickError> {
        if let Some(name) = self.standalone_proposition_name()
            && !self.quantifier_binders.iter().any(|binder| binder == name)
        {
            if self.names.fact_names.contains_key(name) {
                let proposition = SyntaxProposition::Value(SyntaxTerm::Binding(name.to_owned()));
                self.position += 1;
                return Ok(PropositionOrCall::Proposition(proposition));
            }
            if !self.names.is_bound(name) {
                if self.names.fact_names_being_proved.contains(name) {
                    return Err(self.error(format!(
                        "`{name}` names the fact this `have` is proving, so it cannot be cited inside its own proof; restate the proposition"
                    )));
                }
                if self.names.ended_fact_names.contains(name) {
                    return Err(self.error(format!(
                        "the fact name `{name}` is out of scope here: `have {name}: ...` names its fact only to the end of the block that holds it"
                    )));
                }
            }
        }
        if self.peek_ident() == Some("let") {
            let start = self.position;
            let binding = self.parse_contract_let_binding()?;
            let ContractLetBindingKind::Where(condition) = binding.kind else {
                self.position = start;
                return self
                    .parse_proposition_comparison()
                    .map(PropositionOrCall::Proposition);
            };
            let Some(click_type) = binding.click_type else {
                unreachable!("`let ... where` parser requires an explicit type")
            };
            let ClickType::Program(interface_type) = click_type else {
                return Err(self.error(
                    "`let ... where` quantifies a C value; algebraic quantifiers are not supported yet",
                ));
            };
            let names = self.names.scope();
            self.names.shadow_outer_value(&binding.name);
            let body = self.parse_proposition();
            self.names.end(names);
            let mut name = SurfaceBinder::from(binding.name);
            let body = SyntaxProposition::And(Box::new(condition), Box::new(body?));
            let (written_name, body) = self.close_result_binder([&mut name], body)?;
            return Ok(PropositionOrCall::Proposition(SyntaxProposition::Exists {
                click_type: ClickType::Program(interface_type),
                name,
                written_name,
                body: Box::new(body),
            }));
        }

        if matches!(self.peek_ident(), Some("forall" | "exists")) {
            return self
                .parse_quantifier_chain()
                .map(PropositionOrCall::Proposition);
        }

        if self.peek() == Some(&Token::LParen) && self.looks_like_range_proposition_method() {
            return self
                .parse_range_proposition_method()
                .map(PropositionOrCall::Proposition);
        }

        if self.peek() == Some(&Token::LParen)
            && !self.parenthesized_atom_continues_as_contract_expression()
        {
            self.position += 1;
            let target = self.parse_proposition_or_call()?;
            self.expect(Token::RParen)?;
            return Ok(target);
        }

        if self.peek_ident() == Some("at") && self.peek_next() == Some(&Token::LParen) {
            let start = self.position;
            self.position += 2;
            let proposition_at_program_point =
                self.parse_program_point_selector().and_then(|selector| {
                    self.expect(Token::Comma)?;
                    let proposition = self.parse_proposition()?;
                    self.expect(Token::RParen)?;
                    Ok(SyntaxProposition::At {
                        selector,
                        proposition: Box::new(proposition),
                    })
                });
            if proposition_at_program_point.is_ok()
                && !self.peek().is_some_and(|token| {
                    token.continues_expression() || matches!(token, Token::DotDot)
                })
                && !matches!(self.peek_ident(), Some("as" | "in"))
            {
                // Refuse only once the proposition reading is chosen, so the
                // refusal is not mistaken for a reason to reparse.
                if let Ok(SyntaxProposition::At {
                    selector,
                    proposition,
                }) = &proposition_at_program_point
                {
                    self.refuse_result_in_program_point_proposition(selector, proposition)?;
                }
                return proposition_at_program_point.map(PropositionOrCall::Proposition);
            }
            self.position = start;
        }

        if self.peek_ident() == Some("separate") && self.peek_next() == Some(&Token::LParen) {
            let (left, right) = self.parse_resource_subject_pair("separate")?;
            return Ok(PropositionOrCall::Proposition(
                SyntaxProposition::Separate { left, right },
            ));
        }

        if self.peek_ident() == Some("contains") && self.peek_next() == Some(&Token::LParen) {
            let (parent, child) = self.parse_resource_subject_pair("contains")?;
            return Ok(PropositionOrCall::Proposition(
                SyntaxProposition::Contains { parent, child },
            ));
        }

        if self.peek_ident() == Some("viewable") && self.peek_next() == Some(&Token::LParen) {
            return self
                .parse_viewable_proposition()
                .map(PropositionOrCall::Proposition);
        }

        if self.peek_ident() == Some("is_a") && self.peek_next() == Some(&Token::LessThan) {
            return self
                .parse_is_a_proposition()
                .map(PropositionOrCall::Proposition);
        }

        if self.peek_ident() == Some("aligned") && self.peek_next() == Some(&Token::LParen) {
            self.position += 1;
            self.expect(Token::LParen)?;
            let pointer = self.parse_contract_expression()?;
            let Some(pointer) = resource_body_program_expression(&pointer) else {
                return Err(self.error("aligned expects a current C pointer expression"));
            };
            self.expect(Token::Comma)?;
            let alignment = match self.next() {
                // `alignof(type)`: the type's alignment, a number for every
                // type a contract names but an abstract one, whose alignment
                // is its `alignof(T)` term.
                Some(Token::Ident(word))
                    if word == "alignof" && self.peek() == Some(&Token::LParen) =>
                {
                    self.position += 1;
                    let alignment = self.parse_alignof_operand()?;
                    self.expect(Token::RParen)?;
                    match alignment {
                        Alignment::Bytes(bytes) => bytes,
                        Alignment::Of(parameter) => {
                            self.expect(Token::RParen)?;
                            return Ok(PropositionOrCall::Proposition(aligned_to_term(
                                pointer,
                                parameter.alignment_expression(),
                            )));
                        }
                    }
                }
                Some(Token::Number(alignment)) if alignment.is_power_of_two() => alignment,
                Some(token) => {
                    return Err(self.error(format!(
                        "aligned expects a power-of-two byte alignment, got {token}"
                    )));
                }
                None => {
                    return Err(self
                        .error("aligned expects a power-of-two byte alignment, got end of input"));
                }
            };
            self.expect(Token::RParen)?;
            return Ok(PropositionOrCall::Proposition(aligned_proposition(
                pointer,
                u64::from(alignment),
            )));
        }

        if self.peek_ident() == Some("defined") && self.peek_next() == Some(&Token::LParen) {
            self.position += 1;
            self.expect(Token::LParen)?;
            let expression = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            return Ok(PropositionOrCall::Proposition(SyntaxProposition::Defined {
                expression,
            }));
        }

        if self.peek_ident().is_some_and(|name| {
            self.names.contains(NameKind::ContractBinding, name)
                || matches!(
                    self.specification_binding_kind(name),
                    Some(spec_arithmetic::SpecificationBinding::Function { .. })
                )
        }) && self.peek_next() == Some(&Token::LParen)
        {
            return self
                .parse_proposition_comparison()
                .map(PropositionOrCall::Proposition);
        }

        if matches!(self.peek(), Some(Token::Ident(_)))
            // In `match (if ... { ... } else { ... }) { ... } == ...`
            // the parentheses enclose the scrutinee of a term.
            && self.peek_ident() != Some("match")
            && self.peek_ident() != Some("old")
            && self.peek_ident() != Some("exact")
            && self.peek_ident() != Some("at")
            && !(self.peek_ident() == Some("program")
                && self.peek_next() == Some(&Token::ColonColon))
            // The earlier `c(name)` / `rust(name)` forms reach their refusal.
            && self.peek_ident() != Some("c")
            && self.peek_ident() != Some("rust")
            // A pure `count(old(len), len)` is an ordinary call. Only the
            // complete one-resource form uses the population grammar.
            && !(self.peek_ident() == Some("count") && self.looks_like_resource_count())
            && !self.peek_ident().is_some_and(|name|self.package_builtin(name))
            && !matches!(
                self.peek_ident(),
                Some(
                    "address"
                        | "type"
                        | "byte_offset"
                        | "sizeof"
                        | "alignof"
                        | "offsetof"
                        | "float32_from_bits"
                        | "float64_from_bits"
                )
            )
            && !self.at_typed_load()
            && !(self.peek_ident() == Some("unpack") && self.peek_next() == Some(&Token::LessThan))
            && let Some(open) = self.call_open()
            && !self.looks_like_region_result()
            && self.object_resource_field_selector().is_none()
        {
            if let Some(name) = self.peek_ident()
                && let Some(value_parameters) = self.contract_value_parameter_names.get(name)
                && !value_parameters.is_empty()
            {
                return self
                    .parse_contract_value_application()
                    .map(PropositionOrCall::Proposition);
            }
            if let Some(kind) = self
                .peek_ident()
                .and_then(crate::kernel::TerminationAtomKind::from_spelling)
            {
                let name = self.expect_ident("termination predicate")?;
                self.expect(Token::LParen)?;
                let arguments = if kind == crate::kernel::TerminationAtomKind::Callbacks {
                    Vec::new()
                } else {
                    vec![SyntaxTerm::Binding(
                        self.parse_termination_function_reference()?,
                    )]
                };
                self.expect(Token::RParen)?;
                return Ok(PropositionOrCall::Proposition(
                    SyntaxProposition::PredicateCall {
                        name,
                        arguments: arguments.into(),
                    },
                ));
            }
            if let Some(end) = self.matching_parentheses[open]
                && matches!(
                    self.tokens.get(end + 1),
                    Some(
                        Token::Plus
                            | Token::Minus
                            | Token::Star
                            | Token::Slash
                            | Token::Percent
                            | Token::ShiftLeft
                            | Token::ShiftRight
                            | Token::Amp
                            | Token::Pipe
                            | Token::Caret
                            | Token::Dot
                            | Token::LBracket,
                    )
                )
            {
                return self
                    .parse_proposition_comparison()
                    .map(PropositionOrCall::Proposition);
            }
            let (name, arguments) = self.parse_call_arguments("predicate or function name")?;
            if let Some(classification) = syntax::CFloatClassification::from_name(&name) {
                if !arguments.types.is_empty() {
                    return Err(self.error(format!(
                        "floating-point classification `{name}` takes no type arguments"
                    )));
                }
                let [expression] = arguments.as_slice() else {
                    return Err(self.error(format!(
                        "floating-point classification `{name}` expects one argument"
                    )));
                };
                return Ok(PropositionOrCall::Proposition(
                    SyntaxProposition::FloatClassification {
                        expression: expression.clone(),
                        classification,
                    },
                ));
            }
            match self.peek() {
                Some(
                    Token::EqualEqual
                    | Token::BangEqual
                    | Token::LessThan
                    | Token::LessEqual
                    | Token::GreaterThan
                    | Token::GreaterEqual,
                ) => {
                    let operator = self.parse_comparison_operator("proposition")?;
                    let right = self.parse_comparison_operand()?;
                    return Ok(PropositionOrCall::Proposition(
                        self.specification_comparison(
                            SyntaxTerm::Call { name, arguments },
                            operator,
                            right,
                        ),
                    ));
                }
                _ => {
                    return Ok(PropositionOrCall::Call(ClickFunctionApplication {
                        name,
                        arguments,
                    }));
                }
            }
        }

        self.parse_proposition_comparison()
            .map(PropositionOrCall::Proposition)
    }

    /// A named contract with value parameters attached to a function value,
    /// `Adds(f, { amount: k })`. The map names every value parameter once;
    /// the proposition takes the values in declaration order.
    fn parse_contract_value_application(&mut self) -> Result<SyntaxProposition, ClickError> {
        let name = self.expect_ident("contract name")?;
        let declared = self
            .contract_value_parameter_names
            .get(&name)
            .cloned()
            .unwrap_or_default();
        self.expect(Token::LParen)?;
        let function = self.parse_contract_expression()?;
        if self.peek() != Some(&Token::Comma) {
            return Err(self.error(format!(
                "contract `{name}` takes its value parameters after the function, as in \
                 `{name}(f, {{ {}: value }})`",
                declared.join(": value, ")
            )));
        }
        self.position += 1;
        self.expect(Token::LBrace)?;
        let mut values = BTreeMap::new();
        while self.peek() != Some(&Token::RBrace) {
            let parameter = self.expect_ident("contract value parameter")?;
            if !declared.contains(&parameter) {
                return Err(self.error(format!(
                    "contract `{name}` has no value parameter `{parameter}`"
                )));
            }
            self.expect(Token::Colon)?;
            let value = self.parse_contract_expression()?;
            if values.insert(parameter.clone(), value).is_some() {
                return Err(self.error(format!(
                    "contract value parameter `{parameter}` is bound twice"
                )));
            }
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        self.expect(Token::RBrace)?;
        self.expect(Token::RParen)?;
        let mut arguments = vec![function];
        for parameter in &declared {
            arguments.push(values.remove(parameter).ok_or_else(|| {
                self.error(format!(
                    "contract `{name}` needs a value for its parameter `{parameter}`"
                ))
            })?);
        }
        Ok(SyntaxProposition::PredicateCall {
            name,
            arguments: arguments.into(),
        })
    }

    fn parse_quantifier_chain(&mut self) -> Result<SyntaxProposition, ClickError> {
        #[derive(Clone, Copy)]
        enum Operator {
            And,
            Or,
            Implies,
            Scope,
        }
        struct Scope {
            forall: bool,
            click_type: ClickType,
            name: SurfaceBinder,
            negations: usize,
            previous_integer_context: bool,
            /// Where the bindings this binder makes and hides start.
            names: NameScope,
            shadowed_rust_type: Option<rust_reference_authority::DeclaredRustType>,
            operand: spec_arithmetic::ShadowedLet,
        }

        let mut scopes = Vec::new();
        let mut scope_groups = Vec::new();
        let mut operands = Vec::new();
        let mut operators = Vec::new();
        let mut expect_operand = true;
        let reduce = |operator: Operator, operands: &mut Vec<SyntaxProposition>| {
            let right = operands.pop().expect("quantifier expression right operand");
            let left = operands.pop().expect("quantifier expression left operand");
            operands.push(match operator {
                Operator::And => SyntaxProposition::And(Box::new(left), Box::new(right)),
                Operator::Or => SyntaxProposition::Or(Box::new(left), Box::new(right)),
                Operator::Implies => SyntaxProposition::Implies(Box::new(left), Box::new(right)),
                Operator::Scope => unreachable!("scope marker is not a binary operator"),
            });
        };
        let precedence = |operator| match operator {
            Operator::And => 2,
            Operator::Or => 1,
            Operator::Implies => 0,
            Operator::Scope => usize::MAX,
        };

        loop {
            if expect_operand {
                let mut negations = 0;
                while self.peek_ident() == Some("not") {
                    if negations >= UNARY_NESTING_LIMIT {
                        return Err(self.error(format!(
                            "proposition unary nesting exceeds Click's supported depth of {UNARY_NESTING_LIMIT}"
                        )));
                    }
                    self.position += 1;
                    negations += 1;
                }
                if matches!(self.peek_ident(), Some("forall" | "exists")) {
                    let forall = self.peek_ident() == Some("forall");
                    if self.proposition_nesting + scopes.len() >= STRUCTURAL_NESTING_LIMIT {
                        return Err(self.error(format!(
                            "structural proposition nesting exceeds Click's supported depth of {STRUCTURAL_NESTING_LIMIT}"
                        )));
                    }
                    self.position += 1;
                    self.expect(Token::LParen)?;
                    let mut group_len = 0;
                    loop {
                        let name = self.expect_surface_binder(if forall {
                            "forall variable name"
                        } else {
                            "exists variable name"
                        })?;
                        self.refuse_bool_literal_binder(&name)?;
                        if name.written().is_some_and(is_c_type_keyword) {
                            return Err(self.error(
                                "Click-native binders use `name: type`, for example `exists (k: int32)`",
                            ));
                        }
                        self.expect(Token::Colon)?;
                        let type_start = self.position;
                        let (click_type, parsed_type) = self.parse_click_type()?;
                        if let Some(parsed_type) = &parsed_type
                            && parsed_type.interface_type.struct_name().is_some()
                        {
                            return Err(self.error("only pointer-to-struct types are supported"));
                        }
                        let previous_integer_context = self.integer_literal_context;
                        // Like a proof binder, the quantified variable hides
                        // the fact, resource instance, resource field and
                        // datatype parameter of its name until its body ends.
                        let names = self.names.scope();
                        self.names.hide_for_proof_binder(&name, false);
                        match &click_type {
                            ClickType::Resource => {
                                return Err(self.error(
                                    "Resource is currently supported only for theorem parameters",
                                ));
                            }
                            ClickType::Integer => {
                                self.names
                                    .set_scoped(NameKind::ContractBinding, &name, false);
                                self.names
                                    .set_scoped(NameKind::IntegerParameter, &name, true);
                                self.integer_literal_context = true;
                            }
                            ClickType::Program(_) => {
                                self.names
                                    .set_scoped(NameKind::IntegerParameter, &name, false);
                                self.names.set_scoped(NameKind::IntegerLet, &name, false);
                                self.names
                                    .set_scoped(NameKind::ContractBinding, &name, false);
                                self.integer_literal_context = false;
                            }
                            ClickType::Algebraic(_) => {
                                self.names
                                    .set_scoped(NameKind::IntegerParameter, &name, false);
                                self.names.set_scoped(NameKind::IntegerLet, &name, false);
                                self.names
                                    .set_scoped(NameKind::ContractBinding, &name, true);
                                self.integer_literal_context = false;
                            }
                            ClickType::Proposition
                            | ClickType::Function { .. }
                            | ClickType::Parameter(_) => {
                                return Err(self.error(
                                    "quantifier type must be a concrete C, Integer, or algebraic type",
                                ));
                            }
                        }
                        let operand = self.bind_let_operand(&name, Some(&click_type), None);
                        // A Rust binder keeps its written type across the
                        // body. In particular, equality with old(v) for a
                        // quantified owner compares its entry cells too.
                        let shadowed_rust_type = if self.verifies_rust()
                            && let Some(bound) = name.written()
                        {
                            let previous = self.rust_declared_values.remove(bound);
                            self.record_rust_declared_value(bound, type_start);
                            previous
                        } else {
                            None
                        };
                        self.quantifier_binders.push(name.clone());
                        scopes.push(Scope {
                            forall,
                            shadowed_rust_type,
                            operand,
                            click_type,
                            name,
                            negations: if group_len == 0 { negations } else { 0 },
                            previous_integer_context,
                            names,
                        });
                        operators.push(Operator::Scope);
                        group_len += 1;
                        if self.peek() != Some(&Token::Comma) {
                            break;
                        }
                        self.position += 1;
                    }
                    self.expect(Token::RParen)?;
                    self.expect(Token::LBrace)?;
                    scope_groups.push(group_len);
                    continue;
                }
                let mut operand = self.parse_proposition_atom()?.into_proposition(self);
                for _ in 0..negations {
                    operand = SyntaxProposition::Not(Box::new(operand));
                }
                operands.push(operand);
                expect_operand = false;
                continue;
            }

            let next_operator = match self.peek_ident() {
                Some("and") => Some(Operator::And),
                Some("or") => Some(Operator::Or),
                Some("implies") => Some(Operator::Implies),
                _ => None,
            };
            if let Some(operator) = next_operator {
                self.position += 1;
                while let Some(&top) = operators.last() {
                    if matches!(top, Operator::Scope)
                        || !(precedence(top) > precedence(operator)
                            || (precedence(top) == precedence(operator)
                                && !matches!(operator, Operator::Implies)))
                    {
                        break;
                    }
                    let top = operators.pop().expect("operator stack has a top");
                    reduce(top, &mut operands);
                }
                operators.push(operator);
                expect_operand = true;
                continue;
            }

            if self.peek() == Some(&Token::RBrace) {
                self.position += 1;
                let group_len = scope_groups
                    .pop()
                    .ok_or_else(|| self.error("quantifier body closed without a scope"))?;
                for _ in 0..group_len {
                    loop {
                        let operator = operators
                            .pop()
                            .ok_or_else(|| self.error("quantifier body closed without a scope"))?;
                        if matches!(operator, Operator::Scope) {
                            break;
                        }
                        reduce(operator, &mut operands);
                    }
                    let mut scope = scopes.pop().expect("quantifier scope marker has a scope");
                    self.quantifier_binders.pop();
                    if self.verifies_rust()
                        && let Some(bound) = scope.name.written()
                    {
                        self.rust_declared_values.remove(bound);
                        if let Some(previous) = scope.shadowed_rust_type {
                            self.rust_declared_values
                                .insert(bound.to_string(), previous);
                        }
                    }
                    self.names.end(scope.names);
                    self.unbind_let_operands(vec![scope.operand]);
                    self.integer_literal_context = scope.previous_integer_context;
                    let body = operands.pop().expect("quantifier body operand");
                    let (written_name, body) = self.close_result_binder([&mut scope.name], body)?;
                    let mut quantifier = if scope.forall {
                        SyntaxProposition::ForAll {
                            click_type: scope.click_type,
                            name: scope.name,
                            written_name,
                            body: Box::new(body),
                        }
                    } else {
                        SyntaxProposition::Exists {
                            click_type: scope.click_type,
                            name: scope.name,
                            written_name,
                            body: Box::new(body),
                        }
                    };
                    for _ in 0..scope.negations {
                        quantifier = SyntaxProposition::Not(Box::new(quantifier));
                    }
                    operands.push(quantifier);
                }
                if scopes.is_empty() {
                    return Ok(operands.pop().expect("quantifier chain root"));
                }
                expect_operand = false;
                continue;
            }

            return Err(self.error("expected a proposition operator or `}`"));
        }
    }

    fn parse_range_proposition_method(&mut self) -> Result<SyntaxProposition, ClickError> {
        self.expect(Token::LParen)?;
        let start = self.parse_contract_expression()?;
        self.expect(Token::DotDot)?;
        let end = self.parse_contract_expression()?;
        self.expect(Token::RParen)?;
        self.expect(Token::Dot)?;
        let method = self.expect_ident("range proposition method")?;
        if method != "all" && method != "any" {
            return Err(self.error(format!(
                "unsupported range proposition method `{method}`; expected `all` or `any`"
            )));
        }

        self.expect(Token::LParen)?;
        // An untyped item binder is contextual sugar for a predicate lambda.
        // A typed literal or another expression is an ordinary predicate value.
        let untyped_binder = self.peek() == Some(&Token::Pipe)
            && matches!(self.peek_next(), Some(Token::Ident(_)))
            && self.tokens.get(self.position + 2) == Some(&Token::Pipe);
        if !untyped_binder {
            let predicate = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            return Ok(lambdas::range_proposition(
                start,
                end,
                predicate,
                method == "all",
            ));
        }
        self.expect(Token::Pipe)?;
        let mut item = self.expect_surface_binder("range item name")?;
        self.expect(Token::Pipe)?;
        let binder_scope = self.loop_proof_value_names.clone();
        let names = self.names.scope();
        self.names.shadow_outer_value(&item);
        if let Some(name) = item.written() {
            self.loop_proof_value_names = self.loop_proof_value_names.with_value(name.to_owned());
        }
        let body = if self.peek() == Some(&Token::LBrace) {
            self.position += 1;
            let body = self.parse_proposition()?;
            self.expect(Token::RBrace)?;
            body
        } else {
            self.parse_proposition()?
        };
        self.expect(Token::RParen)?;

        self.names.end(names);
        self.loop_proof_value_names = binder_scope;
        let (written_item, body) = self.close_result_binder([&mut item], body)?;
        match method.as_str() {
            "all" => Ok(SyntaxProposition::RangeAll {
                start,
                end,
                item,
                written_item,
                body: Box::new(body),
            }),
            "any" => Ok(SyntaxProposition::RangeAny {
                start,
                end,
                item,
                written_item,
                body: Box::new(body),
            }),
            _ => unreachable!("range proposition method checked above"),
        }
    }

    fn parse_call_arguments(
        &mut self,
        expected_name: &str,
    ) -> Result<(String, CallArguments), ClickError> {
        // A bound value on each side of `<` can make the same tokens
        // read as a comparison and an application. Do not silently choose.
        if self.peek_next() == Some(&Token::LessThan)
            && let Some(name) = self.peek_ident()
            && self.names.is_bound(name)
            && let Some(Token::Ident(value)) = self.tokens.get(self.position + 2)
            && self.names.is_bound(value)
            && self.tokens.get(self.position + 3) == Some(&Token::GreaterThan)
        {
            return Err(self.error(format!(
                "ambiguous comparison or generic call `{name}<{value}>(...)`"
            )));
        }
        let mut name = self.expect_reference_name(expected_name)?;
        let mut types = if self.peek() == Some(&Token::LessThan) {
            if self.peek_next() == Some(&Token::GreaterThan) {
                return Err(self.error(format!("empty type argument list for `{name}`")));
            }
            self.parse_type_arguments(false)?.into_boxed_slice()
        } else {
            Box::default()
        };
        // A byte span is shorthand for the three arguments of the ordinary
        // snapshot function. In particular, old(...) scopes the entire call.
        let arguments = if name == crate::kernel::REPRESENTATION_FUNCTION_NAME
            && matches!(
                &self.tokens[self.position..],
                [Token::LParen, Token::Ident(_), Token::LBracket, ..]
            ) {
            self.expect(Token::LParen)?;
            let base = self.parse_contract_non_match_primary()?;
            self.expect(Token::LBracket)?;
            let lo = self.parse_contract_expression()?;
            self.expect(Token::DotDot)?;
            let hi = self.parse_contract_expression()?;
            self.expect(Token::RBracket)?;
            self.expect(Token::RParen)?;
            vec![base, lo, hi]
        } else {
            self.parse_call_argument_list()?
        };
        if let Some(scope) = &self.bound_members
            && scope.operations.contains(&name)
        {
            name = format!("{}::{name}", scope.owner);
            if types.is_empty() {
                types = Box::new([ClickType::Parameter(scope.parameter.clone())]);
            }
        }
        let arguments = self.observe_integer_arguments(&name, types, arguments)?;
        Ok((name, arguments))
    }

    fn parse_call_argument_list(&mut self) -> Result<Vec<SyntaxTerm>, ClickError> {
        self.expect(Token::LParen)?;
        let mut arguments = Vec::new();
        if self.peek() != Some(&Token::RParen) {
            loop {
                arguments.push(self.parse_contract_expression()?);
                match self.peek() {
                    Some(Token::Comma) => {
                        self.position += 1;
                    }
                    Some(Token::RParen) => break,
                    Some(token) => {
                        return Err(self.error(format!("expected `,` or `)`, got {token}")));
                    }
                    None => return Err(self.error("expected `,` or `)`, got end of input")),
                }
            }
        }
        self.expect(Token::RParen)?;
        Ok(arguments)
    }

    fn parse_proposition_comparison(&mut self) -> Result<SyntaxProposition, ClickError> {
        let left = self.parse_comparison_operand()?;
        // A value written alone where a proposition is expected is a `bool`
        // claim: `flag` means `flag == true`. Type checking refuses it when
        // the value is not a `bool`, so an integer is never read with C's
        // nonzero truth.
        if self.at_proposition_end() {
            let proposition_binding = match &left {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Generated(id),
                )) => {
                    self.specification_binding_kind(id)
                        == Some(spec_arithmetic::SpecificationBinding::Proposition)
                }
                SyntaxTerm::Binding(name)
                | SyntaxTerm::ProgramBinding(name)
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => {
                    self.specification_binding_kind(name)
                        == Some(spec_arithmetic::SpecificationBinding::Proposition)
                }
                _ => false,
            };
            if proposition_binding
                || crate::surface::bool_literal_value(&left).is_some()
                || matches!(&left, SyntaxTerm::Call { name, .. } if self.proposition_function_names.contains(name))
                || matches!(
                    left,
                    SyntaxTerm::Apply { .. } | SyntaxTerm::Let { .. } | SyntaxTerm::Proposition(_)
                )
            {
                return Ok(SyntaxProposition::Value(left));
            }
            return Ok(bool_truth(left));
        }
        let operator = self.parse_comparison_operator("proposition")?;
        let right = self.parse_comparison_operand()?;
        if self.verifies_rust() {
            return self.rust_value_comparison(left, operator, right);
        }
        Ok(self.specification_comparison(left, operator, right))
    }

    /// Whether `expression` is a value of a Click type whose methods the
    /// parser cannot place, because its type is known only once types are
    /// inferred: a binder, a pure function's result, a constructed value, a
    /// method's result, a slice declaration's selector, or one of those at
    /// another point. A C object or a resource instance is not: the parser
    /// resolves its fields.
    fn is_click_valued_receiver(&self, expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::Binding(name) => {
                !self.names.object_declarations.contains_key(name)
                    && !self.names.resource_bindings.contains_key(name)
            }
            SyntaxTerm::AlgebraicVariable { .. }
            | SyntaxTerm::AlgebraicConstructor { .. }
            | SyntaxTerm::MethodCall { .. }
            | SyntaxTerm::Call { .. } => true,
            // A slice declaration named by its selector.
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name @ crate::kernel::BindingName::Local(_),
            )) => name.program_type().is_some_and(|ty| ty.is_slice_pointer()),
            SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.is_click_valued_receiver(inner),
            _ => false,
        }
    }

    /// `receiver[i]`, `receiver[a..b]`, `receiver[a..]`, `receiver[..b]` or
    /// `receiver[..]` as the method `[]` or a range method, with the written
    /// bounds as its arguments.
    fn parse_method_index(&mut self, receiver: SyntaxTerm) -> Result<SyntaxTerm, ClickError> {
        let range = self.contract_bracket_is_range();
        self.expect(Token::LBracket)?;
        let method_call = |method: &str, arguments| SyntaxTerm::MethodCall {
            receiver: Box::new(receiver),
            method: method.to_string(),
            arguments,
        };
        if !range {
            let index = self.parse_place_index()?;
            self.expect(Token::RBracket)?;
            return Ok(method_call("[]", vec![index]));
        }
        let start = (self.peek() != Some(&Token::DotDot))
            .then(|| self.parse_contract_expression())
            .transpose()?;
        self.expect(Token::DotDot)?;
        let end = (self.peek() != Some(&Token::RBracket))
            .then(|| self.parse_contract_expression())
            .transpose()?;
        self.expect(Token::RBracket)?;
        let literal = |bound: &Option<SyntaxTerm>| match bound {
            Some(SyntaxTerm::IntegerLiteral(text)) => text.parse::<u64>().ok(),
            Some(bound @ SyntaxTerm::ProgramExpression(ProgramExpression::Value(_))) => {
                crate::surface::diagnostics::describe_contract_expression(bound)
                    .strip_suffix("u64")?
                    .parse::<u64>()
                    .ok()
            }
            _ => None,
        };
        if let (Some(start), Some(end)) = (literal(&start), literal(&end))
            && start > end
        {
            return Err(self.error(format!(
                "the subslice `[{start}..{end}]` starts past its end; Rust panics on a reversed range"
            )));
        }
        Ok(match (start, end) {
            (None, None) => method_call("[..]", vec![]),
            (Some(start), None) => method_call("[a..]", vec![start]),
            (None, Some(end)) => method_call("[..b]", vec![end]),
            (Some(start), Some(end)) => method_call("[a..b]", vec![start, end]),
        })
    }

    /// A method call's parenthesized arguments.
    fn parse_method_arguments(&mut self) -> Result<Vec<SyntaxTerm>, ClickError> {
        self.expect(Token::LParen)?;
        let mut arguments = Vec::new();
        if self.peek() != Some(&Token::RParen) {
            loop {
                arguments.push(self.parse_contract_expression()?);
                match self.peek() {
                    Some(Token::Comma) => self.position += 1,
                    Some(Token::RParen) => break,
                    Some(token) => {
                        return Err(self.error(format!("expected `,` or `)`, got {token}")));
                    }
                    None => return Err(self.error("expected `,` or `)`, got end of input")),
                }
            }
        }
        self.expect(Token::RParen)?;
        Ok(arguments)
    }

    fn declares_integer_result(&self, start: usize) -> bool {
        self.declares_named_result(start, "Integer")
    }

    fn declares_named_result(&self, start: usize, result: &str) -> bool {
        if self.tokens.get(start) != Some(&Token::LParen) {
            return false;
        }
        let Some(close) = self.matching_parentheses.get(start).copied().flatten() else {
            return false;
        };
        self.tokens.get(close + 1) == Some(&Token::Arrow)
            && matches!(self.tokens.get(close + 2), Some(Token::Ident(name)) if name == result)
    }

    /// A comparison operand whose outermost operator is `&`, `|` or `^` must
    /// be parenthesized. C binds comparisons tighter than these operators and
    /// Click binds them looser, so `x & 1 == 0` would read differently to a C
    /// reader than it verifies. Rust groups them as Click does, so a sidecar
    /// verifying Rust needs no parentheses.
    fn parse_comparison_operand(&mut self) -> Result<SyntaxTerm, ClickError> {
        let start = self.position;
        let operand = match self.parse_contract_expression() {
            Ok(operand) => operand,
            Err(error) => return Err(self.refuse_parenthesized_comparison_value(start, error)),
        };
        let operand = self.by_value_struct_value(operand)?;
        if self.verifies_rust() {
            return Ok(operand);
        }
        let operator = match &operand {
            SyntaxTerm::BitwiseAnd(..) => "&",
            SyntaxTerm::BitwiseOr(..) => "|",
            SyntaxTerm::BitwiseXor(..) => "^",
            _ => return Ok(operand),
        };
        let parenthesized = self.tokens.get(start) == Some(&Token::LParen)
            && self.matching_parentheses.get(start).copied().flatten() == Some(self.position - 1);
        if parenthesized {
            return Ok(operand);
        }
        Err(self.error(format!(
            "parenthesize a `{operator}` operand of a comparison: C groups \
             `a {operator} b == c` as `a {operator} (b == c)` and Click as \
             `(a {operator} b) == c`, so write `(a {operator} b) == c`"
        )))
    }

    /// A C or C++ sidecar reads a comparison as a proposition, never as a
    /// `Bool` operand, so `(c <= 57) == true` stops at the inner `<=` where a
    /// `)` closes a value. Name that rule instead of the missing `)`.
    fn refuse_parenthesized_comparison_value(&self, start: usize, error: ClickError) -> ClickError {
        let is_comparison = |index: Option<usize>| {
            matches!(
                index.and_then(|index| self.tokens.get(index)),
                Some(
                    Token::LessThan
                        | Token::LessEqual
                        | Token::GreaterThan
                        | Token::GreaterEqual
                        | Token::EqualEqual
                        | Token::BangEqual
                )
            )
        };
        let comparison =
            is_comparison(Some(self.position)) || is_comparison(self.position.checked_sub(1));
        if self.verifies_rust()
            || self.tokens.get(start) != Some(&Token::LParen)
            || !comparison
            || !error.message().contains("expected `)`")
        {
            return error;
        }
        self.error(
            "a parenthesized comparison is not a value in a C or C++ sidecar: \
             a comparison is a proposition, so state it directly, `P` for \
             `(P) == true` and `not P` for `(P) == false`",
        )
    }

    fn parse_comparison_operator(
        &mut self,
        clause: &str,
    ) -> Result<ComparisonOperator, ClickError> {
        let operator = self.next().ok_or_else(|| {
            self.error(format!(
                "expected comparison operator in `{clause}`, got end of input"
            ))
        })?;

        match operator {
            Token::LessThan => Ok(ComparisonOperator::LessThan),
            Token::LessEqual => Ok(ComparisonOperator::LessEqual),
            Token::GreaterThan => Ok(ComparisonOperator::GreaterThan),
            Token::GreaterEqual => Ok(ComparisonOperator::GreaterEqual),
            Token::EqualEqual => Ok(ComparisonOperator::Equal),
            Token::BangEqual => Ok(ComparisonOperator::NotEqual),
            Token::Ident(operator) if operator == "in" => Ok(ComparisonOperator::In),
            token => Err(self.error(format!(
                "expected comparison operator in `{clause}`, got {token}"
            ))),
        }
    }

    fn parse_by_clause(&mut self) -> Result<SourceProof, ClickError> {
        // A proof reads its theorem's element sizes as the numbers they are.
        let element_types = std::mem::take(&mut self.theorem_element_types);
        let proof = self.parse_by_clause_after_statement();
        self.theorem_element_types = element_types;
        proof
    }

    fn parse_by_clause_after_statement(&mut self) -> Result<SourceProof, ClickError> {
        let start = self.here();
        let owner = self.proof_clause_owner.take();
        self.expect_ident_spelling("by")?;
        let scope = self.names.scope();
        let previous_proof_let_names = self.names.take(NameKind::ProofBinder);
        let value_scope = self.loop_proof_value_names.clone();
        let result = self.parse_by_clause_body();
        self.names.end(scope);
        self.names
            .replace(NameKind::ProofBinder, previous_proof_let_names);
        self.loop_proof_value_names = value_scope;
        // A `;` after a closing brace ends nothing; accept it after a block
        // proof as everywhere else, though it is never required.
        if result.is_ok()
            && self.position > 0
            && self.tokens.get(self.position - 1) == Some(&Token::RBrace)
        {
            self.skip_redundant_semicolon();
        }
        if result.is_ok() {
            self.record_proof_clause(start, owner);
        }
        result
    }

    /// Records the proof clause from `start` to the token before the cursor.
    fn record_proof_clause(
        &mut self,
        start: Option<SourcePosition>,
        owner: Option<SourcePosition>,
    ) {
        if let Some(start) = start
            && let Some(last) = self
                .position
                .checked_sub(1)
                .and_then(|last| self.positions.get(last))
        {
            self.proof_clause_spans.push(ProofClauseSpan {
                start,
                last: last.clone(),
                owner,
            });
        }
    }

    /// Makes `name` a proof binder of a value or a resource instance. The
    /// newest binding of a name wins everywhere it is read: a fact or a
    /// resource of the same spelling is hidden until the binder's block
    /// ends, so a citation, a value and a resource argument all read the
    /// same binding. A C variable cannot be hidden: execution keeps reading
    /// the program's variable, so a proof binder of its name would change
    /// what the proof's propositions mean without changing what runs.
    fn bind_proof_name(&mut self, name: &str, resource: bool) -> Result<(), ClickError> {
        if self.resource_parameters.contains_key(name) {
            return Err(self.error(format!(
                "`{name}` names a Resource theorem parameter; choose another proof binder name"
            )));
        }
        if resource
            && self.names.is_program_variable(name)
            && self.names.resource_bindings.contains_key(name)
        {
            return Err(self.error(format!(
                "`{name}` names both a C variable and the contract's resource instance `{name}`; a proof binder cannot hide the C variable, so the instance cannot be bound again under this name; rename the instance in the contract"
            )));
        }
        if self.names.is_program_variable(name) {
            return Err(self.error(format!(
                "`{name}` names a C variable here; a proof binder cannot hide it, since execution keeps reading the program's `{name}`; choose another name"
            )));
        }
        self.names.hide_for_proof_binder(name, resource);
        self.loop_proof_value_names = self.loop_proof_value_names.with_value(name.to_string());
        Ok(())
    }

    /// A declared resource is an instance unless it names primitive
    /// authority. A memory segment chooses its sort directly at its clause.
    fn fresh_resource_identity(&mut self, family: Option<&str>) -> crate::kernel::ResourceBinder {
        if matches!(family, Some("mutex_live" | "mutex_use" | "mutex_guard")) {
            crate::kernel::ResourceBinder::Authority(self.resource_ids.authority())
        } else {
            crate::kernel::ResourceBinder::Instance(self.resource_ids.instance())
        }
    }

    /// A fresh identity for a binder that can only name an instance: a child
    /// slot, a fold result, or a hidden record.
    fn fresh_instance_identity(&mut self) -> InstanceId {
        self.resource_ids.instance()
    }

    fn unknown_instance(&self, name: &str, kind: &str) -> ClickError {
        if self.names.ended_instance_names.contains_key(name) {
            self.error(format!(
                "the resource instance `{name}` is out of scope here: a name bound inside a block names its instance only to the end of that block; bind it before the block, or name it in the contract"
            ))
        } else {
            self.error(format!("unknown {kind} `{name}`"))
        }
    }

    fn parse_by_clause_body(&mut self) -> Result<SourceProof, ClickError> {
        if self.peek() == Some(&Token::LBrace) {
            self.position += 1;
            if self.peek() == Some(&Token::RBrace) {
                return Err(self.error("`by` block must contain at least one tactic"));
            }
            let tactics = self.parse_tactic_list_to_rbrace()?;
            self.expect(Token::RBrace)?;
            return Ok(SourceProof::Script(tactics));
        }

        match self.peek() {
            Some(Token::Ident(name)) if let Some(refusal) = removed_tactic_refusal(name) => {
                Err(self.error(refusal))
            }
            Some(Token::Ident(_)) if self.peek_next() == Some(&Token::LParen) => {
                Ok(SourceProof::Script(vec![self.parse_implicit_proof_tactic()?]))
            }
            Some(Token::Ident(name)) if name == "close" => {
                Err(self.error("`close` requires parentheses; write `close()`"))
            }
            Some(Token::Ident(name)) => Err(self.error(format!(
                "expected a proof after `by`, got `{name}`: write one tactic call such as `{name}();`, or a block `{{ ... }}`"
            ))),
            Some(token) => Err(self.error(format!("expected a proof after `by`, got {token}"))),
            None => Err(self.error("expected a proof after `by`, got end of input")),
        }
    }

    fn remember_loop_goal_binders(&mut self, proposition: &SyntaxProposition) {
        if self.loop_name_context.is_none() {
            return;
        }
        let mut pending = vec![proposition];
        while let Some(proposition) = pending.pop() {
            match proposition {
                SyntaxProposition::ForAll {
                    name,
                    written_name,
                    body,
                    ..
                }
                | SyntaxProposition::Exists {
                    name,
                    written_name,
                    body,
                    ..
                } => {
                    self.loop_proof_value_names = self
                        .loop_proof_value_names
                        .with_value(written_name.clone().unwrap_or_else(|| name.to_string()));
                    pending.push(body);
                }
                SyntaxProposition::RangeAll {
                    item,
                    written_item,
                    body,
                    ..
                }
                | SyntaxProposition::RangeAny {
                    item,
                    written_item,
                    body,
                    ..
                } => {
                    self.loop_proof_value_names = self
                        .loop_proof_value_names
                        .with_value(written_item.clone().unwrap_or_else(|| item.to_string()));
                    pending.push(body);
                }
                SyntaxProposition::And(left, right)
                | SyntaxProposition::Or(left, right)
                | SyntaxProposition::Implies(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxProposition::Not(body) => pending.push(body),
                SyntaxProposition::At { proposition, .. } => pending.push(proposition),
                _ => {}
            }
        }
    }

    fn parse_loop_phase_proof(
        &mut self,
        items: &[StructuralItem],
    ) -> Result<SourceProof, ClickError> {
        let binder_scope = self.loop_proof_value_names.clone();
        for item in items {
            self.remember_loop_goal_binders(&item.claim);
        }
        let proof = self.parse_by_clause();
        self.loop_proof_value_names = binder_scope;
        proof
    }

    fn parse_proof_clause_or_default(&mut self) -> Result<SourceProof, ClickError> {
        if self.peek_ident() == Some("by") {
            self.parse_by_clause()
        } else {
            let start = self.here();
            let owner = self.proof_clause_owner.take();
            self.expect(Token::Semicolon)?;
            self.record_proof_clause(start, owner);
            Ok(SourceProof::Default)
        }
    }

    fn record_resource_outputs(&mut self, family: &str, body: &CompositeResourceBody) {
        for (index, field) in body.fields.iter().enumerate() {
            self.resource_field_indices
                .insert((family.to_string(), field.name.clone()), index);
        }
        self.declared_resource_child_slots
            .insert(family.to_owned(), body.child_slot_resources());
        self.declared_resource_witnesses.insert(
            family.to_owned(),
            body.witnesses()
                .iter()
                .map(|witness| witness.name().to_owned())
                .collect(),
        );
    }

    /// Binds the names of an unfold or fold pattern over `parent`, whose
    /// resource is `family` when the instance recorded one other than its
    /// clause's.
    fn bind_resource_child_names(
        &mut self,
        parent: &ResourceClause,
        family: Option<&str>,
        bindings: Vec<(String, String)>,
        introduce: bool,
        from_call: bool,
    ) -> Result<Vec<(String, String, InstanceId)>, ClickError> {
        let ResourceClause::Declared { name: written, .. } = parent else {
            return Err(self.error("child bindings require a declared resource family"));
        };
        let family = &family.map_or_else(|| written.clone(), str::to_string);
        let mut result = Vec::new();
        let mut slots = BTreeSet::new();
        let mut names = BTreeSet::new();
        for (slot, name) in bindings {
            if !slots.insert(slot.clone()) || !names.insert(name.clone()) {
                return Err(self.error("duplicate child slot or resource name"));
            }
            if !introduce && let Some((root, _)) = name.split_once('.') {
                let identity = self
                    .names
                    .resource_bindings
                    .get(root)
                    .and_then(|(identity, _)| identity.instance())
                    .ok_or_else(|| self.unknown_instance(root, "child resource"))?;
                result.push((slot, name, identity));
                continue;
            }
            if self.names.contains(NameKind::ContractBinding, &name)
                || matches!(
                    self.specification_binding_kind(&name),
                    Some(spec_arithmetic::SpecificationBinding::Function { .. })
                )
            {
                return Err(self.error("child resource name conflicts with a C or pure binding"));
            }
            self.bind_proof_name(&name, true)?;
            // A mixed unfold pattern also names C-valued fields. They are
            // ordinary proof values, not references to owned resources.
            let scalar_field = self
                .declared_resource_fields
                .get(family)
                .is_some_and(|fields| {
                    fields.iter().any(|field| {
                        field.name == slot && matches!(field.click_type, ClickType::Program(_))
                    })
                });
            if introduce && scalar_field {
                if self.names.resource_bindings.contains_key(&name) {
                    return Err(self.error("field output conflicts with a resource binding"));
                }
                let identity = self.fresh_instance_identity();
                self.names.insert(NameKind::ProofBinder, name.clone());
                result.push((slot, name, identity));
                continue;
            }
            let existing = self.names.resource_bindings.get(&name).cloned();
            let identity = if let Some((identity, _)) = &existing {
                // A child slot's resource comes from the parent's matched
                // arm, which the parser cannot resolve; declaration
                // expansion checks the supplied instance against it.
                *identity
            } else if introduce {
                crate::kernel::ResourceBinder::Instance(self.fresh_instance_identity())
            } else {
                return Err(self.unknown_instance(&name, "child resource"));
            };
            if introduce {
                self.child_slot_identities.insert(identity);
                // A name already bound, such as the contract's `produces
                // whole: ...` that the unfold's child becomes, keeps the
                // resource it was declared with: its fields are that
                // resource's, not the parent's, when a later `have` reads
                // `whole.model`. A new binder takes the slot's resource when
                // every arm of the parent's declaration agrees on it, so an
                // unfold of the child reads the child's own fields and
                // slots. Otherwise it records the parent, which declaration
                // expansion replaces with the slot's resource.
                let recorded = existing.map_or_else(
                    || {
                        self.declared_resource_child_slots
                            .get(family)
                            .and_then(|slots| slots.get(&slot).cloned().flatten())
                            .unwrap_or_else(|| family.clone())
                    },
                    |(_, family)| family,
                );
                self.names.bind_instance(name.clone(), (identity, recorded));
                self.names.set_child_instance_target(
                    name.clone(),
                    ResourceClause::Named {
                        binding: ResourceInstanceBinding {
                            unnamed: false,
                            name: name.clone(),
                            identity,
                            children: Vec::new(),
                            schema: None,
                            fields: None,
                            fold_fields: None,
                            child_bindings: Some(Vec::new().into()),
                            // A child of a step's produced instance has no
                            // argument terms either; it is held under its
                            // own identity once unfolded.
                            from_call,
                        },
                        resource: Box::new(parent.clone()),
                    },
                );
            }
            let identity = identity
                .instance()
                .ok_or_else(|| self.error(format!("child `{name}` names a mutex authority")))?;
            result.push((slot, name, identity));
        }
        Ok(result)
    }

    fn parse_let_output_pattern(&mut self) -> Result<CallOutputPattern, ClickError> {
        if self.peek() != Some(&Token::LBrace) {
            return Ok(CallOutputPattern::Single(
                self.expect_ident("let binding name")?,
            ));
        }
        self.position += 1;
        let mut bindings = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            let binder = self.expect_resource_binder("output binder")?;
            self.expect(Token::Colon)?;
            let name = self.expect_ident("output binding name")?;
            bindings.push((binder, name));
            if self.peek() != Some(&Token::Comma) {
                break;
            }
            self.position += 1;
        }
        self.expect(Token::RBrace)?;
        Ok(CallOutputPattern::Named(bindings))
    }

    fn parse_proof_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        if self.proof_nesting > STRUCTURAL_NESTING_LIMIT {
            return Err(self.error(format!(
                "structural proof nesting exceeds Click's supported depth of {STRUCTURAL_NESTING_LIMIT}"
            )));
        }
        self.proof_nesting += 1;
        let result = self.parse_proof_tactic_inner();
        self.proof_nesting -= 1;
        result
    }

    fn parse_proof_tactic_inner(&mut self) -> Result<ProofTactic, ClickError> {
        let name = self.expect_ident("tactic")?;
        match name.as_str() {
            "let" => self.parse_let_proof_tactic(),
            "all" => self.parse_all_proof_tactic(),
            "if" => self.parse_if_proof_tactic(),
            _ => self.parse_other_proof_tactic(name),
        }
    }

    // `let ... = fold(...)` has a large parsing frame. Keep it out of the
    // common tactic dispatcher so nested proof bodies fit the bounded stack.
    #[inline(never)]
    fn parse_let_proof_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        if self.peek() == Some(&Token::LParen) {
            self.position += 1;
            let mut names = vec![self.expect_ident("existential witness name")?];
            self.expect(Token::Comma)?;
            loop {
                names.push(self.expect_ident("existential witness name")?);
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
            self.expect(Token::RParen)?;
            self.expect(Token::Equal)?;
            self.expect_ident_spelling("obtain")?;
            return self.parse_obtain(names);
        }
        let output = self.parse_let_output_pattern()?;
        self.expect(Token::Equal)?;
        if self.peek_ident() == Some("obtain") {
            self.position += 1;
            let CallOutputPattern::Single(name) = output else {
                return Err(self.error("use positional witness names on the left of `obtain`"));
            };
            return self.parse_obtain(vec![name]);
        }
        if matches!(self.peek_ident(), Some("intro" | "induct")) {
            let tactic = self.expect_ident("binding-producing tactic")?;
            let CallOutputPattern::Single(name) = output else {
                return Err(self.error(format!(
                    "`{tactic}` produces one binding: write `let name = {tactic}(...);`"
                )));
            };
            if tactic == "intro" {
                return Err(self.error("write `intro(name) { ... }` to introduce a named binder"));
            }
            self.refuse_cast_type_binder(&name)?;
            self.expect(Token::LParen)?;
            let parameter =
                self.parse_grouped_argument(|parser| parser.expect_ident("induction parameter"))?;
            self.expect(Token::RParen)?;
            self.expect(Token::Semicolon)?;
            if self.names.contains(NameKind::InductionHypothesis, &name) {
                return Err(
                    self.error("induction hypothesis was already introduced in this proof scope")
                );
            }
            self.names
                .set_scoped(NameKind::InductionHypothesis, &name, true);
            return Ok(ProofTactic::Induct {
                parameter,
                hypothesis: name,
            });
        }
        if self.peek_ident() == Some("step") {
            self.position += 1;
            self.expect(Token::LParen)?;
            if self.peek() == Some(&Token::RParen) {
                let CallOutputPattern::Named(bindings) = output else {
                    return Err(self.error("step outputs require named bindings: write `let { result: name } = step()`"));
                };
                let [(binder, name)] = bindings.as_slice() else {
                    return Err(self.error(
                        "`step()` has one value output: write `let { result: name } = step()`",
                    ));
                };
                if binder != "result" {
                    return Err(self.error("`step()` has only the `result` output"));
                }
                let name = name.clone();
                // A result is a proof binder: it hides an earlier proof
                // binding of its name. Contract and theorem names stay
                // reserved, and a C variable cannot be hidden.
                if self.names.contains_any(NameKind::INTEGERS, &name) {
                    return Err(
                        self.error(format!("step result name `{name}` is already in scope"))
                    );
                }
                self.bind_proof_name(&name, false)?;
                self.position += 1;
                return self.parse_step_proof(ProofTactic::StepBind(name));
            }
            if self.peek() == Some(&Token::LBrace) {
                return Err(self.error(
                    "`step({ ... })` is retired: name the function or contract the map fills in, `step(callee, { ... })`",
                ));
            }
            let step = self.parse_named_call_step(Some(output))?;
            self.expect(Token::RParen)?;
            return self.parse_step_proof(step);
        }
        if let Some(name) = self.peek_ident()
            && self.tactic_names.contains(name)
            && self.peek_next() == Some(&Token::LParen)
        {
            let application = self.parse_call_binder_transport(Some(output), true)?;
            return self.parse_step_proof(ProofTactic::UserTactic(application));
        }
        if self.peek_ident() == Some("unfold") {
            let CallOutputPattern::Named(bindings) = output else {
                return Err(self.error(
                            "resource unfold outputs require a labeled pattern: `let { slot: name } = unfold(resource)`",
                        ));
            };
            self.position += 1;
            self.expect(Token::LParen)?;
            let target = self.parse_grouped_argument(Self::parse_owned_resource_target)?;
            self.expect(Token::RParen)?;
            let target = self.hidden_binder(&target).unwrap_or(target);
            self.expect(Token::Semicolon)?;
            return self.bind_unfold_outputs(target, bindings);
        }
        if !matches!(self.peek_ident(), Some("fold" | "create")) {
            return self.parse_point_let(output);
        }
        let CallOutputPattern::Single(name) = output else {
            return Err(self.error(
                        "resource construction requires one result name: `let name = fold(resource, { ... })`",
                    ));
        };
        let create = self.peek_ident() == Some("create");
        self.position += 1;
        self.expect(Token::LParen)?;
        self.parse_fold(Some(name), create)
    }

    /// `let name = <point>;` after its `=`: names a program point until the
    /// end of the block. `at(name, ...)` then reads that point, exactly as
    /// if it were written there.
    fn parse_point_let(&mut self, output: CallOutputPattern) -> Result<ProofTactic, ClickError> {
        let CallOutputPattern::Single(name) = output else {
            return Err(self
                .error("a point name is one identifier: write `let name = statement(i).entry;`"));
        };
        if self.names.is_program_variable(&name) {
            return Err(self.error(format!(
                "`{name}` names a C variable here; choose another name for the point"
            )));
        }
        let point = self.parse_program_point_ref()?;
        self.expect(Token::Semicolon)?;
        self.names.bind_point_alias(name.clone(), point.clone());
        Ok(ProofTactic::PointLet { name, point })
    }

    #[inline(never)]
    fn bind_unfold_outputs(
        &mut self,
        mut target: ResourceClause,
        bindings: Vec<(String, String)>,
    ) -> Result<ProofTactic, ClickError> {
        let mut labels = BTreeSet::new();
        let mut names = BTreeSet::new();
        for (label, name) in &bindings {
            if !labels.insert(label) || !names.insert(name) {
                return Err(
                    self.error("duplicate label or binding name in `unfold` output pattern")
                );
            }
        }
        let witnesses = match &mut target {
            ResourceClause::Named { binding, resource } => {
                // A child keeps its parent's clause as a placeholder until
                // its actual resource arguments are known.
                let family = if binding.unnamed {
                    match resource.as_ref() {
                        ResourceClause::Declared { name, .. } => Some(name.clone()),
                        _ => None,
                    }
                } else {
                    let (root, _) = binding.name.split_once('.').unwrap_or((&binding.name, ""));
                    self.names
                        .resource_bindings
                        .get(root)
                        .and_then(|(_, family)| {
                            self.resource_path_family(family, &binding.children)
                        })
                        .map(str::to_owned)
                };
                let declared_witnesses = family
                    .as_ref()
                    .and_then(|family| self.declared_resource_witnesses.get(family));
                let (witnesses, members): (Vec<_>, Vec<_>) =
                    bindings.into_iter().partition(|(label, _)| {
                        declared_witnesses.is_some_and(|names| names.contains(label))
                    });
                binding.child_bindings = Some(
                    self.bind_resource_child_names(
                        resource,
                        family.as_deref(),
                        members,
                        true,
                        binding.from_call,
                    )?
                    .into(),
                );
                if witnesses.is_empty() {
                    return Ok(ProofTactic::UnfoldResource(target));
                }
                witnesses
            }
            ResourceClause::Declared { .. } => bindings,
            _ => return Err(self.error("resource unfold outputs require a declared resource")),
        };
        for (_, name) in &witnesses {
            self.bind_proof_name(name, false)?;
            self.names.insert(NameKind::ProofBinder, name.clone());
        }
        Ok(ProofTactic::UnfoldWitnesses {
            resource: target,
            names: witnesses,
        })
    }

    /// `fold(resource, { field: value, slot: child })` after its opening
    /// parenthesis. `let name = fold(...)` binds the instance to `name`. A
    /// resource whose every field is hidden is folded without a name,
    /// `fold(pair(p), { first: c });`, under the binder it is held by.
    #[inline(never)]
    fn parse_fold(
        &mut self,
        name: Option<String>,
        create: bool,
    ) -> Result<ProofTactic, ClickError> {
        enum Target {
            Indexed(Box<IteratedTarget>),
            Held(ResourceClause),
            Construction(ResourceClause),
        }

        let target = self.parse_grouped_argument(|parser| {
            if !create && name.is_none() && parser.indexed_resource_target_follows() {
                return parser.parse_iterated_target().map(Target::Indexed);
            }
            if name.is_some()
                || parser
                    .peek_ident()
                    .is_some_and(|resource| parser.is_hidden_record(resource))
            {
                return parser
                    .parse_resource_target(ResourceAccessMode::Own)
                    .map(Target::Construction);
            }
            parser.parse_owned_resource_target().map(Target::Held)
        })?;
        let resource = match target {
            Target::Indexed(target) => {
                self.expect(Token::RParen)?;
                self.expect(Token::Semicolon)?;
                return Ok(ProofTactic::Iterated(IteratedTactic::Fold(target)));
            }
            Target::Held(resource) => {
                self.expect(Token::RParen)?;
                return self.parse_step_proof(if create {
                    ProofTactic::CreateResource(resource)
                } else {
                    ProofTactic::FoldResource(resource)
                });
            }
            Target::Construction(resource) => resource,
        };
        self.parse_fold_construction(name, resource, create)
    }

    fn parse_fold_construction(
        &mut self,
        name: Option<String>,
        resource: ResourceClause,
        create: bool,
    ) -> Result<ProofTactic, ClickError> {
        let tactic = if create { "create" } else { "fold" };
        let ResourceClause::Declared {
            name: resource_name,
            ..
        } = &resource
        else {
            return Err(self.error(format!(
                "{tactic} construction requires a declared resource"
            )));
        };
        let unnamed = name.is_none();
        let (name, identity) = if let Some(name) = name {
            if self.names.contains_any(NameKind::VALUES, &name)
                || self.specification_binding_kind(&name).is_some()
            {
                return Err(self.error(format!(
                    "{tactic} result conflicts with a C or pure binding"
                )));
            }
            self.bind_proof_name(&name, true)?;
            let identity =
                if let Some((identity, previous)) = self.names.resource_bindings.get(&name) {
                    if previous != resource_name && !self.child_slot_identities.contains(identity) {
                        return Err(self
                            .error(format!("{tactic} result changes the named resource family")));
                    }
                    *identity
                } else {
                    crate::kernel::ResourceBinder::Instance(self.fresh_instance_identity())
                };
            (name, identity)
        } else if let Some(ResourceClause::Named { binding, .. }) = self.hidden_binder(&resource) {
            (binding.name, binding.identity)
        } else {
            (
                crate::surface::printing::format_resource_call(&resource),
                crate::kernel::ResourceBinder::Instance(self.fresh_instance_identity()),
            )
        };
        let declared = self
            .declared_resource_fields
            .get(resource_name)
            .cloned()
            .unwrap_or_default();
        let mut fields = Vec::new();
        let mut children = Vec::new();
        if self.peek() == Some(&Token::Comma) {
            self.position += 1;
            self.expect(Token::LBrace)?;
            let mut entries = BTreeSet::new();
            while self.peek() != Some(&Token::RBrace) {
                let key = self.expect_ident("resource field or child slot")?;
                if !entries.insert(key.clone()) {
                    return Err(self.error(format!("duplicate {tactic} entry `{key}`")));
                }
                self.expect(Token::Colon)?;
                let is_child = match self.declared_resource_child_slots.get(resource_name) {
                    Some(slots) => slots.contains_key(&key),
                    // For a later declaration, read a bare resource binding
                    // as a child selection. Declaration expansion checks
                    // that the key names a child of the declared family.
                    None => self.peek_ident().is_some_and(|name| {
                        matches!(self.peek_next(), Some(Token::Comma | Token::RBrace))
                            && self.names.resource_bindings.contains_key(name)
                            && !self.names.is_program_variable(name)
                    }),
                };
                if is_child {
                    children.push((key, self.expect_resource_path()?));
                } else {
                    let value = self.parse_contract_expression()?;
                    let value = if declared.iter().any(|field| {
                        field.name() == key && field.click_type() == &ClickType::Integer
                    }) {
                        self.at_integer_position(value)
                    } else {
                        value
                    };
                    fields.push((key, value));
                }
                if self.peek() != Some(&Token::Comma) {
                    break;
                }
                self.position += 1;
            }
            self.expect(Token::RBrace)?;
        } else if self.peek() != Some(&Token::RParen) {
            return Err(self.error(format!("expected a single {tactic} input map or `)`")));
        }
        let child_bindings =
            self.bind_resource_child_names(&resource, None, children, false, false)?;
        self.fill_hidden_fold_fields(&declared, &child_bindings, &mut fields);
        if self.peek() == Some(&Token::Comma) {
            return Err(self.error(format!(
                "{tactic} takes one map containing both fields and child slots"
            )));
        }
        self.expect(Token::RParen)?;
        let binding = ResourceInstanceBinding {
            unnamed,
            name: name.clone(),
            identity,
            children: vec![],
            schema: None,
            fields: None,
            fold_fields: None,
            child_bindings: Some(Vec::new().into()),
            from_call: false,
        };
        let target = ResourceClause::Named {
            binding: binding.clone(),
            resource: Box::new(resource.clone()),
        };
        if unnamed {
            self.names
                .set_unnamed_instance_target(binding.instance()?, target);
        } else {
            self.names
                .bind_instance(name.clone(), (identity, resource_name.clone()));
            self.names.set_instance_target(name, target);
        }
        // Like any fold, a construction may prove the body facts it leaves
        // open with `by` or `requires` entries.
        let operation = if create {
            ProofTactic::CreateResource
        } else {
            ProofTactic::FoldResource
        };
        self.parse_step_proof(operation(ResourceClause::Named {
            binding: ResourceInstanceBinding {
                fold_fields: Some(fields),
                child_bindings: Some(child_bindings.into()),
                from_call: false,
                ..binding
            },
            resource: Box::new(resource),
        }))
    }

    /// A hidden field `slot.field` is the field of the child bound to
    /// `slot`, so a fold supplies it from that child and the proof never
    /// writes it.
    #[inline(never)]
    fn fill_hidden_fold_fields(
        &self,
        declared: &[ResourceFieldDefinition],
        child_bindings: &[(String, String, InstanceId)],
        fields: &mut Vec<(String, SyntaxTerm)>,
    ) {
        for field in declared {
            let Some((slot, child_field)) = field.name.split_once('.') else {
                continue;
            };
            if fields.iter().any(|(name, _)| name == &field.name) {
                continue;
            }
            let Some((_, child, identity)) =
                child_bindings.iter().find(|(bound, _, _)| bound == slot)
            else {
                continue;
            };
            let mut path = child.split('.');
            let root = path.next().expect("a child path has a root");
            let Some((_, family)) = self.names.resource_bindings.get(root) else {
                continue;
            };
            fields.push((
                field.name.clone(),
                SyntaxTerm::ResourceField(ResourceFieldAccess {
                    owner: root.to_owned(),
                    resource_name: family.clone(),
                    identity: (*identity).into(),
                    children: path.map(str::to_owned).collect(),
                    field: child_field.to_string(),
                    field_index: 0,
                    click_type: None,
                    point_scope: crate::surface::PointScope::Lexical,
                }),
            ));
        }
    }

    fn fact_shape<'a>(&'a self, proposition: &'a SyntaxProposition) -> &'a SyntaxProposition {
        if let SyntaxProposition::Value(SyntaxTerm::Binding(name)) = proposition
            && let Some(shape) = self.names.fact_names.get(name)
        {
            return shape;
        }
        proposition
    }

    /// Parse the source before adding any of the output names to scope.
    #[inline(never)]
    fn parse_obtain(&mut self, names: Vec<String>) -> Result<ProofTactic, ClickError> {
        self.expect(Token::LParen)?;
        let proposition = self.parse_proposition()?;
        self.expect(Token::RParen)?;
        self.expect(Token::Semicolon)?;
        let shape = self.fact_shape(&proposition).clone();
        let mut source = match &shape {
            SyntaxProposition::At { proposition, .. } => proposition.as_ref(),
            proposition => proposition,
        };
        let mut bindings = Vec::with_capacity(names.len());
        let previous_integer_context = self.integer_literal_context;
        for name in names {
            let (click_type, body) = match source {
                SyntaxProposition::Exists {
                    click_type, body, ..
                } => (Some(click_type.clone()), body.as_ref()),
                SyntaxProposition::RangeAny { body, .. } => (None, body.as_ref()),
                _ => return Err(self.error(
                    "`obtain` needs an existential proposition with at least one binder per output",
                )),
            };
            self.refuse_cast_type_binder(&name)?;
            if self.names.contains(NameKind::ProofBinder, &name) {
                return Err(self.error(format!("`{name}` is already in scope")));
            }
            self.bind_proof_name(&name, false)?;
            let integer = click_type == Some(ClickType::Integer);
            self.names
                .set_scoped(NameKind::ContractBinding, &name, !integer);
            self.names.set_scoped(NameKind::IntegerLet, &name, integer);
            self.names.insert(NameKind::ProofBinder, name.clone());
            bindings.push((name, click_type));
            source = body;
        }
        self.integer_literal_context = previous_integer_context;
        Ok(ProofTactic::LetSatisfy(ProofLetSatisfy {
            bindings,
            proposition,
        }))
    }

    #[inline(never)]
    fn parse_all_proof_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        // Descend into arm-leading conjunctions on an explicit stack. Each
        // deferred arm has its own lexical scope and may have a script tail.
        let mut parents = Vec::new();
        let mut arms = Vec::new();
        self.expect(Token::LBrace)?;
        loop {
            if self.peek() == Some(&Token::RBrace) {
                self.expect(Token::RBrace)?;
                if arms.len() < 2 {
                    return Err(self.error("`all` needs at least two conjunct proofs"));
                }
                self.skip_redundant_semicolon();
                let nested = ProofTactic::All(ProofAll { arms });
                let Some((outer, proposition, open, start, scope, names, values)) = parents.pop()
                else {
                    return Ok(nested);
                };
                self.proof_nesting -= 1;
                arms = outer;
                let mut tactics = vec![nested];
                let mut starts = vec![start];
                while self.peek() != Some(&Token::RBrace) {
                    let position = self.position;
                    tactics.push(self.parse_proof_tactic()?);
                    starts.push(self.positions[position].clone());
                }
                self.record_proof_block(open, starts);
                self.expect(Token::RBrace)?;
                self.names.end(scope);
                self.names.replace(NameKind::ProofBinder, names);
                self.loop_proof_value_names = values;
                arms.push(ProofAllArm {
                    proposition,
                    tactics,
                });
            } else {
                let proposition = self.parse_proposition()?;
                self.expect(Token::FatArrow)?;
                if matches!(self.tokens.get(self.position..self.position + 2),
                    Some([Token::LBrace, Token::Ident(name)]) if name == "all")
                {
                    if self.proof_nesting > STRUCTURAL_NESTING_LIMIT {
                        return Err(self.error(format!(
                            "structural proof nesting exceeds Click's supported depth of {STRUCTURAL_NESTING_LIMIT}"
                        )));
                    }
                    parents.push((
                        std::mem::take(&mut arms),
                        proposition,
                        self.positions[self.position].clone(),
                        self.positions[self.position + 1].clone(),
                        self.names.scope(),
                        self.names.take(NameKind::ProofBinder),
                        self.loop_proof_value_names.clone(),
                    ));
                    self.proof_nesting += 1;
                    self.position += 2;
                    self.expect(Token::LBrace)?;
                    continue;
                }
                let tactics = self.parse_possibly_empty_tactic_block()?;
                arms.push(ProofAllArm {
                    proposition,
                    tactics,
                });
            }
            if self.peek() == Some(&Token::Comma) {
                self.position += 1;
            }
        }
    }

    /// `have P;`, `have P by close();` or `have P by { ... }`, after the word
    /// `have`. Out of line: the tactic dispatcher that calls it is on the
    /// recursive proof-parsing path and keeps none of this in its frame.
    #[inline(never)]
    fn parse_have_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        // `have name: P` names the fact for the rest of the block: a later
        // step may cite it as `name` where it would restate `P`. `name:` is
        // never the start of a proposition.
        let name = if let (Some(Token::Ident(name)), Some(Token::Colon)) =
            (self.peek(), self.peek_next())
        {
            let name = name.clone();
            self.refuse_fact_name_in_scope(&name)?;
            self.position += 2;
            Some(name)
        } else {
            None
        };
        if let Some(name) = &name {
            self.names.fact_names_being_proved.insert(name.clone());
        }
        let have = self.parse_have_after_name();
        if let Some(name) = &name {
            self.names.fact_names_being_proved.remove(name);
        }
        let mut have = have?;
        if let (Some(name), ProofTactic::Have(have)) = (name, &mut have) {
            have.name = Some(name.clone());
            self.names.ended_fact_names.remove(&name);
            let shape = self.fact_shape(&have.proposition).clone();
            let previous = self.names.fact_names.insert(name.clone(), shape);
            self.names.undo.push(ShadowRestore::Fact { name, previous });
        }
        Ok(have)
    }

    /// A fact name is read only where a proposition stands, but a value
    /// spelled the same would read as a proposition there too (a `bool`), so
    /// a name that already binds anything visible is refused.
    fn refuse_fact_name_in_scope(&self, name: &str) -> Result<(), ClickError> {
        self.refuse_bool_literal_binder(name)?;
        if self.names.fact_names.contains_key(name)
            || self.names.fact_names_being_proved.contains(name)
            || self.names.is_bound(name)
        {
            return Err(self.error(format!(
                "`have {name}: ...` names a fact `{name}`, but `{name}` already names something in scope; choose another name"
            )));
        }
        Ok(())
    }

    /// `have P ...` after any `name:`.
    fn parse_have_after_name(&mut self) -> Result<ProofTactic, ClickError> {
        let proposition = self.parse_proposition()?;
        // A `have` states a fact at the current point, so an omitted
        // proof is `close()` here; it never executes C to reach the fact.
        if self.peek() == Some(&Token::Semicolon) {
            self.position += 1;
            return Ok(ProofTactic::Have(ProofHave {
                name: None,
                proposition,
                proof: have_proof_as_written_in_full(SourceProof::Tactic(SmartTactic::Solve)),
            }));
        }
        // `have P by close();` proves the fact where it is stated: with no C
        // to run toward the fact, it is the same `close()`.
        let binder_scope = self.loop_proof_value_names.clone();
        self.remember_loop_goal_binders(&proposition);
        let proof = self.parse_by_clause();
        self.loop_proof_value_names = binder_scope;
        let proof = proof?;
        self.skip_redundant_semicolon();
        // `have P;`, `have P by close();` and `have P by { close(); }` are
        // one proof step. They are one syntax tree too, so every
        // consumer proves and reports them the same way.
        Ok(ProofTactic::Have(ProofHave {
            name: None,
            proposition,
            proof: have_proof_as_written_in_full(proof),
        }))
    }

    // Conjunction spines do not retain the larger frames for loop, resource,
    // and leaf syntax at every child-proof level.
    #[inline(never)]
    fn parse_other_proof_tactic(&mut self, name: String) -> Result<ProofTactic, ClickError> {
        if name == "have" {
            return self.parse_have_tactic();
        }
        if name == "with" {
            self.expect(Token::LParen)?;
            let resource = self.parse_grouped_argument(|parser| {
                if parser.indexed_resource_target_follows() {
                    return parser.parse_iterated_target().map(OpenTarget::Iterated);
                }
                let resource = if parser.starts_named_resource_target() {
                    parser.parse_owned_resource_target()?
                } else {
                    parser.parse_declared_resource_call()?
                };
                Ok(OpenTarget::Composite(
                    parser.hidden_binder(&resource).unwrap_or(resource),
                ))
            })?;
            self.expect(Token::RParen)?;
            let tactics = self.parse_possibly_empty_tactic_block()?;
            if self.peek_ident() == Some("by") {
                return Err(self.error(
                    "`with` takes no trailing `by`; prove the closing fact with `have` inside the block",
                ));
            }
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::Open(ProofOpen {
                resource,
                tactics,
                deferred_tail: None,
            }));
        }
        if name == "cases" {
            let ensuring = self.parse_optional_join_interface()?;
            // One arm per disjunct, each naming the disjunct it assumes:
            // `cases { A => { ... } B => { ... } }`. The arms' disjunction,
            // grouped left to right, must be an available fact.
            self.expect(Token::LBrace)?;
            let mut arms = Vec::new();
            while self.peek() != Some(&Token::RBrace) {
                let assumption = self.parse_proposition()?;
                self.expect(Token::FatArrow)?;
                let tactics = self.parse_possibly_empty_tactic_block()?;
                arms.push(ProofCaseArm::new(assumption, tactics));
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
            }
            self.expect(Token::RBrace)?;
            if arms.len() < 2 {
                return Err(self.error("`cases` needs one arm for each disjunct, at least two"));
            }
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::Cases(
                ProofCases::new(arms).with_ensuring(ensuring),
            ));
        }
        if name == "match" {
            let scrutinee = self.parse_contract_expression()?;
            // Arms that end in different states name what the rejoined
            // proof keeps, as a `branch` does.
            let ensuring = self.parse_optional_join_interface()?;
            self.expect(Token::LBrace)?;
            if self.starts_package_pattern() {
                return self.parse_package_proof(scrutinee, ensuring);
            }
            let model = match &scrutinee {
                SyntaxTerm::ResourceField(access) if access.children.is_empty() => self
                    .resource_field_indices
                    .get(&(access.resource_name.clone(), access.field.clone()))
                    .and_then(|&index| {
                        self.declared_resource_fields
                            .get(&access.resource_name)?
                            .get(index)
                    })
                    .and_then(|field| Self::pattern_type(&field.click_type)),
                SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
                    self.names.arm_binding_types.get(name).cloned()
                }
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => self.names.arm_binding_types.get(name.as_str()).cloned(),
                _ => None,
            };
            let mut arms = Vec::new();
            while self.peek() != Some(&Token::RBrace) {
                // A tuple pattern, `(a, b) => { ... }` (`design/tuples.md`).
                let tuple_pattern = self.peek() == Some(&Token::LParen);
                let (type_name, variant) = if tuple_pattern {
                    let name = crate::surface::tuples::type_name(self.tuple_pattern_arity()?);
                    (name.clone(), name)
                } else {
                    let type_name = self.expect_ident("match pattern datatype")?;
                    self.expect(Token::ColonColon)?;
                    (type_name, self.expect_ident("match pattern variant")?)
                };
                let mut bindings = Vec::new();
                let mut binding_names = BTreeSet::new();
                if self.peek() == Some(&Token::LParen) {
                    self.position += 1;
                    while self.peek() != Some(&Token::RParen) {
                        let binding = self.expect_ident("match pattern binding")?;
                        if !binding_names.insert(binding.clone()) {
                            return Err(self.error(format!("duplicate match binding `{binding}`")));
                        }
                        bindings.push(binding);
                        if self.peek() != Some(&Token::Comma) {
                            break;
                        }
                        self.position += 1;
                    }
                    self.expect(Token::RParen)?;
                }
                self.expect(Token::FatArrow)?;
                let scope = self.names.scope();
                for name in &bindings {
                    self.names.shadow_outer_value(name);
                    self.names.set_scoped(NameKind::ContractBinding, name, true);
                }
                // A proof arm's struct-pointer binding is a memory base in the
                // arm body exactly as a resource arm's is (package A5), so the
                // arm's bindings get their declared types here too. Without
                // this, `id->word` in the body resolves against no layout and
                // lowers as a width-unknown load, which reads a different cell
                // from the `p->word` the same arm's `fact p == id` identifies
                // it with.
                let value_scope = self.loop_proof_value_names.clone();
                for binding in &bindings {
                    self.bind_proof_name(binding, false)?;
                }
                self.bind_arm_binding_types(&type_name, &variant, &bindings, model.as_ref());
                self.bind_program_payloads(
                    &scrutinee,
                    &variant,
                    bindings.iter().map(|name| Some(name.as_str())),
                );
                let tactics = self.parse_possibly_empty_tactic_block();
                self.names.end(scope);
                self.loop_proof_value_names = value_scope;
                arms.push(ProofInductionArm {
                    type_name,
                    variant,
                    bindings,
                    tactics: tactics?,
                });
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
            }
            self.expect(Token::RBrace)?;
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::Match(std::sync::Arc::new(ProofMatch {
                scrutinee,
                ensuring,
                arms,
            })));
        }
        if name == "branch" {
            let ensuring = self.parse_optional_join_interface()?;
            self.expect(Token::LBrace)?;
            if self.peek_ident() == Some("default")
                || matches!(
                    self.peek(),
                    Some(
                        Token::Number(_)
                            | Token::UInt32Number(_)
                            | Token::UnsuffixedInt64(_)
                            | Token::Minus
                    )
                )
            {
                let mut labels = BTreeSet::new();
                let mut arms = Vec::new();
                while self.peek() != Some(&Token::RBrace) {
                    let label = if self.peek_ident() == Some("default") {
                        self.position += 1;
                        None
                    } else {
                        let negative = self.peek() == Some(&Token::Minus);
                        self.position += usize::from(negative);
                        let magnitude = match self.next() {
                            Some(Token::Number(value) | Token::UInt32Number(value)) => {
                                i64::from(value)
                            }
                            Some(Token::UnsuffixedInt64(value)) => value,
                            _ => {
                                return Err(self
                                    .error("switch `branch` needs an integer label or `default`"));
                            }
                        };
                        let value = if negative { -magnitude } else { magnitude };
                        if !(i64::from(i32::MIN)..=i64::from(u32::MAX)).contains(&value) {
                            return Err(self
                                .error("switch `branch` label is outside the 32-bit case range"));
                        }
                        Some(value)
                    };
                    if !labels.insert(label.map(|value| value as u32)) {
                        return Err(self.error(format!(
                            "duplicate `branch` arm `{}`",
                            label.map_or_else(|| "default".to_string(), |value| value.to_string())
                        )));
                    }
                    self.expect(Token::FatArrow)?;
                    arms.push(ProofSwitchArm {
                        label,
                        tactics: self.parse_possibly_empty_tactic_block()?,
                    });
                    if self.peek() == Some(&Token::Comma) {
                        self.position += 1;
                    }
                }
                self.expect(Token::RBrace)?;
                if !labels.contains(&None) {
                    return Err(self.error("switch `branch` needs a `default` arm"));
                }
                self.skip_redundant_semicolon();
                return Ok(ProofTactic::SwitchBranch(std::sync::Arc::new(
                    ProofSwitchBranch { ensuring, arms },
                )));
            }
            let mut then_tactics = None;
            let mut else_tactics = None;
            while self.peek() != Some(&Token::RBrace) {
                let arm = self.expect_ident("`true` or `false`")?;
                let slot = match arm.as_str() {
                    "true" => &mut then_tactics,
                    "false" => &mut else_tactics,
                    _ => {
                        return Err(self
                            .error(format!("`branch` arms are `true` and `false`, got `{arm}`")));
                    }
                };
                if slot.is_some() {
                    return Err(self.error(format!("duplicate `branch` arm `{arm}`")));
                }
                self.expect(Token::FatArrow)?;
                *slot = Some(self.parse_possibly_empty_tactic_block()?);
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
            }
            self.expect(Token::RBrace)?;
            let (Some(then_tactics), Some(else_tactics)) = (then_tactics, else_tactics) else {
                return Err(self.error("`branch` needs both a `true` and a `false` arm"));
            };
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::Branch(ProofBranch {
                ensuring,
                then_tactics,
                else_tactics,
            }));
        }
        if name == "outcomes" {
            let ensuring = self.parse_optional_join_interface()?;
            // `outcomes { returned => { ... } threw => { ... } }`: one arm per
            // way the call can end, in either order, as `match` arms are.
            self.expect(Token::LBrace)?;
            let mut returned_tactics = None;
            let mut threw_tactics = None;
            let mut payload_bindings = [None, None];
            while self.peek() != Some(&Token::RBrace) {
                let arm = self.expect_ident("`returned` or `threw`")?;
                let (index, slot) = match arm.as_str() {
                    "returned" => (0, &mut returned_tactics),
                    "threw" => (1, &mut threw_tactics),
                    _ => {
                        return Err(self.error(format!(
                            "`outcomes` arms are `returned` and `threw`, got `{arm}`"
                        )));
                    }
                };
                if slot.is_some() {
                    return Err(self.error(format!("duplicate `outcomes` arm `{arm}`")));
                }
                let binding = if self.peek() == Some(&Token::LParen) {
                    self.expect(Token::LParen)?;
                    let name = self.expect_ident("call payload name")?;
                    self.refuse_cast_type_binder(&name)?;
                    self.refuse_fact_name_in_scope(&name)?;
                    self.expect(Token::RParen)?;
                    Some(name)
                } else {
                    None
                };
                self.expect(Token::FatArrow)?;
                let scope = self.names.scope();
                let value_scope = self.loop_proof_value_names.clone();
                if let Some(name) = &binding {
                    self.bind_proof_name(name, false)?;
                    self.names.set_scoped(NameKind::ContractBinding, name, true);
                }
                let tactics = self.parse_possibly_empty_tactic_block();
                self.names.end(scope);
                self.loop_proof_value_names = value_scope;
                *slot = Some(tactics?);
                payload_bindings[index] = binding;
                if self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                }
            }
            self.expect(Token::RBrace)?;
            let (Some(returned_tactics), Some(threw_tactics)) = (returned_tactics, threw_tactics)
            else {
                return Err(self.error("`outcomes` needs both a `returned` and a `threw` arm"));
            };
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::CallOutcomes(ProofCallOutcomes {
                ensuring,
                payload_bindings,
                returned_tactics,
                threw_tactics,
            }));
        }
        if name == "loop" {
            let label = match self.peek_ident() {
                Some("as") => {
                    return Err(self.error("write a named loop as `loop name { ... }`"));
                }
                Some("diverges" | "ensuring") | None => None,
                Some(_) => {
                    let label = self.expect_ident("loop label")?;
                    self.refuse_cast_type_binder(&label)?;
                    Some(label)
                }
            };
            // A loop has no signature, so its `diverges` marker sits on the
            // head, where the signature marker sits for a function.
            let diverges = if self.peek_ident() == Some("diverges") {
                self.position += 1;
                true
            } else {
                false
            };
            let ensuring = self.parse_optional_join_interface()?;
            self.expect(Token::LBrace)?;
            let mut items = Vec::new();
            let mut resources = Vec::new();
            let mut decreases = None;
            let mut initialize_proof = None;
            let mut preserve_proof = None;
            let mut otherwise_proof = None;
            let enclosing_name_context = self.loop_name_context.take();
            // The loop's pass count, an Integer, is in scope in its clauses
            // and proofs, so a comparison with it reads its other side as an
            // Integer, as one with a population count does.
            // A program binding of that name is `program::iterations`.
            let iterations_was_bound = self.names.contains(
                NameKind::IntegerParameter,
                crate::surface::LOOP_ITERATIONS_NAME,
            );
            self.names.insert(
                NameKind::IntegerParameter,
                crate::surface::LOOP_ITERATIONS_NAME.to_string(),
            );
            self.loop_block_depth += 1;
            while self.peek() != Some(&Token::RBrace) {
                self.loop_name_context = Some(format!(
                    "loop {} clause",
                    self.peek_ident().unwrap_or("specification")
                ));
                // A loop declares resources exactly as a contract does. They
                // bound the body's authority and the loop's write footprint,
                // so they are region declarations rather than proof items.
                if self.peek_ident() == Some("if") {
                    self.position += 1;
                    let condition = self.parse_proposition()?;
                    self.expect(Token::LBrace)?;
                    let start = resources.len();
                    while self.peek() != Some(&Token::RBrace) {
                        let access = match self.expect_ident("conditional loop resource assertion")?.as_str() {
                            "owns" => ResourceAccessMode::Own,
                            "views" => ResourceAccessMode::View,
                            _ => return Err(self.error("conditional loop contracts accept `owns` or `views` resource assertions")),
                        };
                        if self.peek_ident().is_some()
                            && self.tokens.get(self.position + 1) == Some(&Token::Colon)
                        {
                            return Err(self.error("conditional loop resource binders are not supported; use an unnamed `owns` or `views` assertion"));
                        }
                        let resource = self.parse_resource_target(access)?;
                        self.expect(Token::Semicolon)?;
                        resources.push(ResourceClause::Conditional {
                            condition: condition.clone(),
                            resource: Box::new(resource),
                        });
                    }
                    self.expect(Token::RBrace)?;
                    if resources.len() == start {
                        return Err(self.error(
                            "conditional loop contract must contain an `owns` or `views` assertion",
                        ));
                    }
                    continue;
                }
                if self.peek_ident() == Some("owns") {
                    self.position += 1;
                    let resource = self.parse_loop_resource_binding()?;
                    self.expect(Token::Semicolon)?;
                    if let ResourceClause::Named { binding, .. } = &resource
                        && resources.iter().any(|existing| {
                            matches!(existing, ResourceClause::Named { binding: other, .. }
                                if other.name == binding.name)
                        })
                    {
                        return Err(self
                            .error(format!("duplicate loop resource binder `{}`", binding.name)));
                    }
                    resources.push(resource);
                    continue;
                }
                if self.peek_ident() == Some("views") {
                    self.position += 1;
                    let resource = self.parse_resource_target(ResourceAccessMode::View)?;
                    self.expect(Token::Semicolon)?;
                    resources.push(resource);
                    continue;
                }
                if self.peek_ident() == Some("decreases") {
                    self.position += 1;
                    if decreases.is_some() {
                        return Err(self.error("duplicate loop `decreases` clause"));
                    }
                    if diverges {
                        return Err(self.error(format!(
                            "{} is declared `diverges` and cannot also carry a `decreases` clause",
                            loop_clause_description(label.as_deref())
                        )));
                    }
                    decreases = Some(self.parse_termination_measure()?);
                    self.expect(Token::Semicolon)?;
                    continue;
                }
                if self.peek_ident() == Some("initialize") {
                    self.proof_clause_owner = self.here();
                    self.position += 1;
                    if initialize_proof.is_some() {
                        return Err(self.error("duplicate `initialize` proof"));
                    }
                    initialize_proof = Some(self.parse_loop_phase_proof(&items)?);
                    continue;
                }
                if self.peek_ident() == Some("preserve") {
                    return Err(self.error("the loop phase is now `maintain by ...`"));
                }
                if self.peek_ident() == Some("maintain") {
                    self.proof_clause_owner = self.here();
                    self.position += 1;
                    if preserve_proof.is_some() {
                        return Err(self.error("duplicate `maintain` proof"));
                    }
                    preserve_proof = Some(self.parse_loop_phase_proof(&items)?);
                    continue;
                }
                if self.peek_ident() == Some("otherwise") {
                    let owner = self.here();
                    self.position += 1;
                    if otherwise_proof.is_some() {
                        return Err(self.error("duplicate `otherwise` block"));
                    }
                    let start = self.here();
                    otherwise_proof = Some(SourceProof::Script(
                        self.parse_possibly_empty_tactic_block()?,
                    ));
                    self.record_proof_clause(start, owner);
                    self.skip_redundant_semicolon();
                    continue;
                }
                items.extend(self.parse_region_proof_items()?);
            }
            self.expect(Token::RBrace)?;
            self.skip_redundant_semicolon();
            if items.is_empty() && decreases.is_none() && resources.is_empty() && !diverges {
                return Err(self
                    .error("`loop` block must contain at least one item or a `decreases` clause"));
            }
            // A loop that owns or views a `_Bool` keeps its byte valid, as a
            // contract with the same clause does.
            items.extend(
                resources
                    .iter()
                    .flat_map(object_boolean_facts)
                    .map(|claim| StructuralItem { claim, name: None }),
            );
            self.loop_name_context = enclosing_name_context;
            self.loop_block_depth -= 1;
            if !iterations_was_bound {
                self.names.remove(
                    NameKind::IntegerParameter,
                    crate::surface::LOOP_ITERATIONS_NAME,
                );
            }
            return Ok(ProofTactic::Loop(StructuralClause::from(
                StructuralClauseData {
                    source_occurrence: None,
                    // The actual loop identity is bound from the execution
                    // frontier during check.  This sentinel is never lowered.
                    region: CodeRegion::Loop(usize::MAX),
                    label,
                    decreases,
                    diverges,
                    items,
                    resources,
                    initialize_proof,
                    preserve_proof,
                    otherwise_proof,
                    ensuring,
                    scope: BinderMap::new(),
                    algebraic_scope: Default::default(),
                },
            )));
        }
        self.parse_named_proof_tactic(name)
    }

    fn named_intro(&mut self, name: SurfaceBinder) -> Result<(), ClickError> {
        if let Some(name) = name.written() {
            self.refuse_cast_type_binder(name)?;
        }
        self.names.hide_for_proof_binder(&name, false);
        if let Some(name) = name.written() {
            self.names.ended_fact_names.remove(name);
        }
        Ok(())
    }

    fn parse_intro_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        if self.peek() != Some(&Token::LParen) {
            return Err(self.error("write `intro() { ... }` to introduce the focused goal"));
        }
        self.expect(Token::LParen)?;
        let binder = if self.peek() == Some(&Token::RParen) {
            None
        } else {
            Some(self.parse_grouped_argument(|parser| {
                parser.expect_surface_binder("introduced variable")
            })?)
        };
        self.expect(Token::RParen)?;
        if binder.is_none() && self.peek() != Some(&Token::LBrace) {
            if self.peek_ident() == Some("as") {
                return Err(self.error("write `intro(name) { ... }` to introduce a named binder"));
            }
            return Err(self.error("write `intro() { ... }` to introduce the focused goal"));
        }
        let scope = self.names.scope();
        let old_names = self.names.take(NameKind::ProofBinder);
        let old_implicit = self.implicit_intro;
        self.implicit_intro |= binder.is_none();
        let body = (|| {
            if let Some(name) = binder.as_ref() {
                self.named_intro(name.clone())?;
            }
            self.parse_possibly_empty_tactic_block()
        })();
        self.implicit_intro = old_implicit;
        self.names.end(scope);
        self.names.replace(NameKind::ProofBinder, old_names);
        Ok(ProofTactic::IntroBlock {
            binder,
            body: body?,
        })
    }

    // Keep the large leaf-tactic dispatch frame out of recursive proof-body
    // parsing. Expanded both/if/closure scopes can nest while reading terms.
    #[inline(never)]
    fn parse_named_proof_tactic(&mut self, name: String) -> Result<ProofTactic, ClickError> {
        if self.tactic_names.contains(&name) && self.peek() == Some(&Token::LParen) {
            // The name was consumed by the dispatcher; the application
            // parser reads it again as the tactic it applies.
            self.position -= 1;
            let application = self.parse_call_binder_transport(None, true)?;
            return self.parse_step_proof(ProofTactic::UserTactic(application));
        }
        let tactic = match name.as_str() {
            "step" => {
                self.expect(Token::LParen)?;
                let step = if self.peek() == Some(&Token::RParen) {
                    ProofTactic::Step
                } else if self.peek() == Some(&Token::LBrace) {
                    return Err(self.error(
                    "`step({ ... })` is retired: name the function or contract the map fills in, `step(callee, { ... })`",
                ));
                } else {
                    self.parse_named_call_step(None)?
                };
                self.expect(Token::RParen)?;
                return self.parse_step_proof(step);
            }
            "close_invariants" => {
                return Err(self.error(RETIRED_CLOSE_INVARIANTS));
            }
            "step_until" => {
                self.expect(Token::LParen)?;
                let point = self.parse_grouped_argument(Self::parse_execution_point)?;
                self.expect(Token::RParen)?;
                ProofTactic::ExecuteUntil(point)
            }
            "release_view" => {
                self.expect(Token::LParen)?;
                let resource = self.parse_grouped_argument(|parser| parser.parse_resource_target(ResourceAccessMode::View))?;
                if !matches!(resource, ResourceClause::ViewMemory(_)) {
                    return Err(self.error("release_view requires one memory view"));
                }
                self.expect(Token::RParen)?;
                ProofTactic::ReleaseView(resource)
            }
            "reveal" => {
                self.expect(Token::LParen)?;
                let target = self.parse_grouped_argument(Self::parse_reveal_target)?;
                self.expect(Token::RParen)?;
                ProofTactic::Reveal(target)
            }
            "unfold" => {
                self.expect(Token::LParen)?;
                let tactic = self.parse_unfold_target()?;
                self.expect(Token::RParen)?;
                if self.peek_ident() == Some("using") {
                    return Err(self.error(
                        "`unfold` takes no `using` list; its guards are ordinary proof obligations",
                    ));
                }
                if self.peek_ident() == Some("as") {
                    return Err(self.error(
                        "`unfold` takes no `as` map; name the opened pieces on the left: `let { slot: name } = unfold(resource);`",
                    ));
                }
                tactic
            }
            "apply" => {
                self.expect(Token::LParen)?;
                let target = self.parse_grouped_argument(Self::parse_apply_target)?;
                self.expect(Token::RParen)?;
                if self.peek_ident() == Some("using") {
                    return Err(self.error(match target {
                        ProofTactic::ApplyFact(_) => "implication application takes no `using` list; write `apply(fact)`",
                        _ => "application takes no `using` list; write `apply(name(args))`",
                    }));
                }
                target
            }
            "observe" => {
                self.expect(Token::LParen)?;
                let observation = self.parse_grouped_argument(Self::parse_observation)?;
                self.expect(Token::RParen)?;
                observation
            }
            "witness" => {
                self.expect(Token::LParen)?;
                let mut values = Vec::new();
                while self.peek() != Some(&Token::RParen) {
                    values.push(self.parse_contract_expression()?);
                    if self.peek() != Some(&Token::Comma) {
                        break;
                    }
                    self.position += 1;
                }
                self.expect(Token::RParen)?;
                if values.is_empty() {
                    return Err(self.error("`witness` needs at least one value"));
                }
                ProofTactic::Witness(ProofWitness::new(values))
            }
            "obtain" => return Err(self.error("write `let name = obtain(exists (k: Type) { P });` to name an existential witness")) ,
            "check_termination_local" => {
                self.expect(Token::LParen)?;
                let function = self.parse_termination_function_reference()?;
                self.expect(Token::RParen)?;
                ProofTactic::CheckTerminationLocal(function)
            }
            "check_termination_component" => {
                self.expect(Token::LParen)?;
                let function = self.parse_termination_function_reference()?;
                self.expect(Token::Comma)?;
                let strict = match self.expect_ident("strict or normal")?.as_str() {
                    "strict" => true,
                    "normal" => false,
                    _ => return Err(self.error("expected `strict` or `normal`")),
                };
                self.expect(Token::RParen)?;
                ProofTactic::CheckTerminationComponent { function, strict }
            }
            "check_termination_callbacks" => {
                self.expect_empty_tactic_args(&name)?;
                ProofTactic::CheckTerminationCallbacks
            }
            "finish" => {
                self.expect_empty_tactic_args(&name)?;
                ProofTactic::Finish
            }
            "deduce" | "check_uintn" => {
                self.expect(Token::LParen)?;
                let mut premises = Vec::new();
                while self.peek() != Some(&Token::RParen) {
                    premises.push(self.parse_proposition()?);
                    if self.peek() != Some(&Token::Comma) {
                        break;
                    }
                    self.position += 1;
                }
                self.expect(Token::RParen)?;
                if name == "check_uintn" {
                    ProofTactic::CheckUintn(premises)
                } else {
                    ProofTactic::Deduce(ProofDeduce { premises })
                }
            }
            "close" => {
                let start = self.position - 1;
                self.expect_empty_tactic_args(&name)?;
                if self.peek_ident() == Some("using") {
                    return Err(self.error("write `deduce(P, Q)` to close from selected premises"));
                }
                if self.checked_expansion_closers.contains(&self.positions[start]) {
                    ProofTactic::CloseByFact
                } else {
                    ProofTactic::Close
                }
            }
            "sorry" => {
                self.expect_empty_tactic_args(&name)?;
                if !crate::surface::verification::sorry_is_allowed() {
                    return Err(self.error(
                        "`sorry` is a dev-only proof hole; it parses only under `click verify --allow-sorry` and never verifies in the gate",
                    ));
                }
                ProofTactic::Sorry
            }
            "normalize" => {
                return Err(self.error(
                    "`normalize()` was removed. Use `close()` or `deduce(...)`",
                ));
            }
            "intro" => return self.parse_intro_tactic(),
            "split" | "left" | "right" => {
                return Err(self.error(format!(
                    "`{name}()` is now `close()`, which closes a conjunction whose sides are facts and a disjunction with one side a fact"
                )));
            }
            "enumerate" => {
                self.expect_empty_tactic_args(&name)?;
                ProofTactic::Enumerate
            }
            "rewrite" => {
                self.expect(Token::LParen)?;
                let left = self.parse_contract_expression()?;
                if self.peek() == Some(&Token::EqualEqual) {
                    return Err(self.error("`rewrite` takes two expressions: write `rewrite(x, y)`, not `rewrite(x == y)`"));
                }
                self.expect(Token::Comma)?;
                let right = self.parse_contract_expression()?;
                self.expect(Token::RParen)?;
                ProofTactic::Rewrite(self.specification_comparison(
                    left,
                    ComparisonOperator::Equal,
                    right,
                ))
            }
            "instantiate" => {
                self.expect(Token::LParen)?;
                let quantified = self.parse_proposition()?;
                self.expect(Token::Comma)?;
                let mut arguments = vec![self.parse_contract_expression()?];
                while self.peek() == Some(&Token::Comma) {
                    self.position += 1;
                    arguments.push(self.parse_contract_expression()?);
                }
                self.expect(Token::RParen)?;
                if self.peek_ident() == Some("using") {
                    return Err(self.error("`instantiate` takes no `using` list; prove guards with ordinary `have` steps"));
                }
                ProofTactic::Instantiate {
                    quantified,
                    arguments,
                }
            }
            "destroy" => {
                self.expect(Token::LParen)?;
                let resource = self.parse_grouped_argument(Self::parse_owned_resource_target)?;
                self.expect(Token::RParen)?;
                ProofTactic::DestroyResource(resource)
            }
            "fold" | "create" => {
                self.expect(Token::LParen)?;
                return self.parse_fold(None, name == "create");
            }
            "induct" => return Err(self.error("induction uses `let ih = induct(value);`; follow structural induction with `match value { ... }`")),
            _ if let Some(refusal) = removed_tactic_refusal(&name) => {
                return Err(self.error(refusal));
            }
            _ => return Err(self.error(format!("unknown tactic `{name}`"))),
        };
        self.expect(Token::Semicolon)?;
        Ok(tactic)
    }

    /// A proof `if` uses `then` when an interface precedes its arms.
    fn parse_binary_join_interface(&mut self) -> Result<Option<Vec<ProofAssertion>>, ClickError> {
        let ensuring = self.parse_optional_join_interface()?;
        if ensuring.is_some() {
            self.expect_ident_spelling("then")?;
        } else if self.peek_ident() == Some("then") {
            return Err(
                self.error("`then` requires an `ensuring` interface; start the arm with `{`")
            );
        }
        Ok(ensuring)
    }

    /// An optional `ensuring { fact ...; owns ...; views ...; }` block: what
    /// the state after a join keeps when its arms end in different states.
    fn parse_optional_join_interface(&mut self) -> Result<Option<Vec<ProofAssertion>>, ClickError> {
        if self.peek_ident() != Some("ensuring") {
            return Ok(None);
        }
        self.position += 1;
        self.expect(Token::LBrace)?;
        let mut assertions = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            let kind = self.expect_ident("branch assertion kind")?;
            let assertion = match kind.as_str() {
                "fact" => ProofAssertion::Fact(self.parse_proposition()?),
                "owns" => ProofAssertion::Resource(
                    self.parse_join_interface_resource(ResourceAccessMode::Own)?,
                ),
                "views" => ProofAssertion::Resource(
                    self.parse_join_interface_resource(ResourceAccessMode::View)?,
                ),
                _ => {
                    return Err(self.error(format!(
                        "expected branch assertion `fact`, `owns`, or `views`, got `{kind}`"
                    )));
                }
            };
            self.expect(Token::Semicolon)?;
            assertions.push(assertion);
        }
        self.expect(Token::RBrace)?;
        Ok(Some(assertions))
    }

    /// One resource of a join interface. `name: resource(args)` binds the
    /// instance the rejoined proof holds, so later `fact` entries and the
    /// proof after the join can read its fields; each arm supplies whichever
    /// instance of that resource it holds at those arguments. A name already
    /// bound outside the join is rebound, as a loop header rebinds one.
    fn parse_join_interface_resource(
        &mut self,
        access: ResourceAccessMode,
    ) -> Result<ResourceClause, ClickError> {
        if !matches!(self.peek(), Some(Token::Ident(_))) || self.peek_next() != Some(&Token::Colon)
        {
            return self.parse_resource_target(access);
        }
        let name = self.expect_ident("resource instance name")?;
        self.expect(Token::Colon)?;
        if access != ResourceAccessMode::Own {
            return Err(self.error(
                "a named interface resource must be owned: write `owns name: resource(...);`",
            ));
        }
        let resource = self.parse_resource_target(access)?;
        let ResourceClause::Declared {
            name: resource_name,
            ..
        } = &resource
        else {
            return Err(self.error("a named interface resource requires a declared resource"));
        };
        let identity = match self.names.resource_bindings.get(&name) {
            // A binder an `unfold` introduced for a child slot is recorded
            // under its parent's resource, so it is taken by identity alone,
            // as a loop header takes it.
            Some((identity, family))
                if family == resource_name || self.child_slot_identities.contains(identity) =>
            {
                *identity
            }
            Some((_, family)) => {
                return Err(self.error(format!(
                    "interface binder `{name}` rebinds an instance of resource `{family}`, not `{resource_name}`"
                )));
            }
            None => self.fresh_resource_identity(Some(resource_name)),
        };
        Ok(self.bind_named_resource(name, resource_name.clone(), identity, resource))
    }

    /// An else spine represents successive cases, including sequential C
    /// early returns. Keep its block scopes on the heap rather than retaining
    /// a tactic-dispatch frame per case. Then arms still use the ordinary
    /// structural recursion bound.
    fn parse_if_proof_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        let mut frames = Vec::new();
        let mut scopes = Vec::new();
        let result = (|| {
            loop {
                let condition = self.parse_proposition()?;
                let ensuring = self.parse_binary_join_interface()?;
                let then_tactics = self.parse_possibly_empty_tactic_block()?;
                self.expect_ident_spelling("else")?;
                self.expect(Token::LBrace)?;
                let else_open = self.positions[self.position - 1].clone();
                let mut else_starts = Vec::new();
                let scope = self.names.scope();
                let names = self.names.take(NameKind::ProofBinder);
                let value_scope = self.loop_proof_value_names.clone();
                scopes.push((scope, names, value_scope));
                let mut else_tactics = Vec::new();
                while self.peek() != Some(&Token::RBrace) && self.peek_ident() != Some("if") {
                    else_starts.push(self.positions[self.position].clone());
                    else_tactics.push(self.parse_proof_tactic()?);
                }
                if self.peek_ident() == Some("if") {
                    else_starts.push(self.positions[self.position].clone());
                }
                frames.push((
                    condition,
                    ensuring,
                    then_tactics,
                    else_tactics,
                    else_open,
                    else_starts,
                ));
                if self.peek_ident() == Some("if") {
                    self.position += 1;
                    continue;
                }
                break;
            }
            let mut nested = None;
            while let Some((
                condition,
                ensuring,
                then_tactics,
                mut else_tactics,
                else_open,
                mut else_starts,
            )) = frames.pop()
            {
                if let Some(nested) = nested.take() {
                    else_tactics.push(nested);
                }
                while self.peek() != Some(&Token::RBrace) {
                    else_starts.push(self.positions[self.position].clone());
                    else_tactics.push(self.parse_proof_tactic()?);
                }
                self.record_proof_block(else_open, else_starts);
                self.expect(Token::RBrace)?;
                let (scope, names, value_scope) = scopes.pop().expect("an else block owns a scope");
                self.names.end(scope);
                self.names.replace(NameKind::ProofBinder, names);
                self.loop_proof_value_names = value_scope;
                self.skip_redundant_semicolon();
                nested = Some(ProofTactic::If(ProofIf {
                    condition,
                    ensuring,
                    then_tactics,
                    else_tactics,
                }));
            }
            Ok(nested.expect("an if spine has a root"))
        })();
        // Error exits restore exactly the same bindings as a recursive block.
        while let Some((scope, names, value_scope)) = scopes.pop() {
            self.names.end(scope);
            self.names.replace(NameKind::ProofBinder, names);
            self.loop_proof_value_names = value_scope;
        }
        result
    }

    /// What follows a `step(...)` head: `;`, `by` and the proof of its one
    /// open obligation, or a block of `requires P by ...` entries.
    #[inline(never)]
    fn parse_step_proof(&mut self, step: ProofTactic) -> Result<ProofTactic, ClickError> {
        let tactic = match &step {
            ProofTactic::FoldResource(_) => "fold",
            ProofTactic::CreateResource(_) => "create",
            ProofTactic::UserTactic(application) => application.callee(),
            _ => "step",
        };
        if self.peek_ident() == Some("by") {
            self.position += 1;
            let body = self.parse_step_proof_body()?;
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::StepProved {
                step: Box::new(step),
                proof: StepProof::By(body.into()),
            });
        }
        if self.peek() == Some(&Token::LBrace) {
            self.position += 1;
            let mut entries = Vec::new();
            while self.peek() != Some(&Token::RBrace) {
                match self.peek_ident() {
                    Some("requires") => self.position += 1,
                    _ => {
                        return Err(self.error(format!(
                            "a `{tactic}(...) {{ ... }}` block holds only `requires P by ...;` entries",
                        )));
                    }
                }
                let label = if let (Some(Token::Ident(label)), Some(Token::Colon)) =
                    (self.peek(), self.peek_next())
                {
                    let label = label.clone();
                    self.position += 2;
                    Some(label)
                } else {
                    None
                };
                let proposition = self.parse_proposition()?;
                if self.peek_ident() != Some("by") {
                    return Err(self
                        .error("a `requires` entry needs its proof: write `requires P by ...;`"));
                }
                let proof = self.parse_by_clause()?;
                self.skip_redundant_semicolon();
                entries.push(StepRequirement {
                    label,
                    have: ProofHave {
                        name: None,
                        proposition,
                        proof: have_proof_as_written_in_full(proof),
                    },
                });
            }
            self.expect(Token::RBrace)?;
            if entries.is_empty() {
                return Err(self.error(format!(
                    "a `{tactic}(...) {{ ... }}` block needs at least one `requires` entry"
                )));
            }
            self.skip_redundant_semicolon();
            return Ok(ProofTactic::StepProved {
                step: Box::new(step),
                proof: StepProof::Requires(entries),
            });
        }
        self.expect(Token::Semicolon)?;
        Ok(step)
    }

    /// The body after a step's `by`: a block or one tactic call, as
    /// after `close_invariants() by`.
    fn parse_step_proof_body(&mut self) -> Result<Vec<ProofTactic>, ClickError> {
        if self.peek() == Some(&Token::LBrace) {
            let body = self.parse_possibly_empty_tactic_block()?;
            if body.is_empty() {
                return Err(self.error("a step's `by` block must contain at least one tactic"));
            }
            return Ok(body);
        }
        match self.peek() {
            Some(Token::Ident(_)) => Ok(vec![self.parse_implicit_proof_tactic()?]),
            Some(token) => Err(self.error(format!(
                "expected a proof after a step's `by`, got {token}: write one tactic call or a block `{{ ... }}`"
            ))),
            None => Err(self.error("expected a proof after a step's `by`, got end of input")),
        }
    }

    fn parse_possibly_empty_tactic_block(&mut self) -> Result<Vec<ProofTactic>, ClickError> {
        self.expect(Token::LBrace)?;
        let tactics = self.parse_tactics_until_rbrace()?;
        self.expect(Token::RBrace)?;
        Ok(tactics)
    }

    /// The one tactic of a proof written without braces, recording its span.
    fn parse_implicit_proof_tactic(&mut self) -> Result<ProofTactic, ClickError> {
        let first = self.position;
        let tactic = self.parse_proof_tactic()?;
        self.record_implicit_proof(first);
        Ok(tactic)
    }

    /// Records the unbraced one-tactic proof from token `first` to the
    /// token before the cursor.
    fn record_implicit_proof(&mut self, first: usize) {
        if let (Some(first), Some(last)) = (
            self.positions.get(first),
            self.position
                .checked_sub(1)
                .and_then(|last| self.positions.get(last)),
        ) {
            self.implicit_proof_spans.push(ImplicitProofSpan {
                first: first.clone(),
                last: last.clone(),
            });
        }
    }

    /// Records a braced proof block whose `}` is at the cursor.
    fn record_proof_block(&mut self, open: SourcePosition, tactics: Vec<SourcePosition>) {
        if let Some(close) = self.positions.get(self.position) {
            self.proof_block_spans.push(ProofBlockSpan {
                open,
                close: close.clone(),
                tactics,
            });
        }
    }

    /// The tactics of a braced block whose `{` the cursor has just passed,
    /// up to its `}`, recording the block's span.
    fn parse_tactic_list_to_rbrace(&mut self) -> Result<Vec<ProofTactic>, ClickError> {
        let open = self
            .position
            .checked_sub(1)
            .filter(|index| self.tokens[*index] == Token::LBrace)
            .map(|index| self.positions[index].clone());
        let mut tactics = Vec::new();
        let mut starts = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            let Some(start) = self.positions.get(self.position).cloned() else {
                return Err(self.error_at(
                    open,
                    "expected `}` to close this proof block, got end of input",
                ));
            };
            starts.push(start.clone());
            let tactic = self.parse_proof_tactic()?;
            if matches!(tactic, ProofTactic::Finish)
                && tactics
                    .iter()
                    .any(|tactic| matches!(tactic, ProofTactic::Finish))
            {
                return Err(self.error_at(
                    Some(start),
                    "this block already wrote `finish()`: the tactics after the first \
                     `finish()` already run privately, so remove the repeated one",
                ));
            }
            tactics.push(tactic);
        }
        if let Some(open) = open {
            self.record_proof_block(open, starts);
        }
        Ok(tactics)
    }

    fn parse_tactics_until_rbrace(&mut self) -> Result<Vec<ProofTactic>, ClickError> {
        let scope = self.names.scope();
        let previous_proof_let_names = self.names.take(NameKind::ProofBinder);
        let value_scope = self.loop_proof_value_names.clone();
        let result = self.parse_tactic_list_to_rbrace();
        self.names.end(scope);
        self.names
            .replace(NameKind::ProofBinder, previous_proof_let_names);
        self.loop_proof_value_names = value_scope;
        result
    }

    fn parse_declared_resource_call(&mut self) -> Result<ResourceClause, ClickError> {
        self.parse_declared_resource_call_with_access(ResourceAccessMode::Own)
    }

    fn parse_resource_count_pattern(&mut self) -> Result<ResourceClause, ClickError> {
        let name = self.expect_ident("resource name")?;
        self.expect(Token::LParen)?;
        let mut arguments = Vec::new();
        if self.peek() != Some(&Token::RParen) {
            loop {
                if self.peek_ident() == Some("_") {
                    self.position += 1;
                    arguments.push(SyntaxTerm::ResourceWildcard);
                } else {
                    arguments.push(self.parse_contract_expression()?);
                }
                match self.peek() {
                    Some(Token::Comma) => self.position += 1,
                    Some(Token::RParen) => break,
                    Some(token) => {
                        return Err(self.error(format!("expected `,` or `)`, got {token}")));
                    }
                    None => return Err(self.error("expected `,` or `)`, got end of input")),
                }
            }
        }
        self.expect(Token::RParen)?;
        Ok(ResourceClause::Declared {
            type_schema: None,
            resource_type_arguments: Vec::new(),
            resource_arguments: Vec::new(),
            access: ResourceAccessMode::Own,
            kind: ResourceKind::Token,
            name,
            arguments,
            parameter_types: Vec::new(),
        })
    }

    fn expect_resource_family_name(&mut self) -> Result<String, ClickError> {
        if let Some(Token::RustSharedReferenceLoan(conversion)) = self.peek() {
            let family = conversion.loan_family();
            self.position += 1;
            return Ok(family);
        }
        self.expect_ident("resource name")
    }

    fn parse_declared_resource_call_with_access(
        &mut self,
        access: ResourceAccessMode,
    ) -> Result<ResourceClause, ClickError> {
        let name = self.expect_resource_family_name()?;
        self.expect(Token::LParen)?;
        let mut arguments = Vec::new();
        let mut resource_type_arguments = Vec::new();
        if name == "authority" {
            if self.peek() == Some(&Token::RParen) {
                return Err(self.error("authority expects one declared resource type"));
            }
            resource_type_arguments.push(self.parse_resource_count_pattern()?);
            if self.peek() != Some(&Token::RParen) {
                return Err(self.error("authority expects exactly one declared resource type"));
            }
            self.expect(Token::RParen)?;
            return Ok(ResourceClause::Declared {
                type_schema: None,
                resource_type_arguments,
                resource_arguments: Vec::new(),
                access,
                kind: ResourceKind::Token,
                name,
                arguments,
                parameter_types: Vec::new(),
            });
        }
        if self.peek() != Some(&Token::RParen) {
            loop {
                if matches!(name.as_str(), "mutex_use" | "publisher" | "subscriber")
                    && arguments.len() == 1
                {
                    resource_type_arguments.push(self.parse_declared_resource_call()?);
                } else {
                    arguments.push(self.parse_contract_expression()?);
                }
                match self.peek() {
                    Some(Token::Comma) => self.position += 1,
                    Some(Token::RParen) => break,
                    _ => return Err(self.error("expected `,` or `)` after resource argument")),
                }
            }
        }
        self.expect(Token::RParen)?;
        let mut resource_arguments = Vec::new();
        let first_reference = arguments.iter().position(|argument| {
            matches!(argument, SyntaxTerm::ProgramExpression(ProgramExpression::Variable(crate::kernel::BindingName::Named(name))) | SyntaxTerm::Binding(name)
                if self.names.resource_bindings.contains_key(name))
                || matches!(argument, SyntaxTerm::Resource(subject)
                    if matches!(subject.as_ref(), ResourceSubject::Instance { .. }))
        });
        if let Some(first) = first_reference {
            for argument in arguments.drain(first..) {
                let reference = match argument {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => name
                        .named()
                        .ok_or_else(|| self.error("resource arguments must name instances"))?
                        .to_owned(),
                    SyntaxTerm::Binding(name) => name,
                    SyntaxTerm::Resource(subject) => match *subject {
                        ResourceSubject::Instance { name, .. } => name,
                        _ => return Err(self.error("resource arguments must name instances")),
                    },
                    _ => {
                        return Err(self.error(
                            "resource arguments must be named resources after ordinary arguments",
                        ));
                    }
                };
                let Some(ResourceClause::Named { binding, .. }) =
                    self.names.resource_targets.get(&reference)
                else {
                    return Err(self.error(format!("unknown resource argument `{reference}`")));
                };
                resource_arguments.push(binding.clone());
            }
        }
        Ok(ResourceClause::Declared {
            type_schema: None,
            resource_type_arguments,
            resource_arguments,
            access,
            kind: ResourceKind::Token,
            name,
            arguments,
            parameter_types: Vec::new(),
        })
    }

    fn expect_empty_tactic_args(&mut self, name: &str) -> Result<(), ClickError> {
        if matches!(name, "close" | "close_invariants") && self.peek() != Some(&Token::LParen) {
            return Err(self.error(format!("`{name}` requires parentheses; write `{name}()`")));
        }
        self.expect(Token::LParen)?;
        if self.peek() != Some(&Token::RParen) {
            return Err(self.error(format!("`{name}` expects no arguments")));
        }
        self.expect(Token::RParen)
    }

    /// Whether `.step(` continues a path through the statements as written,
    /// for one of `steps`, rather than `.entry` or `.exit` ending it.
    fn chained_region_follows(&self, steps: &[&str]) -> bool {
        self.peek() == Some(&Token::Dot)
            && matches!(
                self.peek_next(),
                Some(Token::Ident(step)) if steps.contains(&step.as_str())
            )
            && self.tokens.get(self.position + 2) == Some(&Token::LParen)
    }

    fn source_path_step_follows(&self) -> bool {
        self.chained_region_follows(&[
            "statement",
            "region",
            "call",
            "test",
            "assignment",
            "read",
            "and",
            "or",
            "ternary",
        ])
    }

    /// Refuses a reference parameter as an assignment's local: binding a
    /// reference is not an assignment to it.
    fn expect_assignment_local(&mut self) -> Result<String, ClickError> {
        let local = self.expect_ident("assignment local")?;
        if self.names.contains(NameKind::ReferenceParameter, &local) {
            return Err(self.error(format!(
                "`{local}` is a reference, and binding a reference is not an assignment; a store through `{local}` is a store to what it refers to, so select the statement itself with `region(N)`"
            )));
        }
        Ok(local)
    }

    /// The rest of a path through the statements as written, after its first
    /// step: `.statement(j)` any number of times, then optionally one
    /// `.region(j)`, `.call(f, j)`, `.assignment(x, j)` or `.read(j)`, which
    /// ends it.
    fn parse_source_path(
        &mut self,
        mut steps: Vec<SourcePathStep>,
    ) -> Result<CodeRegionRef, ClickError> {
        while self.source_path_step_follows() {
            self.expect(Token::Dot)?;
            let step = self.expect_ident("region in a chain")?;
            self.expect(Token::LParen)?;
            match step.as_str() {
                "statement" => {
                    let index = self.expect_index("statement index")?;
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::Statement(index));
                }
                "region" => {
                    let index = self.expect_index("region index")?;
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::Region(index));
                    break;
                }
                "assignment" => {
                    let local = self.expect_assignment_local()?;
                    self.expect(Token::Comma)?;
                    let index = self.expect_index("assignment occurrence")?;
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::Assignment(local, index));
                    break;
                }
                "read" => {
                    let index = self.expect_index("read occurrence")?;
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::Read(index));
                    break;
                }
                "test" => {
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::Test);
                    break;
                }
                "and" | "or" | "ternary" => {
                    let kind = match step.as_str() {
                        "and" => crate::kernel::OperatorKind::And,
                        "or" => crate::kernel::OperatorKind::Or,
                        _ => crate::kernel::OperatorKind::Ternary,
                    };
                    let index = self.expect_index("operator occurrence")?;
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::Operator(kind, index));
                    break;
                }
                _ if matches!(self.peek(), Some(Token::Number(_))) => {
                    let index = self.expect_index("call index")?;
                    self.expect(Token::RParen)?;
                    steps.push(SourcePathStep::AnyCall(index));
                    break;
                }
                _ => {
                    steps.push(self.parse_call_step()?);
                    break;
                }
            }
        }
        if matches!(
            steps.last(),
            Some(SourcePathStep::Call(..) | SourcePathStep::AnyCall(_))
        ) && self.peek() == Some(&Token::Dot)
            && matches!(self.peek_next(), Some(Token::Ident(kind)) if matches!(kind.as_str(), "argument" | "receiver"))
        {
            use crate::kernel::ReferenceBindingSlot;
            self.expect(Token::Dot)?;
            let slot = if self.expect_ident("argument or receiver")? == "argument" {
                self.expect(Token::LParen)?;
                let index = self.expect_index("argument index")?;
                self.expect(Token::RParen)?;
                ReferenceBindingSlot::Argument(index)
            } else {
                ReferenceBindingSlot::Receiver
            };
            if self.peek() == Some(&Token::Dot)
                && matches!(self.peek_next(), Some(Token::Ident(step)) if step == "binding")
            {
                self.expect(Token::Dot)?;
                self.expect_ident_spelling("binding")?;
                let release = self.peek() == Some(&Token::Dot)
                    && matches!(self.peek_next(), Some(Token::Ident(step)) if step == "release");
                if release {
                    self.expect(Token::Dot)?;
                    self.expect_ident_spelling("release")?;
                }
                steps.push(SourcePathStep::Binding { slot, release });
            } else if let ReferenceBindingSlot::Argument(index) = slot {
                steps.push(SourcePathStep::ClosureArgument(index));
            } else {
                return Err(self.error("expected `.binding` after a call receiver"));
            }
        }
        if matches!(steps.last(), Some(SourcePathStep::Statement(_)))
            && self.peek() == Some(&Token::Dot)
            && matches!(self.peek_next(), Some(Token::Ident(step)) if step == "initializer")
        {
            self.expect(Token::Dot)?;
            self.expect_ident_spelling("initializer")?;
            steps.push(SourcePathStep::ClosureInitializer);
        }
        if self.chained_region_follows(&["read_event"]) {
            self.expect(Token::Dot)?;
            self.expect_ident("read_event")?;
            self.expect(Token::LParen)?;
            let event = self.expect_index("read event index")?;
            self.expect(Token::RParen)?;
            steps.push(SourcePathStep::ReadEvent(event));
        }
        if matches!(steps.as_slice(), [SourcePathStep::Loop(_)]) {
            return Ok(CodeRegionRef::Loop(match steps[0] {
                SourcePathStep::Loop(index) => index,
                _ => unreachable!(),
            }));
        }
        Ok(CodeRegionRef::Path(steps))
    }

    /// The arguments of a `call` step after its `(`: `j)` for the `j`th
    /// call of any function, or `f, j)` for the `j`th call of `f`. A Rust
    /// sidecar writes `f` as its path, which arrives as the address of the
    /// function the importer names when the import has that function. Any
    /// other Rust path is written as a diagnostic prints it, with its type
    /// arguments, `Box::drop<box_fields::Cell>`, and read as the importer
    /// names it.
    fn parse_call_step(&mut self) -> Result<SourcePathStep, ClickError> {
        if matches!(self.peek(), Some(Token::Number(_))) {
            let index = self.expect_index("call index")?;
            self.expect(Token::RParen)?;
            return Ok(SourcePathStep::AnyCall(index));
        }
        let addressed =
            self.peek() == Some(&Token::Amp) && matches!(self.peek_next(), Some(Token::Ident(_)));
        if addressed {
            self.position += 1;
        }
        let mut function = self.expect_ident("called function")?;
        if self.verifies_rust() && !addressed {
            function = self.rust_call_selector_function(function)?;
        } else if self.verifies_cpp() && self.peek() == Some(&Token::ColonColon) {
            let mut path = vec![function];
            while self.peek() == Some(&Token::ColonColon) {
                self.position += 1;
                path.push(self.expect_ident("C++ method name")?);
            }
            function = path.join("::");
        }
        self.expect(Token::Comma)?;
        let index = self.expect_index("call index")?;
        self.expect(Token::RParen)?;
        Ok(SourcePathStep::Call(function, index))
    }

    fn parse_code_region_ref(&mut self) -> Result<CodeRegionRef, ClickError> {
        match self.next() {
            Some(Token::Ident(kind)) if kind == "function" => Ok(CodeRegionRef::Function),
            // A function's `j`th call, counted among all its calls.
            Some(Token::Ident(kind)) if kind == "call" && self.peek() == Some(&Token::LParen) => {
                self.expect(Token::LParen)?;
                let step = self.parse_call_step()?;
                self.parse_source_path(vec![step])
            }
            Some(Token::Ident(kind)) if kind == "loop" => {
                self.expect(Token::LParen)?;
                let index = self.expect_index("loop index")?;
                self.expect(Token::RParen)?;
                if self.source_path_step_follows() {
                    return self.parse_source_path(vec![SourcePathStep::Loop(index)]);
                }
                Ok(CodeRegionRef::Loop(index))
            }
            Some(Token::Ident(kind)) if kind == "region" && self.peek() == Some(&Token::LParen) => {
                self.expect(Token::LParen)?;
                let index = self.expect_index("region index")?;
                self.expect(Token::RParen)?;
                if self.chained_region_follows(&["read_event"]) {
                    return self.parse_source_path(vec![SourcePathStep::Region(index)]);
                }
                Ok(CodeRegionRef::Region(index))
            }
            Some(Token::Ident(kind)) if kind == "statement" && self.peek() == Some(&Token::LParen) => {
                self.expect(Token::LParen)?;
                let index = self.expect_index("statement index")?;
                self.expect(Token::RParen)?;
                self.parse_source_path(vec![SourcePathStep::Statement(index)])
            }
            Some(Token::Ident(kind)) if kind == "read" && self.peek() == Some(&Token::LParen) => {
                self.expect(Token::LParen)?;
                let occurrence = self.expect_index("read occurrence")?;
                self.expect(Token::RParen)?;
                Ok(CodeRegionRef::Read(occurrence))
            }
            Some(Token::Ident(kind)) if kind == "assignment" && self.peek() == Some(&Token::LParen) => {
                self.expect(Token::LParen)?;
                let local = self.expect_assignment_local()?;
                self.expect(Token::Comma)?;
                let occurrence = self.expect_index("assignment occurrence")?;
                self.expect(Token::RParen)?;
                Ok(CodeRegionRef::Assignment { local, occurrence })
            }
            Some(Token::Ident(label)) => Ok(CodeRegionRef::Label(label)),
            Some(token) => Err(self.error(format!(
                "expected code region `function`, `loop(N)`, `region(N)`, `assignment(local, N)`, `read(N)`, or label, got {token}"
            ))),
            None => Err(self.error(
                "expected code region `function`, `loop(N)`, `region(N)`, `assignment(local, N)`, `read(N)`, or label, got end of input",
            )),
        }
    }

    fn parse_ensure_expression(&mut self) -> Result<CExpression, ClickError> {
        let first = self.parse_ensure_unary()?;
        self.parse_binary_suffix(
            first,
            |token| binary_operator(token).map(|(level, _, program)| (level, program)),
            Self::parse_ensure_unary,
            |_, _, _| Ok(()),
        )
    }

    fn resource_expression_follows(&mut self) -> bool {
        let saved = self.position;
        loop {
            if self.peek() == Some(&Token::LParen) {
                self.position += 1;
            } else if self.peek_ident() == Some("at") && self.peek_next() == Some(&Token::LParen) {
                self.position += 2;
                if self.parse_program_point_selector().is_err()
                    || self.expect(Token::Comma).is_err()
                {
                    self.position = saved;
                    return false;
                }
            } else {
                break;
            }
        }
        let follows = self.peek_ident().is_some_and(|name| {
            self.resource_parameters.contains_key(name)
                || self.empty_resource_token_len(self.position).is_some()
                || (name == "memory" && self.peek_next() == Some(&Token::LParen))
                // A lexical value (such as a match arm's parameter) can
                // shadow a resource instance in an expanded expression.
                || (self.names.resource_bindings.contains_key(name)
                    && !self.names.contains(NameKind::ContractBinding, name)
                    && !matches!(self.peek_next(), Some(Token::Dot | Token::LParen)))
        });
        self.position = saved;
        follows
    }

    fn parse_contract_expression(&mut self) -> Result<SyntaxTerm, ClickError> {
        if self.resource_expression_follows() {
            return self
                .parse_resource_subject()
                .map(|r| SyntaxTerm::Resource(Box::new(r)));
        }
        let first = self.parse_binary_operand()?;
        let rust = self.verifies_rust();
        self.parse_binary_suffix(
            first,
            |token| contract_binary_operator(token, rust),
            Self::parse_binary_operand,
            |parser, left, right| {
                // Rust slice arithmetic must name the data pointer explicitly.
                parser.refuse_rust_slice_arithmetic(left)?;
                parser.refuse_rust_slice_arithmetic(right)
            },
        )
    }

    // Keep the operator stacks out of the recursive primary-expression frame.
    #[inline(never)]
    fn parse_binary_suffix<T>(
        &mut self,
        first: T,
        operator: impl Fn(&Token) -> Option<(usize, BinaryConstructor<T>)>,
        operand: impl Fn(&mut Self) -> Result<T, ClickError>,
        check_additive: impl Fn(&Self, &T, &T) -> Result<(), ClickError>,
    ) -> Result<T, ClickError> {
        if self.peek().and_then(&operator).is_none() {
            return Ok(first);
        }
        let mut values = vec![first];
        let mut operators: Vec<(usize, BinaryConstructor<T>)> = Vec::new();
        // Each precedence level has the same independently enforced chain
        // limit as the former recursive-descent level. A lower-precedence
        // operator starts a new higher-precedence segment.
        let mut operands_by_precedence = [0usize; 7];

        while let Some((precedence, constructor)) = self.peek().and_then(&operator) {
            let operands = &mut operands_by_precedence[precedence];
            if *operands == 0 {
                *operands = 1;
            }
            self.check_expression_chain_limit(*operands)?;
            *operands += 1;
            operands_by_precedence[(precedence + 1)..].fill(0);

            while operators
                .last()
                .is_some_and(|(pending_precedence, _)| *pending_precedence >= precedence)
            {
                let (_, pending) = operators.pop().expect("the operator stack is nonempty");
                reduce_binary_expression(&mut values, pending);
            }
            let additive = matches!(self.peek(), Some(Token::Plus | Token::Minus));
            self.position += 1;
            operators.push((precedence, constructor));
            values.push(operand(self)?);
            if additive && let [.., left, right] = values.as_slice() {
                check_additive(self, left, right)?;
            }
        }

        while let Some((_, constructor)) = operators.pop() {
            reduce_binary_expression(&mut values, constructor);
        }
        Ok(values
            .pop()
            .expect("a contract expression has at least one operand"))
    }

    fn parse_measure_component(&mut self) -> Result<SyntaxTerm, ClickError> {
        let component = self.parse_contract_expression()?;
        // In a decreases clause a bare resource name selects its structural
        // measure, as before resource descriptors could be theorem arguments.
        let component = match component {
            SyntaxTerm::Resource(subject) => match *subject {
                ResourceSubject::Instance { name, .. } => SyntaxTerm::Binding(name),
                other => SyntaxTerm::Resource(Box::new(other)),
            },
            other => other,
        };
        Ok(self.at_integer_position(component))
    }

    fn parse_termination_measure(&mut self) -> Result<TerminationMeasure, ClickError> {
        let components = if self.peek() == Some(&Token::LParen) {
            self.position += 1;
            if self.peek() == Some(&Token::RParen) {
                return Err(self.error("termination measure cannot be empty"));
            }
            let mut components = vec![self.parse_measure_component()?];
            while self.peek() == Some(&Token::Comma) {
                self.position += 1;
                components.push(self.parse_measure_component()?);
            }
            self.expect(Token::RParen)?;
            components
        } else {
            vec![self.parse_measure_component()?]
        };
        Ok(TerminationMeasure::new(components))
    }

    fn parse_contract_segment(&mut self) -> Result<ContractSegment, ClickError> {
        if self.peek_ident() == Some("old") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let mut segment = self.parse_current_contract_segment()?;
            segment.state = ContractSegmentState::Old;
            self.expect(Token::RParen)?;
            return Ok(segment);
        }

        self.parse_current_contract_segment()
    }

    fn parse_loadable_segment(&mut self) -> Result<ContractSegment, ClickError> {
        self.expect_ident_spelling("viewable")?;
        self.expect(Token::LParen)?;
        let segment = self.parse_contract_segment()?;
        self.expect(Token::RParen)?;
        Ok(segment)
    }

    /// Read the grouped fields printed for a normalized memory range.
    /// Form only the exact span of the named slots, never a larger range
    /// from the first and last names alone.
    fn parse_field_span(&mut self) -> Result<ContractSegment, ClickError> {
        self.expect(Token::LBrace)?;
        let mut span = self.parse_current_contract_segment()?;
        let width = span
            .scalar_field_value_bytes()
            .filter(|width| *width > 0)
            .ok_or_else(|| {
                self.error("a memory field group needs scalar fields with a known layout")
            })?;
        let ContractSegmentSurface::Field {
            base,
            name,
            ty: Some(first),
        } = span.surface
        else {
            return Err(self.error("a memory field group needs named fields"));
        };
        let mut fields = vec![(name, first)];
        while self.peek() == Some(&Token::Comma) {
            self.position += 1;
            let next = self.parse_current_contract_segment()?;
            if next.base != span.base
                || next.start != span.end
                || next.scalar_field_value_bytes() != Some(width)
            {
                return Err(self.error("a memory field group needs adjacent fields of equal width on one object, in layout order"));
            }
            let ContractSegmentSurface::Field {
                name, ty: Some(ty), ..
            } = next.surface
            else {
                return Err(self.error("a memory field group needs named fields"));
            };
            fields.push((name, ty));
            span.end = next.end;
        }
        self.expect(Token::RBrace)?;
        span.surface = ContractSegmentSurface::FieldSpan { base, fields };
        Ok(span)
    }

    fn parse_current_contract_segment(&mut self) -> Result<ContractSegment, ClickError> {
        let segments = self.parse_current_contract_segments_inner(false)?;
        let [segment] = segments.as_slice() else {
            return Err(
                self.error("aggregate contract segments are only supported in resource clauses")
            );
        };
        Ok(segment.clone())
    }

    fn parse_current_contract_segments_inner(
        &mut self,
        allow_aggregates: bool,
    ) -> Result<Vec<ContractSegment>, ClickError> {
        if self.peek_ident() == Some("object") && self.peek_next() == Some(&Token::LParen) {
            return Err(self.error("`object(p)` is now written `*p`: the object `p` points at"));
        }
        if self.peek() == Some(&Token::Amp) {
            return Err(self.error(
                "a resource clause names its place directly: write `p->next`, not `&p->next`, and `counter`, not `&counter[0..1]`",
            ));
        }
        // `*p` is the object `p` points at: one complete struct for a struct
        // pointer, one element for a scalar pointer.
        let dereference = self.peek() == Some(&Token::Star);
        if dereference {
            self.position += 1;
        }
        // `*&e` and `*(&e)` name the place `e` itself.
        if dereference && self.peek() == Some(&Token::Amp) {
            self.position += 1;
            return self.parse_current_contract_segments_inner(allow_aggregates);
        }
        // `*(&p)` with `p` a bare variable keeps naming the variable's own
        // cell: `p` alone, for a pointer variable, would name the object.
        let bare_variable = matches!(
            (
                self.tokens.get(self.position + 2),
                self.tokens.get(self.position + 3),
            ),
            (Some(Token::Ident(_)), Some(Token::RParen))
        );
        if dereference
            && !bare_variable
            && self.peek() == Some(&Token::LParen)
            && self.peek_next() == Some(&Token::Amp)
        {
            let saved = self.position;
            self.position += 2;
            let segments = self.parse_current_contract_segments_inner(allow_aggregates)?;
            if self.peek() == Some(&Token::RParen)
                && !matches!(
                    self.tokens.get(self.position + 1),
                    Some(Token::Arrow | Token::Dot | Token::LBracket)
                )
            {
                self.position += 1;
                return Ok(segments);
            }
            // A postfix after `(&e)` applies to the pointer `&e`, as in
            // `*(&e)->f`; that is not the place `e`.
            self.position = saved;
        }
        let (mut surface_base, mut base) = if dereference && self.peek() == Some(&Token::Star) {
            // `**b`, the object a pointer read through `b` points at: its
            // base is the read `*b`, as in `*(*b)`.
            let expression = self.parse_contract_unary()?;
            let base = contract_expression_as_program_expression(&expression).ok_or_else(|| {
                self.error("memory segment base must be a current C pointer expression")
            })?;
            (expression, base)
        } else if self.at_typed_load() {
            let expression = self.parse_contract_primary()?;
            let base = contract_expression_as_program_expression(&expression).ok_or_else(|| {
                self.error("memory segment base must be a current C pointer expression")
            })?;
            (expression, base)
        } else if self.peek() == Some(&Token::LParen) {
            self.position += 1;
            let addressed = self.addressed_names.len();
            let expression = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            let base = contract_expression_as_program_expression(&expression).ok_or_else(|| {
                self.error("memory segment base must be a current C pointer expression")
            })?;
            // The ranges `*(&i)` and `(&i)[0..1]` are `i`, as `memory(i)`
            // writes it. A member or an element after the base can be an
            // array, which is an address again.
            if let Some(ProgramExpression::Variable(_)) = written_address(&base)
                && !matches!(self.peek(), Some(Token::Arrow | Token::Dot))
                && (self.peek() != Some(&Token::LBracket) || self.contract_bracket_is_range())
            {
                self.addressed_names.truncate(addressed);
            }
            (expression, base)
        } else {
            self.parse_segment_primary()?
        };
        // A Rust slice's memory is the range of its data pointer,
        // `bytes.as_ptr()` (`design/rust-slice-values.md`, step 3b).
        let rust_slice = match &base {
            ProgramExpression::Variable(crate::kernel::BindingName::Named(name))
                if self.is_rust_slice_name(name) =>
            {
                Some(name.clone())
            }
            _ => None,
        };
        if (rust_slice.is_some() || (self.verifies_rust() && self.peek() == Some(&Token::LBracket)))
            && let Some(SyntaxTerm::ProgramExpression(data)) =
                self.rust_element_pointer(&surface_base, true)
        {
            base = data;
            surface_base = SyntaxTerm::ProgramExpression(base.clone());
            // The data pointer may also be written, `bytes.as_ptr()[k]`.
            if self.peek() == Some(&Token::Dot)
                && self.peek_next() == Some(&Token::Ident("as_ptr".into()))
                && self.tokens.get(self.position + 2) == Some(&Token::LParen)
                && self.tokens.get(self.position + 3) == Some(&Token::RParen)
            {
                self.position += 4;
            }
        }
        let mut place_type = self.contract_place_type(&surface_base);
        if let Some(boxed) = self.rust_boxed_record(&surface_base) {
            place_type = Some(InterfaceType::struct_type(boxed).ptr());
            base = ProgramExpression::Load(Box::new(base));
        }
        let names_aggregate_object = match &surface_base {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                binding @ (crate::kernel::BindingName::ReferenceCarrier(_)
                | crate::kernel::BindingName::Local(_)
                | crate::kernel::BindingName::Static(_)),
            )) => self.binding_is_aggregate(binding),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => {
                self.names.object_declarations.contains_key(name)
                    || self.qualified_object(name).is_some()
            }
            _ => false,
        };
        let mut dereferences_pointer = !names_aggregate_object;
        let array = self.declared_array(&surface_base);
        let mut struct_array_element_width = array
            .and_then(StorageDeclaration::struct_name)
            .and_then(|name| self.struct_layouts.get(name))
            .and_then(|layout| layout.size().bytes());
        let mut struct_array_type = array
            .filter(|d| d.struct_name().is_some())
            .and_then(StorageDeclaration::index_type);
        let mut scalar_array_type = array
            .filter(|d| d.struct_name().is_none())
            .and_then(StorageDeclaration::index_type);
        let mut indexed_scalar_field: Option<ProgramType> = None;
        let mut scalar_range_offset = None;
        let mut postfixes = 0;
        while matches!(self.peek(), Some(Token::Arrow | Token::Dot))
            || (self.peek() == Some(&Token::LBracket) && !self.contract_bracket_is_range())
        {
            self.check_expression_chain_limit(postfixes)?;
            postfixes += 1;
            let owner = place_type.map(Self::member_owner);
            let struct_name = owner.and_then(InterfaceType::struct_name);
            let union_name = owner.and_then(InterfaceType::union_name);
            if self.peek() == Some(&Token::LBracket) {
                self.position += 1;
                let index = self.parse_place_index()?;
                self.expect(Token::RBracket)?;
                let index = contract_expression_as_program_expression(&index).ok_or_else(|| {
                    self.error("struct array indices must be current C expressions")
                })?;
                // An indexed qualified object keeps its written spelling with
                // the object it resolves to, as a qualified name elsewhere in a
                // clause carries it.
                let surface_base_before_index = match surface_base {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(name),
                    )) if self.qualified_object(&name).is_some() => SyntaxTerm::QualifiedC {
                        name,
                        lowered: base.clone(),
                    },
                    surface_base => surface_base,
                };
                dereferences_pointer = false;
                if let Some(tag) = struct_name
                    && let Some(element_width) = struct_array_element_width
                        .or_else(|| self.struct_layouts.get(tag)?.size().bytes())
                {
                    // A single complete element retains typed indexing. Byte
                    // arithmetic below is for navigating further into a struct;
                    // its pointer result is not a place to take the address of.
                    if struct_array_type.is_none()
                        && !matches!(
                            self.peek(),
                            Some(Token::Arrow | Token::Dot | Token::LBracket)
                        )
                    {
                        base = ProgramExpression::Index(Box::new(base), Box::new(index.clone()));
                        surface_base = SyntaxTerm::Index(
                            Box::new(surface_base_before_index),
                            Box::new(SyntaxTerm::ProgramExpression(index)),
                        );
                        place_type = place_type.and_then(InterfaceType::subscript_type);
                        struct_array_element_width = None;
                        continue;
                    }
                    let mut indexes = vec![index.clone()];
                    let mut surface_indexes = vec![SyntaxTerm::ProgramExpression(index.clone())];
                    while struct_array_type.is_some() && self.peek() == Some(&Token::LBracket) {
                        self.position += 1;
                        let next_index = self.parse_contract_expression()?;
                        self.expect(Token::RBracket)?;
                        let next_index = contract_expression_as_program_expression(&next_index)
                            .ok_or_else(|| {
                                self.error("struct array indices must be current C expressions")
                            })?;
                        indexes.push(next_index.clone());
                        surface_indexes.push(SyntaxTerm::ProgramExpression(next_index));
                    }
                    let offset = if let Some(array_type) = struct_array_type.take() {
                        let strides = array_type
                            .index_strides()
                            .ok_or_else(|| self.error("array stride overflow"))?;
                        if indexes.len() != strides.len() {
                            return Err(self.error(format!(
                                "multidimensional struct array field requires {} indices, got {}",
                                strides.len(),
                                indexes.len()
                            )));
                        }
                        flatten_array_indices(indexes, &strides)
                    } else {
                        index
                    };
                    base = record_element_address(base, offset, tag, element_width);
                    surface_base = surface_indexes
                        .into_iter()
                        .fold(surface_base_before_index, |base, index| {
                            SyntaxTerm::Index(Box::new(base), Box::new(index))
                        });
                    place_type = owner;
                    struct_array_element_width = None;
                    indexed_scalar_field = None;
                } else if let Some(array_type) = struct_array_type.take() {
                    let strides = array_type
                        .index_strides()
                        .ok_or_else(|| self.error("array stride overflow"))?;
                    let mut indexes = vec![index.clone()];
                    let mut surface_indexes = vec![SyntaxTerm::ProgramExpression(index)];
                    while self.peek() == Some(&Token::LBracket) && !self.contract_bracket_is_range()
                    {
                        self.position += 1;
                        let next_index = self.parse_contract_expression()?;
                        self.expect(Token::RBracket)?;
                        let next_index = contract_expression_as_program_expression(&next_index)
                            .ok_or_else(|| {
                                self.error("struct array indices must be current C expressions")
                            })?;
                        indexes.push(next_index.clone());
                        surface_indexes.push(SyntaxTerm::ProgramExpression(next_index));
                    }
                    if indexes.len() != strides.len() {
                        return Err(self.error(format!(
                            "multidimensional scalar array field requires {} indices, got {}",
                            strides.len(),
                            indexes.len()
                        )));
                    }
                    let offset = flatten_array_indices(indexes, &strides);
                    base = flattened_array_base(base, array_type);
                    surface_base = shaped_index_surface(
                        surface_base_before_index,
                        surface_indexes,
                        array_type,
                        &base,
                        &offset,
                    );
                    base = ProgramExpression::Add(Box::new(base), Box::new(offset));
                    place_type = array_type.indexed_leaf_type().map(InterfaceType::from);
                    struct_array_element_width = None;
                } else if let Some(array_type) = scalar_array_type.take() {
                    let strides = array_type
                        .index_strides()
                        .ok_or_else(|| self.error("array stride overflow"))?;
                    let mut indexes = vec![index.clone()];
                    let mut surface_indexes = vec![SyntaxTerm::ProgramExpression(index)];
                    while self.peek() == Some(&Token::LBracket) && !self.contract_bracket_is_range()
                    {
                        self.position += 1;
                        let next_index = self.parse_contract_expression()?;
                        self.expect(Token::RBracket)?;
                        let next_index = contract_expression_as_program_expression(&next_index)
                            .ok_or_else(|| {
                                self.error("global array indices must be current C expressions")
                            })?;
                        indexes.push(next_index.clone());
                        surface_indexes.push(SyntaxTerm::ProgramExpression(next_index));
                    }
                    let has_following_range =
                        self.peek() == Some(&Token::LBracket) && self.contract_bracket_is_range();
                    if indexes.len() > strides.len()
                        || (indexes.len() != strides.len() && !has_following_range)
                    {
                        return Err(self.error(format!(
                            "multidimensional global array requires {} indices, got {}",
                            strides.len(),
                            indexes.len()
                        )));
                    }
                    let offset = flatten_array_indices(indexes, &strides);
                    base = flattened_array_base(base, array_type);
                    surface_base = shaped_index_surface(
                        surface_base_before_index,
                        surface_indexes,
                        array_type,
                        &base,
                        &offset,
                    );
                    base = if has_following_range {
                        scalar_range_offset = Some(offset);
                        base
                    } else {
                        ProgramExpression::Index(Box::new(base), Box::new(offset))
                    };
                    place_type = array_type.indexed_leaf_type().map(InterfaceType::from);
                    struct_array_element_width = None;
                } else {
                    let surface_index = SyntaxTerm::ProgramExpression(index.clone());
                    base = ProgramExpression::Index(Box::new(base), Box::new(index));
                    surface_base = SyntaxTerm::Index(
                        Box::new(surface_base_before_index),
                        Box::new(surface_index),
                    );
                    place_type = place_type.and_then(InterfaceType::subscript_type);
                    dereferences_pointer = place_type.is_some_and(InterfaceType::is_thin_pointer);
                    struct_array_type = None;
                    scalar_array_type = None;
                    indexed_scalar_field = None;
                }
                continue;
            }
            self.position += 1;
            let field_name = self.expect_field_name()?;
            // Under `*`, the last field is read as the pointer it holds, not
            // owned as a slot.
            if !dereference
                && !matches!(
                    self.peek(),
                    Some(Token::Arrow | Token::Dot | Token::LBracket)
                )
            {
                if let Some(base_union_name) = union_name
                    && self.union_layouts.contains_key(base_union_name)
                {
                    let field = self.resolve_union_field_metadata(base_union_name, &field_name)?;
                    self.validate_field_place(&field)?;
                    let segment = Self::field_segment_from_metadata(
                        base,
                        Some(surface_base.clone()),
                        &field_name,
                        &field,
                    );
                    return Ok(vec![segment]);
                }
                if let Some(base_struct_name) = struct_name
                    && self.struct_layouts.contains_key(base_struct_name)
                {
                    let field = self.resolve_struct_field_metadata(
                        base_struct_name,
                        &field_name,
                        FieldUse::Resource,
                    )?;
                    if field
                        .interface_type
                        .without_array_bounds()
                        .struct_name()
                        .is_some()
                    {
                        if !allow_aggregates {
                            return Err(self.error(
                                "aggregate contract segments are only supported in resource clauses",
                            ));
                        }
                        return self.aggregate_field_segments(
                            base,
                            surface_base,
                            &field_name,
                            &field,
                        );
                    }
                    self.validate_field_place(&field)?;
                    let segment = Self::field_segment_from_metadata(
                        base,
                        Some(surface_base.clone()),
                        &field_name,
                        &field,
                    );
                    return Ok(vec![segment]);
                }
                let segment =
                    self.resolve_field_segment(base, Some(surface_base.clone()), &field_name)?;
                return Ok(vec![segment]);
            }
            let mut field_type = None;
            let mut scalar_field = false;
            let (
                lowered,
                next_type,
                next_array_element_width,
                next_array_type,
                field_memory_pointer,
                field_offset_bytes,
            ) = if let Some(base_union_name) = union_name
                && self.union_layouts.contains_key(base_union_name)
            {
                let field = self.resolve_union_field_metadata(base_union_name, &field_name)?;
                dereferences_pointer = field.interface_type.is_thin_pointer();
                field_type = field.value_type();
                let pointer = self.union_member_pointer(base, &field);
                let field_memory_pointer = field_has_direct_memory_place(&field);
                scalar_field = field_memory_pointer
                    && matches!(
                        field.interface_type,
                        InterfaceType::Int8
                            | InterfaceType::Int16
                            | InterfaceType::Int32
                            | InterfaceType::Char(_)
                            | InterfaceType::UInt8
                            | InterfaceType::UInt16
                            | InterfaceType::UInt32
                            | InterfaceType::Int64(_)
                            | InterfaceType::UInt64(_)
                    );
                (
                    lowered_field_expression(pointer, &field),
                    Some(field.interface_type),
                    None,
                    None,
                    field_memory_pointer,
                    field.offset,
                )
            } else if let Some(base_struct_name) = struct_name
                && self.struct_layouts.contains_key(base_struct_name)
            {
                let field = self.resolve_struct_field_metadata(
                    base_struct_name,
                    &field_name,
                    FieldUse::Resource,
                )?;
                dereferences_pointer = field.interface_type.is_thin_pointer();
                field_type = field.value_type();
                let pointer = self.member_field_pointer(base, &field);
                let field_memory_pointer = field_has_direct_memory_place(&field);
                scalar_field = field_memory_pointer
                    && matches!(
                        field.interface_type,
                        InterfaceType::Int8
                            | InterfaceType::Int16
                            | InterfaceType::Int32
                            | InterfaceType::Char(_)
                            | InterfaceType::UInt8
                            | InterfaceType::UInt16
                            | InterfaceType::UInt32
                            | InterfaceType::Int64(_)
                            | InterfaceType::UInt64(_)
                    );
                indexed_scalar_field = scalar_array_field_element(&field).map(|(_, ty)| ty);
                (
                    lowered_field_expression(pointer, &field),
                    Some(field.interface_type),
                    field.array_element_width(),
                    field.indexed_type(),
                    field_memory_pointer,
                    field.offset,
                )
            } else {
                indexed_scalar_field = None;
                (
                    self.resolve_field_load(base, &field_name)?,
                    None,
                    None,
                    None,
                    false,
                    crate::kernel::LayoutOffset::Bytes(0),
                )
            };
            if scalar_field
                && self.peek() == Some(&Token::LBracket)
                && self.contract_bracket_is_range()
            {
                return Err(self.error(format!(
                    "field `{field_name}` is one value, not a pointer or an array, so it takes no range; write the field alone"
                )));
            }
            let range_base = if field_memory_pointer
                && self.peek() == Some(&Token::LBracket)
                && self.contract_bracket_is_range()
            {
                match &lowered {
                    // An inline array field already denotes its address and
                    // carries its element type; unwrapping it to the raw byte
                    // pointer would index the range in four-byte cells. Keep
                    // the typed base so the slice keeps the element width.
                    ProgramExpression::TypedLoad {
                        value_type: ProgramType::Array(..),
                        ..
                    } => None,
                    ProgramExpression::TypedLoad { pointer, .. } => Some((**pointer).clone()),
                    _ => None,
                }
            } else {
                None
            };
            surface_base = SyntaxTerm::Field {
                base: Box::new(surface_base),
                field: field_name,
                field_type,
                lowered: lowered.clone(),
                offset_bytes: field_offset_bytes,
            };
            base = range_base.unwrap_or(lowered);
            place_type = next_type;
            struct_array_element_width = next_array_element_width;
            struct_array_type = next_array_type;
        }
        if let Some(element_type) = indexed_scalar_field
            && self.peek() != Some(&Token::LBracket)
        {
            // The lowered base already addresses the selected scalar element.
            // Retain the complete written place, including every subscript,
            // instead of losing it in the field's byte-address arithmetic.
            let address = ProgramExpression::AddressOf(Box::new(ProgramExpression::TypedLoad {
                pointer: Box::new(base.clone()),
                value_type: element_type,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            }));
            return Ok(vec![ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base,
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(1),
                surface: ContractSegmentSurface::Range {
                    base: SyntaxTerm::CUnary {
                        operand: Box::new(surface_base),
                        op: CUnaryOp::split(&address)
                            .expect("an address is a unary C operation")
                            .0,
                    },
                    start: SyntaxTerm::ProgramExpression(
                        crate::kernel::program_expression::int32_literal(0),
                    ),
                    end: SyntaxTerm::ProgramExpression(
                        crate::kernel::program_expression::int32_literal(1),
                    ),
                },
            }]);
        }
        // A struct reference written alone is the struct it refers to.
        let carries_reference = |binding: &crate::kernel::BindingName| {
            binding.reference_referent().is_some_and(|referent| {
                self.names
                    .contains(NameKind::ReferenceParameter, referent.source_name())
            })
        };
        let names_reference = matches!(&surface_base,
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binding))
                if carries_reference(binding));
        let names_scalar_referent = matches!(&surface_base,
            SyntaxTerm::ProgramExpression(ProgramExpression::Index(carrier, _))
                if matches!(carrier.as_ref(), ProgramExpression::Variable(binding) if carries_reference(binding)));

        if dereference && (names_reference || names_scalar_referent) {
            return Err(self.error(
                "a reference parameter already names what it refers to; write it without `*`",
            ));
        }
        // Written alone, a scalar referent is the one element behind its
        // carrier, typed and sized by the carrier.
        if names_scalar_referent
            && self.peek() != Some(&Token::LBracket)
            && let ProgramExpression::Index(carrier, _) = &base
        {
            // A referent of an abstract type is its whole object: the
            // `sizeof(T)` bytes from the carrier, as `*p` is.
            if let ProgramExpression::Variable(binding) = carrier.as_ref()
                && let Some(parameter) = self.abstract_referent(binding)
            {
                let start = crate::kernel::program_expression::uint64_literal(0);
                let end = parameter.size_expression();
                return Ok(vec![ContractSegment {
                    element_type: Some(ProgramType::Parameter(parameter)),
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base: (**carrier).clone(),
                    start: start.clone(),
                    end: end.clone(),
                    surface: ContractSegmentSurface::Range {
                        base: SyntaxTerm::ProgramExpression((**carrier).clone()),
                        start: SyntaxTerm::ProgramExpression(start),
                        end: SyntaxTerm::ProgramExpression(end),
                    },
                }]);
            }
            let (start, end) = (
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(1),
            );
            return Ok(vec![ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: (**carrier).clone(),
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: SyntaxTerm::ProgramExpression((**carrier).clone()),
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            }]);
        }
        // Written alone, a struct reference is the object it refers to.
        let dereference = dereference
            || (names_reference
                && matches!(base, ProgramExpression::Variable(_))
                && self.peek() != Some(&Token::LBracket));
        if dereference {
            if self.peek() == Some(&Token::LBracket) {
                return Err(self.error(
                    "`*` names one object and takes no range; write the range on the pointer, as in `p[lo..hi]`",
                ));
            }
            if !dereferences_pointer {
                return Err(self.error("`*` expects a pointer"));
            }
            // `*bytes` of a slice is the whole slice, as `*value` is the
            // one object a reference refers to.
            if let Some(name) = &rust_slice
                && matches!(base, ProgramExpression::SliceData(_))
            {
                let end = ProgramExpression::SliceLength(Box::new(ProgramExpression::Variable(
                    name.as_str().into(),
                )));
                let end_expression = SyntaxTerm::ProgramExpression(end.clone());
                let start = crate::kernel::program_expression::int32_literal(0);
                return Ok(vec![ContractSegment {
                    element_type: None,
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base,
                    start: start.clone(),
                    end,
                    surface: ContractSegmentSurface::Range {
                        base: surface_base,
                        start: SyntaxTerm::ProgramExpression(start),
                        end: end_expression,
                    },
                }]);
            }
            // `*p` of a value of an abstract type is its whole object: the
            // `sizeof(T)` bytes from `p`, a size the type fixes and Click
            // does not know.
            if let ProgramExpression::Variable(binding) = &base
                && let Some(parameter) = self.abstract_referent(binding)
            {
                let start = crate::kernel::program_expression::uint64_literal(0);
                let end = parameter.size_expression();
                return Ok(vec![ContractSegment {
                    element_type: Some(ProgramType::Parameter(parameter)),
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base,
                    start: start.clone(),
                    end: end.clone(),
                    surface: ContractSegmentSurface::Range {
                        base: surface_base,
                        start: SyntaxTerm::ProgramExpression(start),
                        end: SyntaxTerm::ProgramExpression(end),
                    },
                }]);
            }
            let (start, end) = (
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(1),
            );
            let Some(layout) = self.record_range_layout(place_type)? else {
                let element_type = boolean_referent(place_type);
                return Ok(vec![ContractSegment {
                    element_type,
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base,
                    start: start.clone(),
                    end: end.clone(),
                    surface: ContractSegmentSurface::Range {
                        base: surface_base,
                        start: SyntaxTerm::ProgramExpression(start),
                        end: SyntaxTerm::ProgramExpression(end),
                    },
                }]);
            };
            return Ok(vec![Self::object_segment(base, layout)]);
        }
        // A declared record owns all its storage. Retain its imported ABI
        // so input cells use the declared field types.
        if postfixes == 0
            && self.peek() != Some(&Token::LBracket)
            && let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = &surface_base
        {
            let object = if name.named().is_none() {
                self.local_bindings
                    .info(name)
                    .filter(|info| info.aggregate())
                    .and_then(SourceBindingInfo::struct_name)
                    .map(|name| (name, ProgramExpression::AddressOf(Box::new(base.clone()))))
            } else if let Some(name) = name.named() {
                if !self.names.program_parameter_types.contains_key(name)
                    && let Some(StorageDeclaration::Complete(ProgramType::Struct(id))) =
                        self.names.object_declarations.get(name)
                {
                    Some((
                        id.name(),
                        ProgramExpression::AddressOf(Box::new(base.clone())),
                    ))
                } else {
                    self.qualified_object(name)
                        .filter(|object| {
                            object.address.is_none()
                                && object.declaration.array_element_type().is_none()
                        })
                        .and_then(|object| Some((object.struct_name()?, object.expression.clone())))
                }
            } else {
                None
            };
            if let Some((struct_name, address)) = object {
                let layout = self
                    .record_range_layout(Some(InterfaceType::struct_type(struct_name)))?
                    .expect("a named struct has a layout");
                let mut segment = Self::object_segment(address, layout.clone());
                segment.surface = ContractSegmentSurface::ObjectPlace {
                    name: name.clone(),
                    layout,
                };
                return Ok(vec![segment]);
            }
        }
        // A range with no preceding subscript names a flat run of cells.
        // Project it before retaining the qualified spelling and its value.
        if self.peek() == Some(&Token::LBracket)
            && let Some(ty) = scalar_array_type
        {
            base = flattened_array_base(base, ty);
        }
        // A range over a qualified object keeps its written spelling with
        // the object it resolves to, as a qualified name elsewhere in a
        // clause carries it, so the range elaborates from that object's
        // declared type.
        if self.peek() == Some(&Token::LBracket)
            && let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) = &surface_base
            && self.qualified_object(name).is_some()
        {
            surface_base = SyntaxTerm::QualifiedC {
                name: name.clone(),
                lowered: base.clone(),
            };
        }
        // A place written alone is its own storage: one element at its
        // address.
        if self.peek() != Some(&Token::LBracket) {
            if let ProgramExpression::Variable(crate::kernel::BindingName::Named(name)) = &base
                && self.named_struct(name).is_some()
                && !names_aggregate_object
            {
                return Err(self.error(format!(
                    "`{name}` alone names the variable that holds the pointer, which a contract cannot own; write `*{name}` for the object it points at"
                )));
            }
            // A `_Bool` object's clause carries the fact about its byte
            // (`object_boolean_facts`).
            let element_type = matches!(
                &surface_base,
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) if self.names.boolean_objects.contains(name)
            )
            .then_some(ProgramType::Bool);
            let base = match base {
                ProgramExpression::TypedLoad { pointer, .. } => *pointer,
                ProgramExpression::Value(literal_value)
                    if let Some(_) = literal_value.value().pointer() =>
                {
                    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) =
                        &surface_base
                    else {
                        return Err(self.error("this C expression has no storage to own"));
                    };
                    name.named()
                        .and_then(|name| self.qualified_object(name))
                        .and_then(|object| object.address.clone())
                        .ok_or_else(|| self.error("this C expression has no storage to own"))?
                }
                expression => ProgramExpression::AddressOf(Box::new(expression)),
            };
            let address = ProgramExpression::AddressOf(Box::new(
                contract_expression_as_program_expression(&surface_base).expect("C segment base"),
            ));
            // A whole qualified object is the address of the object its
            // written spelling resolves to.
            let surface_base = match &surface_base {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) if let Some(object) = self.qualified_object(name) => SyntaxTerm::CUnary {
                    operand: Box::new(SyntaxTerm::QualifiedC {
                        name: name.clone(),
                        lowered: object.expression.clone(),
                    }),
                    op: CUnaryOp::AddressOf { member: None },
                },
                // Preserve the selected place, including a model accessor
                // or a qualified root, when taking an element's address.
                SyntaxTerm::Index(..) | SyntaxTerm::ArrayIndex { .. } => SyntaxTerm::CUnary {
                    operand: Box::new(surface_base),
                    op: CUnaryOp::AddressOf { member: None },
                },
                _ => SyntaxTerm::ProgramExpression(address),
            };
            return Ok(vec![ContractSegment {
                element_type,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base,
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(1),
                surface: ContractSegmentSurface::Range {
                    base: surface_base,
                    start: SyntaxTerm::ProgramExpression(
                        crate::kernel::program_expression::int32_literal(0),
                    ),
                    end: SyntaxTerm::ProgramExpression(
                        crate::kernel::program_expression::int32_literal(1),
                    ),
                },
            }]);
        }
        // Preserve object counts. Multiplying source int32 bounds by the
        // struct's word count invents a signed-overflow obligation for a
        // perfectly valid pointer range; the kernel range carries its stride.
        let range_layout = self.record_range_layout(place_type)?;
        if let Some(layout) = range_layout
            .as_ref()
            .and_then(|layout| layout.layout.symbolic_layout())
        {
            let name = layout.value_type().name();
            return Err(self.error(format!(
                "a range cannot step over `{name}`, whose size depends on a type argument; for the whole object at `p`, write `*p`"
            )));
        }
        self.expect(Token::LBracket)?;
        let start_expression = self.parse_contract_expression()?;
        let mut start = resource_body_program_expression(&start_expression).ok_or_else(|| {
            self.error(
                "memory segment start must be a current C expression or a scalar field of the resource being defined",
            )
        })?;
        self.expect(Token::DotDot)?;
        let end_expression = self.parse_contract_expression()?;
        let mut end = resource_body_program_expression(&end_expression).ok_or_else(|| {
            self.error(
                "memory segment end must be a current C expression or a scalar field of the resource being defined",
            )
        })?;
        self.expect(Token::RBracket)?;
        if let Some(offset) = scalar_range_offset {
            start = ProgramExpression::Add(Box::new(offset.clone()), Box::new(start));
            end = ProgramExpression::Add(Box::new(offset), Box::new(end));
        }
        // `b[0..1]` is `*b`.
        let constant = super::validation::constant_program_expression_i64;
        let element_type = boolean_referent(place_type)
            .filter(|_| constant(&start) == Some(0) && constant(&end) == Some(1));
        let segment = ContractSegment {
            element_type,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base,
            start,
            end,
            surface: match range_layout {
                Some(layout) => ContractSegmentSurface::RecordRange {
                    base: surface_base,
                    start: start_expression,
                    end: end_expression,
                    layout,
                },
                None => ContractSegmentSurface::Range {
                    base: surface_base,
                    start: start_expression,
                    end: end_expression,
                },
            },
        };
        // An instance reads the clause at its own types, where a range counts
        // the elements its base points to. A range up to `sizeof(T)` counts
        // bytes at every instance only from a pointer to bytes.
        let counts_bytes = place_type
            .and_then(|ty| ty.pointee().or_else(|| ty.indexed_leaf_type()))
            .is_some_and(|ty| {
                let ty = ty.to_kernel_type();
                !matches!(ty, ProgramType::Parameter(_)) && ty.byte_width() == 1
            });
        if segment.spans_symbolic_object() && !counts_bytes {
            return Err(self.error(
                "a range up to a type argument's `sizeof` counts bytes, but its base does not point to bytes; for the whole object at `p`, write `*p`, or cast the base, as in `(p as (uint8 *))`",
            ));
        }
        Ok(vec![segment])
    }

    fn record_range_layout(
        &self,
        place_type: Option<InterfaceType>,
    ) -> Result<Option<std::sync::Arc<RecordRangeLayout>>, ClickError> {
        let owner = place_type.map(Self::member_owner);
        let layout = if let Some(tag) = owner.and_then(InterfaceType::struct_name) {
            self.struct_layouts
                .get(tag)
                .ok_or_else(|| {
                    self.error(format!(
                        "a whole object needs an imported layout for `struct {tag}`"
                    ))
                })?
                .clone()
                .named(tag)
        } else if let Some(tag) = owner.and_then(InterfaceType::union_name) {
            self.union_layouts
                .get(tag)
                .ok_or_else(|| {
                    self.error(format!(
                        "a whole object needs an imported layout for `union {tag}`"
                    ))
                })?
                .record_layout(tag)
        } else {
            return Ok(None);
        };
        Ok(Some(std::sync::Arc::new(RecordRangeLayout { layout })))
    }

    /// One complete object at `base`.
    fn object_segment(
        base: ProgramExpression,
        layout: std::sync::Arc<RecordRangeLayout>,
    ) -> ContractSegment {
        // A symbolic struct's object is its `sizeof` bytes from `p`.
        if let crate::kernel::LayoutSize::Of(symbolic) = layout.layout.size() {
            let start = crate::kernel::program_expression::uint64_literal(0);
            let end = symbolic.size_expression();
            let surface_base = SyntaxTerm::ProgramExpression(base.clone());
            // The range is in bytes, as its `sizeof` end says; the base keeps
            // the pointer's own bounds.
            return ContractSegment {
                element_type: Some(ProgramType::Parameter(symbolic.value_type())),
                uninitialized: false,
                state: ContractSegmentState::Current,
                base,
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: surface_base,
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            };
        }
        ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base,
            start: crate::kernel::program_expression::int32_literal(0),
            // A zero-sized object owns the empty byte range. Its record
            // type stays on the surface, but there is no element to step by.
            end: crate::kernel::program_expression::int32_literal(u32::from(
                layout.layout.size_bytes() != 0,
            )),
            surface: ContractSegmentSurface::Object(layout),
        }
    }

    fn aggregate_field_segments(
        &self,
        base: ProgramExpression,
        surface_base: SyntaxTerm,
        field_name: &str,
        field: &ResolvedField,
    ) -> Result<Vec<ContractSegment>, ClickError> {
        let Some(struct_name) = field.interface_type.without_array_bounds().struct_name() else {
            return Err(self.error(format!(
                "aggregate field `{field_name}` has no embedded struct layout"
            )));
        };
        // Keep the aggregate member's checked bounds while expanding its
        // ownership into leaf slots. The C member selector needs those bounds
        // before it can select a leaf through the enclosing aggregate.
        let base = self.member_field_pointer(base, field);
        let retain_surface_base = |mut segments: Vec<ContractSegment>| {
            for segment in &mut segments {
                if let ContractSegmentSurface::Field { base, .. } = &mut segment.surface {
                    *base = Some(Box::new(surface_base.clone()));
                }
            }
            segments
        };
        if let Some(element_width) = field.array_element_width() {
            let (_, element_count) = field
                .interface_type
                .flat_array_parts()
                .expect("struct array");
            let shape = &field.interface_type.array_shape().expect("struct array");
            let mut segments = Vec::new();
            for flat_index in 0..element_count {
                let element_offset = flat_index.checked_mul(element_width).ok_or_else(|| {
                    self.error(format!(
                        "embedded struct array field `{field_name}` offset overflows"
                    ))
                })?;
                let path = row_major_index_path(flat_index, shape);
                self.append_aggregate_leaf_segments(
                    &mut segments,
                    base.clone(),
                    struct_name,
                    element_offset,
                    &format!("{field_name}{path}"),
                )?;
            }
            return Ok(retain_surface_base(segments));
        }

        let mut segments = Vec::new();
        self.append_aggregate_leaf_segments(&mut segments, base, struct_name, 0, field_name)?;
        Ok(retain_surface_base(segments))
    }

    fn append_aggregate_leaf_segments(
        &self,
        segments: &mut Vec<ContractSegment>,
        base: ProgramExpression,
        struct_name: &str,
        base_offset: u32,
        name_prefix: &str,
    ) -> Result<(), ClickError> {
        let layout = self.struct_layouts.get(struct_name).ok_or_else(|| {
            self.error(format!(
                "unknown embedded struct declaration `{struct_name}`"
            ))
        })?;
        for (field_name, _) in layout.fields_in_order() {
            let resolved =
                self.resolve_struct_field_metadata(struct_name, field_name, FieldUse::Resource)?;
            let full_name = format!("{name_prefix}.{field_name}");
            if let Some(nested_name) = resolved.interface_type.without_array_bounds().struct_name()
            {
                if resolved.array_element_width().is_some() {
                    self.append_aggregate_array_leaf_segments(
                        segments,
                        base.clone(),
                        base_offset,
                        &resolved,
                        nested_name,
                        &full_name,
                    )?;
                } else {
                    let nested_offset = base_offset
                        .checked_add(resolved.offset_bytes().ok_or_else(|| {
                            self.error("a symbolic struct's fields have no byte offsets")
                        })?)
                        .ok_or_else(|| self.error("aggregate field offset overflows"))?;
                    self.append_aggregate_leaf_segments(
                        segments,
                        base.clone(),
                        nested_name,
                        nested_offset,
                        &full_name,
                    )?;
                }
                continue;
            }
            if resolved.interface_type.union_name().is_some() {
                return Err(self.error(format!(
                    "aggregate field `{full_name}` contains an unsupported union"
                )));
            }
            let absolute_offset =
                base_offset
                    .checked_add(resolved.offset_bytes().ok_or_else(|| {
                        self.error("a symbolic struct's fields have no byte offsets")
                    })?)
                    .ok_or_else(|| self.error("aggregate field offset overflows"))?;
            let absolute_end = base_offset
                .checked_add(resolved.slot_end_bytes)
                .ok_or_else(|| self.error("aggregate field size overflows"))?;
            let mut absolute = resolved.clone();
            absolute.offset = absolute_offset.into();
            absolute.slot_end_bytes = absolute_end;
            self.validate_field_place(&absolute)?;
            segments.push(Self::field_segment_from_metadata(
                base.clone(),
                // An aggregate leaf's name is already the whole dotted path
                // from this base, so it prints beside the lowered base.
                None,
                &full_name,
                &absolute,
            ));
        }
        Ok(())
    }

    fn append_aggregate_array_leaf_segments(
        &self,
        segments: &mut Vec<ContractSegment>,
        base: ProgramExpression,
        base_offset: u32,
        field: &ResolvedField,
        struct_name: &str,
        name_prefix: &str,
    ) -> Result<(), ClickError> {
        let element_width = field.array_element_width().ok_or_else(|| {
            self.error(format!(
                "aggregate field `{name_prefix}` has no element width"
            ))
        })?;
        let (_, element_count) = field
            .interface_type
            .flat_array_parts()
            .expect("struct array");
        let shape = &field.interface_type.array_shape().expect("struct array");
        for flat_index in 0..element_count {
            let offset =
                base_offset
                    .checked_add(field.offset_bytes().ok_or_else(|| {
                        self.error("a symbolic struct's fields have no byte offsets")
                    })?)
                    .ok_or_else(|| self.error("aggregate field offset overflows"))?
                    .checked_add(flat_index.checked_mul(element_width).ok_or_else(|| {
                        self.error(format!("aggregate field `{name_prefix}` offset overflows"))
                    })?)
                    .ok_or_else(|| self.error("aggregate field offset overflows"))?;
            let path = row_major_index_path(flat_index, shape);
            self.append_aggregate_leaf_segments(
                segments,
                base.clone(),
                struct_name,
                offset,
                &format!("{name_prefix}{path}"),
            )?;
        }
        Ok(())
    }

    fn resolve_field_segment(
        &self,
        base: ProgramExpression,
        surface_base: Option<SyntaxTerm>,
        field_name: &str,
    ) -> Result<ContractSegment, ClickError> {
        let Some(field) = self.resolve_field_metadata(&base, field_name, FieldUse::Resource)?
        else {
            // A base whose layout this parse cannot name, such as a loaded
            // pointer, keeps its field name for later lowering to resolve.
            return Ok(ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base,
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(1),
                surface: ContractSegmentSurface::Field {
                    base: surface_base.map(Box::new),
                    name: field_name.to_string(),
                    ty: None,
                },
            });
        };
        self.validate_field_place(&field)?;
        Ok(Self::field_segment_from_metadata(
            base,
            surface_base,
            field_name,
            &field,
        ))
    }

    fn field_segment_from_metadata(
        base: ProgramExpression,
        surface_base: Option<SyntaxTerm>,
        field_name: &str,
        field: &ResolvedField,
    ) -> ContractSegment {
        if let Some((_, length)) = field.interface_type.flat_array_parts() {
            let field_base =
                crate::kernel::program_expression::pointer_offset_bytes(base, field.offset);
            return ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: ProgramExpression::TypedLoad {
                    pointer: Box::new(field_base),
                    value_type: field.interface_type.to_kernel_type(),
                    volatile: false,
                    pointee_constant: field.pointee_constant,
                    access_class: None,
                    source: Default::default(),
                },
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(length),
                surface: ContractSegmentSurface::Field {
                    base: surface_base.map(Box::new),
                    name: field_name.to_string(),
                    ty: Some(field.interface_type.to_kernel_type()),
                },
            };
        }
        let element_width =
            ContractSegment::field_storage_type(field.interface_type.to_kernel_type()).byte_width();
        let Some(offset_bytes) = field.offset_bytes() else {
            // A symbolic layout's field, at its `offsetof`. A value of an
            // abstract type is the bytes of its extent, as a dereference of
            // a pointer to one reaches; any other field is its own width in
            // the units a concrete layout's field has.
            let field_pointer =
                crate::kernel::program_expression::pointer_offset_bytes(base, field.offset);
            if let InterfaceType::Parameter(parameter) = field.interface_type
                && parameter.has_abstract_size()
            {
                let start = crate::kernel::program_expression::uint64_literal(0);
                let end = parameter.size_expression();
                return ContractSegment {
                    element_type: None,
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base: field_pointer,
                    start,
                    end,
                    surface: ContractSegmentSurface::Field {
                        base: surface_base.map(Box::new),
                        name: field_name.to_string(),
                        ty: Some(field.interface_type.to_kernel_type()),
                    },
                };
            }
            return ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: field_pointer,
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(
                    field.byte_width.div_ceil(element_width).max(1),
                ),
                surface: ContractSegmentSurface::Field {
                    base: surface_base.map(Box::new),
                    name: field_name.to_string(),
                    ty: Some(field.interface_type.to_kernel_type()),
                },
            };
        };
        if !field.counts_cells() {
            return ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: crate::kernel::program_expression::pointer_offset_bytes(base, field.offset),
                start: crate::kernel::program_expression::int32_literal(0),
                end: crate::kernel::program_expression::int32_literal(1),
                surface: ContractSegmentSurface::Field {
                    base: surface_base.map(Box::new),
                    name: field_name.to_string(),
                    ty: Some(field.interface_type.to_kernel_type()),
                },
            };
        }
        let start = offset_bytes / element_width;
        let end = field.slot_end_bytes / element_width;
        ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base,
            start: crate::kernel::program_expression::int32_literal(start),
            end: crate::kernel::program_expression::int32_literal(end),
            surface: ContractSegmentSurface::Field {
                base: surface_base.map(Box::new),
                name: field_name.to_string(),
                ty: Some(field.interface_type.to_kernel_type()),
            },
        }
    }

    fn resolve_field_load(
        &self,
        base: ProgramExpression,
        field_name: &str,
    ) -> Result<ProgramExpression, ClickError> {
        self.refuse_trait_receiver_field(
            named_place_base(&base).and_then(crate::kernel::BindingName::named),
        )?;
        let Some(field) = self.resolve_field_metadata(&base, field_name, FieldUse::Load)? else {
            return Ok(ProgramExpression::Load(Box::new(base)));
        };
        Ok(ProgramExpression::TypedLoad {
            pointer: Box::new(self.member_field_pointer(base, &field)),
            value_type: field.interface_type.to_kernel_type(),
            volatile: false,
            pointee_constant: field.pointee_constant,
            access_class: None,
            source: Default::default(),
        })
    }

    /// A crate trait method's interface does not know its receiver's type,
    /// so it has no field of `self` to read.
    fn refuse_trait_receiver_field(&self, base: Option<&str>) -> Result<(), ClickError> {
        if self.rust_trait_interface.is_some() && base == Some("self") {
            return Err(self.error(
                "a trait method's interface reads nothing through `self`, whose type it does not know",
            ));
        }
        Ok(())
    }

    fn resolve_c_field_load(
        &self,
        base: CExpression,
        field_name: &str,
    ) -> Result<Option<CExpression>, ClickError> {
        if let CExpression::Variable(name) = &base {
            self.refuse_trait_receiver_field(name.named())?;
        }
        let struct_name = match &base {
            CExpression::Variable(base_name) => self.binding_struct_name(base_name),
            CExpression::Field { field_type, .. } => {
                field_type.pointee().and_then(InterfaceType::struct_name)
            }
            CExpression::AggregateAddress { struct_name, .. } => Some(struct_name.as_str()),
            CExpression::Cast { interface_type, .. } => interface_type
                .pointee()
                .and_then(InterfaceType::struct_name),
            _ => None,
        };
        if let Some(struct_name) = struct_name {
            let field =
                self.resolve_struct_field_metadata(struct_name, field_name, FieldUse::Load)?;
            let pointer = offset_c_field_pointer(base.clone(), field.offset.concrete());
            return Ok(Some(
                if let Some(union_name) = field.interface_type.union_name() {
                    CExpression::UnionAddress {
                        pointer: Box::new(pointer),
                        union_name: union_name.to_owned(),
                    }
                } else if let Some(struct_name) = field.interface_type.struct_name() {
                    CExpression::AggregateAddress {
                        pointer: Box::new(pointer),
                        struct_name: struct_name.to_owned(),
                    }
                } else {
                    CExpression::Field {
                        pointer: Box::new(pointer),
                        field_type: field.interface_type,
                        pointee_constant: field.pointee_constant,
                        source: None,
                        access_class: None,
                    }
                },
            ));
        }
        if let CExpression::UnionAddress { union_name, .. } = &base {
            let field = self.resolve_union_field_metadata(union_name, field_name)?;
            let union_name = union_name.clone();
            let pointer = offset_c_field_pointer(base, field.offset.concrete());
            let pointer = if field.is_flat_array() {
                CExpression::Subobject {
                    pointer: Box::new(pointer),
                    width: field.byte_width,
                }
            } else {
                pointer
            };
            return Ok(Some(CExpression::UnionField {
                pointer: Box::new(pointer),
                field_type: field.interface_type,
                union_name,
                pointee_constant: field.pointee_constant,
            }));
        }
        Ok(None)
    }

    fn resolve_field_metadata(
        &self,
        base: &ProgramExpression,
        field_name: &str,
        usage: FieldUse,
    ) -> Result<Option<ResolvedField>, ClickError> {
        let Some(base_name) = named_place_base(base) else {
            return Ok(None);
        };
        let Some(struct_name) = self.binding_struct_name(base_name) else {
            if let Some(name) = base_name.named() {
                self.reject_non_struct_arm_base(name, field_name)?;
            }
            return Ok(None);
        };
        if !self.struct_layouts.contains_key(struct_name) {
            return Ok(None);
        }
        self.resolve_struct_field_metadata(struct_name, field_name, usage)
            .map(Some)
    }

    /// Finds the struct layout reached by a contract expression, retaining
    /// the layout through an entry-state or recorded-state wrapper. The
    /// pointer value may come from another state while a later field load
    /// still reads the surrounding state.
    fn binding_struct_name(&self, binding: &crate::kernel::BindingName) -> Option<&str> {
        match binding {
            crate::kernel::BindingName::ReferenceCarrier(referent) => {
                self.binding_struct_name(referent)
            }
            crate::kernel::BindingName::ContractException => None,
            crate::kernel::BindingName::Generated(id) => {
                self.let_operands.get(id)?.ty?.pointee()?.struct_name()
            }
            crate::kernel::BindingName::ContractResult => self.named_struct("result"),
            crate::kernel::BindingName::Static(_) | crate::kernel::BindingName::Local(_) => {
                self.local_bindings.info(binding)?.struct_name()
            }
            crate::kernel::BindingName::Named(name) => self.named_struct(name),
        }
    }
    fn binding_is_aggregate(&self, binding: &crate::kernel::BindingName) -> bool {
        match binding {
            crate::kernel::BindingName::ReferenceCarrier(_) => false,
            crate::kernel::BindingName::ContractException
            | crate::kernel::BindingName::Generated(_) => false,
            crate::kernel::BindingName::ContractResult => {
                self.names.object_declarations.contains_key("result")
            }
            crate::kernel::BindingName::Static(id) => self
                .local_bindings
                .statics
                .get(id)
                .is_some_and(|info| info.aggregate()),
            crate::kernel::BindingName::Local(id) => self
                .local_bindings
                .declarations
                .get(id)
                .is_some_and(|info| info.aggregate()),
            crate::kernel::BindingName::Named(name) => {
                self.names.object_declarations.contains_key(name)
            }
        }
    }

    /// The name of the datatype whose one constructor is a value of struct
    /// `struct_name`: its fields are the struct's, each the value its field
    /// holds, an embedded struct's its own struct value. A struct with an
    /// array, union or bit field has no value here.
    fn cached_struct_value(&self, name: &str) -> &super::struct_values::StructValue {
        self.struct_value_types[name]
            .struct_value()
            .expect("struct value type records its fields")
    }

    fn struct_value_type(&mut self, struct_name: &str) -> Result<String, ClickError> {
        if let Some(definition) = self.struct_value_types.get(struct_name) {
            return Ok(definition.name.clone());
        }
        let Some(layout) = self.struct_layouts.get(struct_name).cloned() else {
            return Err(self.error(format!("unknown struct declaration `{struct_name}`")));
        };
        let mut fields = Vec::new();
        let mut field_names = Vec::new();
        for (field_name, field) in layout.fields_in_order() {
            field_names.push(field_name.to_string());
            if field.interface_type().array_length().is_some()
                || field.interface_type().union_name().is_some()
                || field.is_long_double()
            {
                return Err(self.error(format!(
                    "struct `{struct_name}` has no value in a contract: its field `{field_name}` is an array, a union or a `long double`"
                )));
            }
            fields.push(match field.struct_name() {
                Some(nested) if !field.interface_type().is_thin_pointer() => {
                    let nested = nested.to_string();
                    AlgebraicFieldType::Algebraic {
                        name: self.struct_value_type(&nested)?,
                        arguments: Vec::new(),
                    }
                }
                _ => AlgebraicFieldType::C {
                    interface_type: field.interface_type(),
                    object_class: None,
                },
            });
        }
        if layout.has_bit_fields() {
            return Err(self.error(format!(
                "struct `{struct_name}` has no value in a contract: it has bit fields"
            )));
        }
        // A C struct's value type is named `struct tag`, which no Click
        // datatype, C alias or field can spell; a Rust struct's is its
        // importer name.
        let name = if self.language == SourceLanguage::Rust {
            struct_name.to_string()
        } else {
            format!("struct {struct_name}")
        };
        self.struct_value_types.insert(
            struct_name.to_string(),
            AlgebraicTypeDefinition {
                name: name.clone(),
                type_parameters: Vec::new(),
                variants: vec![AlgebraicVariantDefinition {
                    name: name.clone(),
                    fields,
                }],
                primitive: false,
                struct_value: Some(crate::surface::struct_values::StructValue::new(
                    field_names,
                    self.language == SourceLanguage::Rust,
                )),
            },
        );
        Ok(name)
    }

    /// The alignment of the type `alignof(...)` names, after its `(`: a
    /// struct's layout alignment or a scalar's ABI alignment, a number; or,
    /// for an abstract type, the type itself, whose alignment is its
    /// `alignof(T)` term (`design/abstract-types.md`).
    fn parse_alignof_operand(&mut self) -> Result<Alignment, ClickError> {
        let struct_alignment = |parser: &Self, name: &str| {
            parser
                .struct_layouts
                .get(name)
                .map(crate::languages::interface::RecordLayout::alignment_bytes)
                .map(Alignment::Bytes)
                .ok_or_else(|| parser.error(format!("unknown struct declaration `{name}`")))
        };
        if self.peek_ident() == Some("struct") {
            self.position += 1;
            let name = self.expect_ident("struct name")?;
            return struct_alignment(self, &name);
        }
        let parsed_type = if self.verifies_rust() {
            self.parse_rust_type()?
        } else {
            self.parse_type()?
        };
        if let InterfaceType::Parameter(parameter) = parsed_type.interface_type
            && parameter.has_abstract_size()
        {
            return Ok(Alignment::Of(parameter));
        }
        match parsed_type.interface_type.struct_name() {
            Some(name) => struct_alignment(self, name),
            _ => Ok(Alignment::Bytes(
                parsed_type.interface_type.abi_alignment_bytes(),
            )),
        }
    }

    /// Parse `offsetof(record, field)` using the selected record declaration.
    fn parse_offsetof_expression(&mut self) -> Result<ProgramExpression, ClickError> {
        let parsed_type = if self.verifies_rust() {
            self.parse_rust_type()?
        } else {
            self.parse_type()?
        };
        let Some(name) = parsed_type.interface_type.struct_name() else {
            return Err(self.error("`offsetof` expects a record type"));
        };
        self.expect(Token::Comma)?;
        let field = self.expect_ident("field name")?;
        self.expect(Token::RParen)?;
        let layout = self
            .struct_layouts
            .get(name)
            .ok_or_else(|| self.error(format!("unknown struct declaration `{name}`")))?;
        let offset = layout
            .field(&field)
            .ok_or_else(|| self.error(format!("struct `{name}` has no field `{field}`")))?
            .offset();
        Ok(match offset {
            crate::kernel::LayoutOffset::Bytes(bytes) => {
                crate::kernel::program_expression::uint64_literal(u64::from(bytes))
            }
            crate::kernel::LayoutOffset::Field(layout, field) => {
                layout.offset_program_expression(field)
            }
        })
    }

    /// A struct value written by its fields: `(struct pair){ .x = a, .y = b }`
    /// in C and `crate_name::Pair { x: a, y: b }` in Rust. Every field is
    /// named once; the value is the struct's constructor of them.
    fn parse_struct_value_literal(&mut self) -> Result<Option<SyntaxTerm>, ClickError> {
        let start = self.position;
        let (struct_name, rust) = if self.peek() == Some(&Token::LParen)
            && matches!(self.tokens.get(start + 1), Some(Token::Ident(word)) if word == "struct")
            && let Some(Token::Ident(name)) = self.tokens.get(start + 2)
            && self.tokens.get(start + 3) == Some(&Token::RParen)
            && self.tokens.get(start + 4) == Some(&Token::LBrace)
        {
            let name = name.clone();
            self.position = start + 5;
            (name, false)
        } else if self.language == SourceLanguage::Rust {
            let mut index = start;
            let mut segments = Vec::new();
            loop {
                let Some(Token::Ident(segment)) = self.tokens.get(index) else {
                    return Ok(None);
                };
                segments.push(segment.clone());
                index += 1;
                if self.tokens.get(index) == Some(&Token::ColonColon) {
                    index += 1;
                } else {
                    break;
                }
            }
            // Expansion spells a fieldless record as `crate_name::Marker {}`.
            // The layout below still requires every declared field.
            if segments.len() < 2
                || self.tokens.get(index) != Some(&Token::LBrace)
                || !matches!(
                    self.tokens.get(index + 1..),
                    Some([Token::RBrace, ..] | [Token::Ident(_), Token::Colon, ..])
                )
            {
                return Ok(None);
            }
            let name =
                crate::languages::rust::names::qualified_name(segments.iter().map(String::as_str));
            if !self.struct_layouts.contains_key(&name) {
                return Ok(None);
            }
            self.position = index + 1;
            (name, true)
        } else {
            return Ok(None);
        };
        if !self.struct_layouts.contains_key(&struct_name) {
            return Err(self.error(format!("unknown struct declaration `{struct_name}`")));
        }
        let type_name = self.struct_value_type(&struct_name)?;
        let mut values = BTreeMap::new();
        while self.peek() != Some(&Token::RBrace) {
            if !rust {
                self.expect(Token::Dot)?;
            }
            let field = self.expect_field_name()?;
            if rust {
                self.expect(Token::Colon)?;
            } else {
                self.expect(Token::Equal)?;
            }
            let value = self.parse_contract_expression()?;
            if values.insert(field.clone(), value).is_some() {
                return Err(self.error(format!("field `{field}` is written twice")));
            }
            if self.peek() == Some(&Token::Comma) {
                self.position += 1;
            } else if self.peek() != Some(&Token::RBrace) {
                return Err(self.error("expected `,` or `}` after a struct field"));
            }
        }
        self.expect(Token::RBrace)?;
        let mut arguments = Vec::new();
        for field in self.cached_struct_value(&struct_name).fields() {
            let Some(value) = values.remove(field) else {
                return Err(self.error(format!("the struct value has no field `{field}`")));
            };
            arguments.push(value);
        }
        if let Some(field) = values.keys().next() {
            return Err(self.error(format!("struct `{struct_name}` has no field `{field}`")));
        }
        Ok(Some(SyntaxTerm::AlgebraicConstructor {
            algebraic_type: AlgebraicTypeApplication::concrete(type_name.clone()),
            variant: type_name,
            arguments,
        }))
    }

    /// The struct a member place `s->t` holds by value, at any point.
    fn embedded_struct_member(&self, expression: &SyntaxTerm) -> Option<&'static str> {
        let place = match expression {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => inner.as_ref(),
            other => other,
        };
        if !matches!(place, SyntaxTerm::Field { .. }) {
            return None;
        }
        match self.contract_place_type(place)? {
            InterfaceType::Struct(name) => InterfaceType::Struct(name).struct_name(),
            _ => None,
        }
    }

    /// A struct member is a value where one is supported, never its address.
    fn refuse_struct_member(
        &self,
        expression: &SyntaxTerm,
        position: &str,
    ) -> Result<(), ClickError> {
        if self.embedded_struct_member(expression).is_none() {
            return Ok(());
        }
        Err(self.error(format!(
            "a struct member is a value, which cannot be {position}; \
             name one of its fields, or write `&` before it for its address"
        )))
    }

    /// A by-value struct parameter or result compared whole denotes the
    /// constructor applied to each field. A local object's nominal type
    /// supports field selection but gives it no such contract value.
    fn by_value_struct_value(&mut self, operand: SyntaxTerm) -> Result<SyntaxTerm, ClickError> {
        let wrapped = |inner: SyntaxTerm, outer: &SyntaxTerm| match outer {
            SyntaxTerm::Old(_) => SyntaxTerm::Old(Box::new(inner)),
            SyntaxTerm::Exact(_) => SyntaxTerm::Exact(Box::new(inner)),
            SyntaxTerm::At { selector, .. } => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(inner),
            },
            _ => inner,
        };
        let place = match &operand {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => inner.as_ref(),
            other => other,
        };
        // An embedded struct written whole is its value, as `*p` is.
        if let Some(struct_name) = self.embedded_struct_member(place) {
            let value = self.struct_value_expression(place.clone(), struct_name)?;
            return Ok(wrapped(value, &operand));
        }
        let (SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        ))) = place
        else {
            return Ok(operand);
        };
        if name != "result" && !self.names.program_parameter_types.contains_key(name) {
            return Ok(operand);
        }
        let Some(struct_name) = self
            .named_operand_type(name)
            .and_then(InterfaceType::struct_name)
        else {
            return Ok(operand);
        };
        if !self.struct_layouts.contains_key(struct_name) {
            return Ok(operand);
        }
        let value = self.struct_value_expression(place.clone(), struct_name)?;
        Ok(wrapped(value, &operand))
    }

    /// The value of the struct `place` points at, `*place`: its type's
    /// constructor applied to each field's value, read as `place->field`.
    fn struct_value_expression(
        &mut self,
        place: SyntaxTerm,
        struct_name: &str,
    ) -> Result<SyntaxTerm, ClickError> {
        let type_name = self.struct_value_type(struct_name)?;
        let value = self.cached_struct_value(struct_name).clone();
        let base = match &place {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => contract_expression_as_program_expression(inner),
            _ => contract_expression_as_program_expression(&place),
        }
        .ok_or_else(|| self.error("a struct value requires a C pointer expression"))?;
        let mut arguments = Vec::new();
        for field_name in value.fields() {
            let field =
                self.resolve_struct_field_metadata(struct_name, field_name, FieldUse::Load)?;
            let pointer = self.member_field_pointer(base.clone(), &field);
            let access = SyntaxTerm::Field {
                base: Box::new(place.clone()),
                field: field_name.clone(),
                field_type: field.value_type(),
                lowered: lowered_field_expression(pointer, &field),
                offset_bytes: field.offset,
            };
            arguments.push(match field.interface_type.struct_name() {
                Some(nested) => self.struct_value_expression(access, nested)?,
                _ => access,
            });
        }
        Ok(SyntaxTerm::AlgebraicConstructor {
            algebraic_type: AlgebraicTypeApplication::concrete(type_name.clone()),
            variant: type_name,
            arguments,
        })
    }

    /// Only storage with an array declaration is an array here. In
    /// particular, a C parameter written as `struct tag xs[]` has already
    /// been adjusted to `struct tag *` and supports both xs->f and xs[i].f.
    fn declared_array(&self, expression: &SyntaxTerm) -> Option<StorageDeclaration> {
        let declaration = match expression {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                binding @ (crate::kernel::BindingName::ReferenceCarrier(_)
                | crate::kernel::BindingName::Local(_)
                | crate::kernel::BindingName::Static(_)),
            )) => StorageDeclaration::Complete(self.local_bindings.info(binding)?.ty?),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self
                .names
                .object_declarations
                .get(name)
                .copied()
                .or_else(|| self.qualified_object(name).map(|object| object.declaration))?,
            SyntaxTerm::QualifiedC { name, .. } => self.qualified_object(name)?.declaration,
            _ => return None,
        };
        declaration.array_element_type().map(|_| declaration)
    }

    fn named_struct(&self, name: &str) -> Option<&str> {
        if let Some(ty) = self.named_operand_type(name) {
            return ty
                .pointee()
                .or_else(|| ty.array_leaf_type())
                .unwrap_or(ty)
                .struct_name();
        }
        self.names
            .object_declarations
            .get(name)
            .and_then(|d| d.struct_name())
            .or_else(|| self.qualified_object(name)?.struct_name())
    }

    // A Rust reference to a box stores the box pointer. The implicit
    // dereference for field access applies to precisely this extra layer.
    fn rust_boxed_record(&self, expression: &SyntaxTerm) -> Option<&'static str> {
        if self.language != SourceLanguage::Rust || self.peek() != Some(&Token::Dot) {
            return None;
        }
        self.machine_operand_type(expression)?
            .pointee()?
            .pointee()?
            .struct_name()
    }

    /// A pointer selects only its immediate target. An array projection
    /// consumes its contiguous bounds together, stopping at the first
    /// pointer. A T** has no fields until a load has produced a T*.
    fn member_owner(ty: InterfaceType) -> InterfaceType {
        ty.indexed_leaf_type().unwrap_or(ty)
    }

    /// Retain the whole type as we parse both value and resource places.
    /// Object declarations can supply a layout even for an aggregate that
    /// cannot be read as a scalar operand.
    fn contract_place_type(&self, expression: &SyntaxTerm) -> Option<InterfaceType> {
        crate::instrumentation::record_deterministic_work(1);
        match expression {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.contract_place_type(inner),
            SyntaxTerm::Call { name, arguments } if self.verifies_rust() => {
                self.rust_call_value_type(name, arguments)
            }
            // `p + i` and `p - i` point where `p` does, to the same record.
            SyntaxTerm::Add(pointer, index) | SyntaxTerm::Subtract(pointer, index)
                if self.contract_expression_struct_name(pointer).is_some()
                    && self.contract_expression_struct_name(index).is_none() =>
            {
                self.contract_place_type(pointer)
            }
            SyntaxTerm::Field {
                field_type: Some(ty),
                ..
            } => Some(*ty),
            SyntaxTerm::Field { base, field, .. } => {
                let owner = Self::member_owner(self.contract_place_type(base)?);
                if let Some(tag) = owner.struct_name() {
                    Some(self.struct_layouts.get(tag)?.field(field)?.interface_type())
                } else {
                    Some(
                        self.union_layouts
                            .get(owner.union_name()?)?
                            .field(field)?
                            .interface_type(),
                    )
                }
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer))
                if let ProgramExpression::Variable(crate::kernel::BindingName::Named(name)) =
                    pointer.as_ref() =>
            {
                self.named_operand_type(name)?.pointee()
            }
            SyntaxTerm::ResourceField(access)
                if access.identity == crate::kernel::InstanceRef::Body
                    && access.children.is_empty() =>
            {
                access.click_type.as_ref()?.interface_type()
            }
            _ => self.machine_operand_type(expression).or_else(|| {
                if let SyntaxTerm::ArrayIndex { array_type, .. } = expression {
                    return array_type.indexed_leaf_type().map(InterfaceType::from);
                }
                let tag = match expression {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(binding)) => {
                        self.binding_struct_name(binding)
                    }
                    SyntaxTerm::Binding(name) | SyntaxTerm::ProgramBinding(name) => {
                        self.named_struct(name)
                    }
                    SyntaxTerm::QualifiedC { name, .. } => {
                        self.qualified_object(name)?.struct_name()
                    }
                    _ => None,
                }?;
                Some(InterfaceType::struct_type(tag))
            }),
        }
    }

    fn contract_expression_struct_name(&self, expression: &SyntaxTerm) -> Option<&'static str> {
        Self::member_owner(self.contract_place_type(expression)?).struct_name()
    }

    /// Refuses a match-arm constructor binding that is not a struct pointer as
    /// the base of a field place. Without this the arm body would keep the
    /// field name for lowering to resolve, which for a binding no later pass
    /// can give a layout means a width-unknown load and a fold that reports
    /// only that it could not evaluate the instance memory body.
    fn reject_non_struct_arm_base(
        &self,
        base_name: &str,
        field_name: &str,
    ) -> Result<(), ClickError> {
        let Some(field) = self.names.arm_binding_types.get(base_name) else {
            return Ok(());
        };
        Err(self.error(format!(
            "match-arm binding `{base_name}` is declared `{}`, so `{base_name}->{field_name}` has no struct layout; only a `struct ...*` binding is a memory base in a match arm body",
            field.describe()
        )))
    }

    fn resolve_struct_field_metadata(
        &self,
        struct_name: &str,
        field_name: &str,
        usage: FieldUse,
    ) -> Result<ResolvedField, ClickError> {
        let Some(layout) = self.struct_layouts.get(struct_name) else {
            return Err(self.error(format!("unknown struct declaration `{struct_name}`")));
        };
        let Some(field) = layout.field(field_name) else {
            return Err(self.error(format!(
                "struct `{struct_name}` has no field `{field_name}`"
            )));
        };
        if field.is_long_double() {
            return Err(
                self.error("long double member value operations need an extended-precision model")
            );
        }
        // A field's resource slot runs to the next field's offset (or the
        // struct's end), so ownership covers trailing alignment padding:
        // padding belongs to the object and no one else can own it.
        let slot_end_bytes = match (usage, field.offset().bytes()) {
            // A fixed-prefix field of a symbolic layout ends its slot at the
            // next field at a number, else at its own bytes: the fields
            // after it are at terms.
            (FieldUse::Resource, Some(offset)) => layout
                .fields()
                .values()
                .filter_map(|other| other.offset().bytes())
                .filter(|other| *other > offset)
                .min()
                .unwrap_or_else(|| {
                    layout
                        .size()
                        .bytes()
                        .unwrap_or_else(|| offset + field.extent().bytes().unwrap_or(0))
                }),
            _ => 0,
        };
        Ok(ResolvedField {
            interface_type: field.interface_type(),
            pointee_constant: field.pointee_is_constant(),
            offset: field.offset(),
            byte_width: field.byte_width(),
            slot_end_bytes,
        })
    }

    fn resolve_union_field_metadata(
        &self,
        union_name: &str,
        field_name: &str,
    ) -> Result<ResolvedField, ClickError> {
        let Some(layout) = self.union_layouts.get(union_name) else {
            return Err(self.error(format!("unknown union declaration `{union_name}`")));
        };
        let Some(field) = layout.field(field_name) else {
            return Err(self.error(format!("union `{union_name}` has no member `{field_name}`")));
        };
        if field.is_long_double() {
            return Err(
                self.error("long double member value operations need an extended-precision model")
            );
        }
        Ok(ResolvedField {
            interface_type: field.interface_type(),
            pointee_constant: field.pointee_is_constant(),
            offset: field.offset_bytes().into(),
            byte_width: field.byte_width(),
            slot_end_bytes: layout.size_bytes(),
        })
    }

    fn validate_field_place(&self, field: &ResolvedField) -> Result<(), ClickError> {
        // A symbolic layout's field is its extent at its `offsetof`, with no
        // byte slot to align.
        let Some(offset_bytes) = field.offset_bytes() else {
            return Ok(());
        };
        if field.array_element_width().is_some() {
            return Err(
                self.error("arrays of embedded structs require an index before a resource segment")
            );
        }
        if field.interface_type.struct_name().is_some() {
            return Err(self.error("a struct field needs a leaf field place"));
        }
        if field.interface_type.union_name().is_some() {
            // The union occupies the slot as opaque bytes. Its nominal type
            // has no scalar width and cannot be grouped with scalar fields.
            if field
                .slot_end_bytes
                .checked_sub(offset_bytes)
                .is_none_or(|slot| slot < field.byte_width)
            {
                return Err(self.error("union field has an invalid resource size"));
            }
            return Ok(());
        }
        if let Some(element) = field.interface_type.array_leaf_type() {
            let width = element.abi_size_bytes();
            if width == 0
                || !offset_bytes.is_multiple_of(width)
                || field.slot_end_bytes < offset_bytes
                || !(field.slot_end_bytes - offset_bytes).is_multiple_of(width)
            {
                return Err(self.error("inline array field has an invalid resource size"));
            }
            return Ok(());
        }
        let width = field.interface_type.to_kernel_type().byte_width();
        // A datatype value's alignment can be less than its size. Its range
        // is then the one cell at the field's own address.
        if !field.counts_cells() && width != 0 && field.byte_width == width {
            return Ok(());
        }
        if width == 0
            || field.byte_width != width
            || !offset_bytes.is_multiple_of(width)
            || field.slot_end_bytes < offset_bytes
            || !(field.slot_end_bytes - offset_bytes).is_multiple_of(width)
        {
            return Err(self.error("field place does not span aligned cells of its declared type"));
        }
        Ok(())
    }

    /// Records the declaration `&place` is the address of, however the text
    /// spells it. The address of `*p`, `p->f` or `p[n]` is computed from the
    /// value of `p`, so only a written address in `p` counts there. An array
    /// or a record is never a local the C leaves unaddressed.
    fn record_address(&mut self, place: &ProgramExpression) {
        match place {
            ProgramExpression::Variable(name) => self.addressed_names.push(name.clone()),
            ProgramExpression::Load(pointer) | ProgramExpression::TypedLoad { pointer, .. } => {
                if let Some(place) = written_address(pointer) {
                    self.record_address(place);
                }
            }
            ProgramExpression::Index(..) => {}
            // No spelling: it could be any of them.
            _ => self.addressed_names.push("".into()),
        }
    }

    /// Replaces the plain names recorded since `first`, in the block of the C
    /// function `function`, by its declarations of those names: a plain name
    /// there is never another function's local, even at a point inside a
    /// callee. A name it does not declare stays a name. One pass over the
    /// function's declarations.
    fn name_addressed_declarations(&mut self, first: usize, function: &str) {
        let Some(sources) = self.local_bindings.owners.get(function) else {
            return;
        };
        let (named, mut addressed): (Vec<_>, Vec<_>) = self
            .addressed_names
            .drain(first..)
            .partition(|name| name.named().is_some());
        let named = named.into_iter().collect::<BTreeSet<_>>();
        let mut declared = BTreeSet::new();
        for source in sources.iter().filter(|_| !named.is_empty()) {
            let owner = crate::kernel::LocalFunctionId::new(source.clone(), function.to_string());
            let start = crate::kernel::LocalBindingId::new(owner.clone(), false, 0, None);
            for (id, _) in self.local_bindings.declarations.range(start..) {
                if id.owner() != &owner {
                    break;
                }
                let name = id.spelling().unwrap_or_default().into();
                if named.contains(&name) {
                    addressed.push(id.clone().into());
                    declared.insert(name);
                }
            }
        }
        addressed.extend(named.difference(&declared).cloned());
        self.addressed_names.extend(addressed);
    }

    fn member_field_pointer(
        &self,
        base: ProgramExpression,
        field: &ResolvedField,
    ) -> ProgramExpression {
        let pointer = crate::kernel::program_expression::pointer_offset_bytes(base, field.offset);
        if field.byte_width == 0 {
            return pointer;
        }
        ProgramExpression::Subobject {
            pointer: Box::new(pointer),
            width: field.byte_width,
        }
    }

    fn union_member_pointer(
        &self,
        base: ProgramExpression,
        field: &ResolvedField,
    ) -> ProgramExpression {
        if field.is_flat_array() {
            self.member_field_pointer(base, field)
        } else {
            crate::kernel::program_expression::pointer_offset_bytes(base, field.offset)
        }
    }

    /// Recognizes `( [const] struct name [const] * )` at the cursor without
    /// consuming it. Contracts retain the explicit target layout through
    /// object-pointer conversions via `void *`.
    fn peek_struct_pointer_cast(&self) -> Option<StructPointerCast> {
        let mut index = self.position;
        if self.tokens.get(index) != Some(&Token::LParen) {
            return None;
        }
        index += 1;
        let mut pointee_constant = false;
        if matches!(self.tokens.get(index), Some(Token::Ident(name)) if name == "const") {
            pointee_constant = true;
            index += 1;
        }
        if !matches!(self.tokens.get(index), Some(Token::Ident(name)) if name == "struct") {
            return None;
        }
        index += 1;
        let Some(Token::Ident(struct_name)) = self.tokens.get(index) else {
            return None;
        };
        let struct_name = struct_name.clone();
        index += 1;
        if matches!(self.tokens.get(index), Some(Token::Ident(name)) if name == "const") {
            pointee_constant = true;
            index += 1;
        }
        if self.tokens.get(index) != Some(&Token::Star) {
            return None;
        }
        index += 1;
        if self.tokens.get(index) != Some(&Token::RParen) {
            return None;
        }
        Some(StructPointerCast {
            struct_name,
            pointee_constant,
            tokens: index + 1 - self.position,
        })
    }

    fn consume_struct_pointer_cast(&mut self, cast: &StructPointerCast) -> Result<(), ClickError> {
        if !self.struct_layouts.contains_key(&cast.struct_name) {
            return Err(self.error(format!(
                "unknown struct declaration `{}` in pointer cast",
                cast.struct_name
            )));
        }
        self.position += cast.tokens;
        Ok(())
    }

    /// A struct-pointer cast applies to one `void *` parameter of the block
    /// under contract, and a block casts a parameter to one struct only, so
    /// synthesized proof text reads the parameter with a single layout.
    /// `sizeof` a struct-pointer cast's target when the cast converts from
    /// `void *` or a byte pointer, so a pointer to the struct's initial member
    /// points to the struct (C11 6.7.2.1p15). A cast from the struct's own
    /// pointer type is a retype, not a conversion.
    fn converted_struct_size(&self, operand: &ProgramExpression, struct_name: &str) -> Option<u32> {
        let source = crate::surface::validation::infer_program_expression_type(
            operand,
            &self.names.program_parameter_types,
        )?;
        matches!(
            source.to_kernel_type(),
            ProgramType::Pointer(interned!(ProgramType::Void))
                | ProgramType::Pointer(interned!(ProgramType::UInt8))
                | ProgramType::Pointer(interned!(ProgramType::Int8))
        )
        .then(|| {
            self.struct_layouts
                .get(struct_name)
                .map(|layout| layout.size_bytes())
        })
        .flatten()
    }

    fn record_parameter_struct_cast(
        &mut self,
        operand: &ProgramExpression,
        struct_name: &str,
    ) -> Result<(), ClickError> {
        // Integer casts name the complete word's reconstructed pointer.
        // Unknown types (notably `result`) are checked after elaboration.
        if matches!(
            crate::surface::validation::infer_program_expression_type(
                operand,
                &self.names.program_parameter_types,
            ),
            None | Some(InterfaceType::Int64(_) | InterfaceType::UInt64(_))
        ) {
            return Ok(());
        }
        // An explicit conversion through void or a character pointer retains
        // its target layout on the expression. It does not assign a layout to
        // the source parameter. Neither does a displacement of such a pointer,
        // as in `((a as (uint8 *)) + 8) as (struct s *)`.
        let mut converted = operand;
        while let ProgramExpression::Add(pointer, _) | ProgramExpression::Subtract(pointer, _) =
            converted
        {
            converted = pointer;
        }
        if matches!(
            converted,
            ProgramExpression::Cast {
                target_type: ProgramType::Pointer(interned!(ProgramType::Void))
                    | ProgramType::Pointer(interned!(ProgramType::UInt8))
                    | ProgramType::Pointer(interned!(ProgramType::Int8)),
                ..
            }
        ) {
            return Ok(());
        }
        if matches!(operand, ProgramExpression::Variable(name) if name.named().is_none() && name.program_type() == Some(ProgramType::Void.ptr()))
        {
            return Ok(());
        }
        let name = match operand {
            ProgramExpression::Variable(name) => name.named(),
            _ => None,
        };
        let Some(name) = name.filter(|name| {
            self.names.program_parameter_types.get(*name) == Some(&InterfaceType::Void.ptr())
        }) else {
            return Err(self.error(
                "a struct pointer cast applies to a `void *` parameter of the function under contract",
            ));
        };
        match self.names.parameter_struct_casts.get(name) {
            Some(previous) if previous != struct_name => Err(self.error(format!(
                "parameter `{name}` is already cast to `struct {previous}`; a contract casts a parameter to one struct"
            ))),
            _ => {
                self.names.parameter_struct_casts
                    .insert(name.to_string(), struct_name.to_string());
                Ok(())
            }
        }
    }

    /// Keep binding names disjoint from cast type names: in particular,
    /// `verifying "f.c" as uint32` would otherwise read as a cast.
    fn refuse_cast_type_binder(&self, name: &str) -> Result<(), ClickError> {
        if rust_syntax::click_numeric_cast_type(name).is_some()
            || name == UNTYPED_POINTER_TYPE
            || (self.verifies_rust() && rust_syntax::rust_scalar_type(name).is_some())
        {
            return Err(self.error(format!(
                "`{name}` is a type name, which `as` reads as a cast; bind another name"
            )));
        }
        Ok(())
    }

    /// The refusal of a C-style cast in Click text: a Click cast is written
    /// after its operand, `e as T`, with a pointer target parenthesized.
    fn legacy_cast_error(&self, target: &str, pointer: bool) -> ClickError {
        let written = if pointer {
            format!("e as ({target})")
        } else {
            format!("e as {target}")
        };
        self.error(format!(
            "a Click cast is written after its operand: write `{written}`, not `({target}) e`"
        ))
    }

    /// A complete `load<T>(p)` belongs to the typed-load grammar even
    /// when T is misspelled. A recognized type word also lets that grammar
    /// diagnose an incomplete load. Keep `load < x` a comparison.
    fn at_typed_load(&self) -> bool {
        self.peek_ident() == Some("load")
            && self.peek_next() == Some(&Token::LessThan)
            && (matches!(
                self.tokens.get(self.position + 2),
                Some(Token::Ident(word))
                    if is_c_type_keyword(word)
                        || matches!(word.as_str(), "const" | "volatile")
                        || self.c_typedefs.contains_key(word.as_str())
            ) || self.call_open().is_some())
    }

    /// The head `load<T>` of a typed load, leaving the parser at its `(`.
    ///
    /// `load<T>(p)` reads the object at `p` as `T`: it lowers to the
    /// kernel's typed load, whose type is `T`. `T` is a scalar, a data
    /// pointer, or a function pointer `R (*)(A, ...)`; `volatile T` makes
    /// the access volatile, and `const T*` reads a pointer to `const T`.
    fn take_typed_load_head(&mut self) -> Result<Option<TypedLoadHead>, ClickError> {
        if !self.at_typed_load() {
            return Ok(None);
        }
        self.position += 2;
        let volatile = self.peek_ident() == Some("volatile");
        if volatile {
            self.position += 1;
        }
        // Expansion spells the held contents of a generic object as
        // exact(load<T>(p)). Resolve T in the same scope as its binder.
        let parsed = if let Some(rust) = self.parse_rust_click_type()? {
            rust
        } else if self.verifies_rust()
            && self.peek_ident().is_some()
            && self.peek_next() == Some(&Token::LessThan)
        {
            let application = self.parse_algebraic_type_application()?;
            crate::instrumentation::record_deterministic_work(1);
            let ty = self
                .rust_load_types
                .get(&application)
                .copied()
                .flatten()
                .ok_or_else(|| {
                    self.error(format!(
                        "`load<T>` requires an unambiguous imported value type, found `{}`",
                        crate::surface::validation::describe_click_type(&ClickType::Algebraic(
                            application
                        ))
                    ))
                })?;
            ParsedType {
                interface_type: InterfaceType::Parameter(ty),
                reference: false,
                constant: false,
                pointee_constant: false,
            }
        } else {
            self.parse_type()?
        };
        if parsed.reference {
            return Err(self.error("`load<T>` reads an object; `T` cannot be a reference"));
        }
        if parsed.interface_type.struct_name().is_some() {
            return Err(self.error(
                "`load<T>` reads a scalar, a pointer, or a function pointer; read a struct's fields",
            ));
        }
        let (interface_type, pointee_constant) = if self.peek() == Some(&Token::LParen)
            && self.peek_next() == Some(&Token::Star)
            && self.tokens.get(self.position + 2) == Some(&Token::RParen)
        {
            self.position += 3;
            (self.parse_function_pointer_signature_tail(parsed)?, false)
        } else {
            if parsed.constant && !parsed.interface_type.is_thin_pointer() {
                return Err(self.error("`const` in `load<T>` qualifies a pointer's pointee"));
            }
            (parsed.interface_type, parsed.pointee_constant)
        };
        if interface_type == InterfaceType::Void {
            return Err(self.error("`load<T>` cannot read `void`"));
        }
        self.expect(Token::GreaterThan)?;
        Ok(Some(TypedLoadHead {
            value_type: interface_type.to_kernel_type(),
            volatile,
            pointee_constant,
        }))
    }

    /// A native cast target. Pointer qualifiers add to the source view;
    /// an unqualified byte cast still inherits its source qualification.
    fn parse_click_cast_type(&mut self) -> Result<(ProgramType, bool, bool), ClickError> {
        let mut constant = false;
        let mut volatile = false;
        while let Some(name) = self.peek_ident() {
            match name {
                "const" => constant = true,
                "volatile" => volatile = true,
                _ => break,
            }
            self.position += 1;
        }
        let parsed_type = self.parse_type()?;
        let target_type = parsed_type.interface_type.to_kernel_type();
        if parsed_type.reference
            || parsed_type.constant
            || (!target_type.is_thin_pointer() && (constant || volatile))
        {
            return Err(self.error("contract cast qualifiers apply to a pointer's pointee"));
        }
        Ok((
            target_type,
            constant || parsed_type.pointee_constant,
            volatile,
        ))
    }

    /// A struct-pointer cast of `source_operand`, `p as (struct s *)`: the
    /// `void *` parameter it reads takes the struct's layout.
    fn lower_struct_pointer_cast(
        &mut self,
        cast: StructPointerCast,
        source_operand: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        // A typed null does not select a layout for any parameter. This
        // is also the spelling of a Rust `0 as *mut S` in a certificate.
        if crate::surface::lowering::argument_is_null_pointer_constant(
            &source_operand,
            InterfaceType::struct_type(&cast.struct_name).ptr(),
        ) {
            return self.lower_qualified_click_cast(
                ProgramType::struct_type(&cast.struct_name).ptr(),
                cast.pointee_constant,
                false,
                source_operand,
            );
        }
        // A load written at `Pointer` carries the object's address and
        // provenance. Its cast restores the declared pointee. Keep the
        // Surface load, including `exact`, at its point of observation.
        if !cast_operand_reads_another_point(&source_operand)
            && self.contract_place_type(&source_operand) == Some(InterfaceType::Opaque.ptr())
        {
            return self.lower_qualified_click_cast(
                ProgramType::struct_type(&cast.struct_name).ptr(),
                cast.pointee_constant,
                false,
                source_operand,
            );
        }
        let Some(operand) = contract_expression_as_program_expression(&source_operand) else {
            // A word with no C form, such as `exact(load<uint64>(p)) & ~3`,
            // is cast here as it is to any other pointer type.
            if !cast_operand_reads_another_point(&source_operand) {
                return self.lower_qualified_click_cast(
                    ProgramType::struct_type(&cast.struct_name).ptr(),
                    cast.pointee_constant,
                    false,
                    source_operand,
                );
            }
            return Err(self.error(
                "struct pointer cast expects a current C `void *` expression; put old(...) around the whole cast for an entry-state value",
            ));
        };
        let integer_source = crate::surface::validation::infer_program_expression_type(
            &operand,
            &self.names.program_parameter_types,
        )
        .is_some_and(|ty| matches!(ty, InterfaceType::Int64(_) | InterfaceType::UInt64(_)));
        if !integer_source {
            self.record_parameter_struct_cast(&operand, &cast.struct_name)?;
        }
        let pointee_struct_size = self.converted_struct_size(&operand, &cast.struct_name);
        Ok(crate::surface::lowering::contract_c_unary(
            source_operand,
            ProgramExpression::Cast {
                expression: Box::new(operand),
                target_type: ProgramType::struct_type(&cast.struct_name).ptr(),
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct_size,
                pointee_volatile: false,
                pointee_constant: cast.pointee_constant,
                explicit_qualification: false,
            },
        ))
    }

    /// A Click cast of `operand` to a numeric or pointer `target_type`,
    /// `x as uint32` or `p as (uint8 *)`.
    fn lower_click_cast(
        &mut self,
        target_type: ProgramType,
        operand: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        self.lower_qualified_click_cast(target_type, false, false, operand)
    }

    // A recorded allocation or result names a value independently of later
    // assignments. Casting it or offsetting its address needs no `at` scope.
    fn is_recorded_pointer_source(expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::RegionAllocation(_)
            | SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionParameter { .. } => true,
            SyntaxTerm::MemoryLoad {
                pointer,
                value_type,
                ..
            } if value_type.is_thin_pointer() => Self::is_recorded_pointer_source(pointer),
            SyntaxTerm::Field { base, .. } => Self::is_recorded_pointer_source(base),
            // The displacement is read where the whole term is, so one that
            // names another point is not covered by the pointer's own scope.
            SyntaxTerm::Add(pointer, offset) | SyntaxTerm::Subtract(pointer, offset) => {
                Self::is_recorded_pointer_source(pointer)
                    && !crate::surface::validation::contains_at_expression(offset)
            }
            SyntaxTerm::CUnary { operand, op }
                if matches!(op, CUnaryOp::PointerOffsetBytes(_))
                    || op
                        .cast()
                        .is_some_and(|shape| shape.target_type.is_thin_pointer()) =>
            {
                Self::is_recorded_pointer_source(operand)
            }
            _ => false,
        }
    }

    fn lower_qualified_click_cast(
        &mut self,
        target_type: ProgramType,
        pointee_constant: bool,
        pointee_volatile: bool,
        operand: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        self.refuse_struct_member(&operand, "a cast operand")?;
        let recorded_pointer_source = Self::is_recorded_pointer_source(&operand);
        let historical = cast_operand_reads_another_point(&operand);
        // Numeric casts consume the value observed by their operand.
        // Pointer casts retain their current-expression validation.
        let numeric_target = matches!(
            target_type,
            ProgramType::Float32
                | ProgramType::Float64
                | ProgramType::Int8
                | ProgramType::Int16
                | ProgramType::Int32
                | ProgramType::UInt8
                | ProgramType::UInt16
                | ProgramType::UInt32
                | ProgramType::Int64
                | ProgramType::UInt64
                | ProgramType::Int128
                | ProgramType::UInt128
        );
        if historical && !numeric_target {
            return Err(self.error("scalar cast expects a current expression; put old(...) around the whole cast for an entry-state value"));
        }
        if target_type == ProgramType::Void.ptr() && !recorded_pointer_source {
            let expression = contract_expression_as_program_expression(&operand)
                .unwrap_or(crate::kernel::program_expression::int32_literal(0));
            crate::surface::validation::validate_void_pointer_cast_source(
                &expression,
                &self.names.program_parameter_types,
                "contract expression",
            )?;
        }
        Ok(crate::surface::lowering::click_cast_term(
            operand,
            target_type,
            pointee_constant,
            pointee_volatile,
        ))
    }

    fn parse_contract_unary(&mut self) -> Result<SyntaxTerm, ClickError> {
        self.parse_contract_unary_at_depth(0)
    }

    fn parse_contract_unary_at_depth(&mut self, depth: usize) -> Result<SyntaxTerm, ClickError> {
        if let Some(cast) = self.peek_struct_pointer_cast() {
            return Err(self.legacy_cast_error(&cast.spelling(), true));
        }
        if self.starts_contract_scalar_cast() {
            let open = self.position;
            self.position += 1;
            let (target_type, _, _) = self.parse_click_cast_type()?;
            let close = self.position;
            self.expect(Token::RParen)?;
            let target = self.tokens[open + 1..close]
                .iter()
                .map(|token| match token {
                    Token::Ident(name) => name.clone(),
                    Token::Star => "*".to_string(),
                    token => token.to_string(),
                })
                .collect::<Vec<_>>()
                .join(" ");
            return Err(self.legacy_cast_error(&target, target_type.is_thin_pointer()));
        }
        if self.peek() == Some(&Token::Minus) {
            self.check_unary_nesting_limit(depth)?;
            if let Some((literal, end)) = self.negated_rust_literal() {
                self.position = end;
                return literal
                    .contract_expression(true)
                    .map_err(|message| self.error(message));
            }
            if self.peek_next() == Some(&Token::Int64MinimumMagnitude) {
                self.position += 2;
                return Ok(SyntaxTerm::ProgramExpression(
                    crate::kernel::program_expression::int64_literal(i64::MIN),
                ));
            }
            self.position += 1;
            return Ok(SyntaxTerm::Negate(Box::new(
                self.parse_contract_unary_at_depth(depth + 1)?,
            )));
        }
        if self.peek() == Some(&Token::Tilde) {
            self.check_unary_nesting_limit(depth)?;
            self.position += 1;
            return Ok(SyntaxTerm::BitwiseNot(Box::new(
                self.parse_contract_unary_at_depth(depth + 1)?,
            )));
        }
        if self.peek() == Some(&Token::Star) {
            self.check_unary_nesting_limit(depth)?;
            self.position += 1;
            let addressed = self.addressed_names.len();
            let pointer = self.parse_contract_unary_at_depth(depth + 1)?;
            // A struct's value is its fields' values, never the word at
            // its address.
            if let Some(struct_name) = self.contract_expression_struct_name(&pointer)
                && self.struct_layouts.contains_key(struct_name)
            {
                return self.struct_value_expression(pointer, struct_name);
            }
            let source_pointer = pointer.clone();
            let Some(pointer) = contract_expression_as_program_expression(&pointer) else {
                return Err(
                    self.error("pointer dereference is only supported on current C fragments")
                );
            };
            // `*(&i)` is `i`: the address is not a value the proof keeps.
            // Through a cast it could be an array, which is an address again.
            if matches!(&pointer, ProgramExpression::AddressOf(place)
                if matches!(place.as_ref(), ProgramExpression::Variable(_)))
            {
                self.addressed_names.truncate(addressed);
            }
            return Ok(crate::surface::lowering::contract_c_unary(
                source_pointer,
                ProgramExpression::Load(Box::new(pointer)),
            ));
        }
        if self.verifies_cpp()
            && self.peek() == Some(&Token::Amp)
            && self.has_cpp_overloaded_address()
        {
            self.position += 1;
            let (key, written) = self.parse_cpp_signature_reference(true)?;
            return Ok(SyntaxTerm::CUnary {
                operand: Box::new(SyntaxTerm::Binding(written)),
                op: CUnaryOp::FunctionAddress {
                    key,
                    signature: crate::kernel::CallbackSignature::UNSPECIFIED,
                },
            });
        }
        if self.verifies_cpp()
            && self.peek() == Some(&Token::Amp)
            && matches!(self.peek_next(), Some(Token::Ident(name)) if self.closure_captures.contains_key(name))
        {
            return Err(self.error("a capturing C++ lambda cannot convert to a function pointer"));
        }
        if self.peek() == Some(&Token::Amp)
            && let Some(address) = self.try_qualified_function_address()?
        {
            return Ok(address);
        }
        if self.peek() == Some(&Token::Amp) && self.at_reference_parameter_address() {
            return self.parse_reference_parameter_address();
        }
        if self.peek() == Some(&Token::Amp)
            && let Some((key, signature)) = self.c_function_address_follows()
        {
            let Some(Token::Ident(written)) = self.peek_next().cloned() else {
                unreachable!("a function address names its function");
            };
            self.position += 2;
            return Ok(SyntaxTerm::CUnary {
                operand: Box::new(SyntaxTerm::Binding(written)),
                op: CUnaryOp::FunctionAddress { key, signature },
            });
        }
        if self.peek() == Some(&Token::Amp) {
            self.check_unary_nesting_limit(depth)?;
            self.position += 1;
            let expression = self.parse_contract_unary_at_depth(depth + 1)?;
            if let SyntaxTerm::Field {
                base,
                offset_bytes,
                lowered,
                field,
                ..
            } = &expression
            {
                // Address the typed field lvalue without evaluating its load.
                // This preserves the field's pointee type and qualifiers even
                // when the aggregate itself uses byte-addressed storage.
                // The member is its own subobject, as the C frontend narrows
                // `&p->f` (`design/pointer-subobject-bounds.md`), so a
                // contract's `&pair->second` is the program's pointer value
                // and is not equal to `&pair->first + 1`.
                if let ProgramExpression::TypedLoad { .. } = lowered {
                    let address =
                        ProgramExpression::AddressOf(Box::new(contract_member_lvalue(lowered)));
                    return Ok(SyntaxTerm::CUnary {
                        operand: Box::new(expression.clone()),
                        op: CUnaryOp::split(&address)
                            .expect("an address is a unary C operation")
                            .0,
                    });
                }
                // An embedded record is already lowered as its address,
                // rather than a scalar load. Select that record's complete
                // subobject bounds, just as the source frontend does.
                if !matches!(lowered, ProgramExpression::TypedLoad { .. })
                    && let Some(name) = self.contract_expression_struct_name(&expression)
                    && let Some(layout) = self.struct_layouts.get(name)
                {
                    return Ok(SyntaxTerm::CUnary {
                        operand: Box::new(expression.clone()),
                        op: CUnaryOp::Subobject {
                            width: layout.size_bytes(),
                            record: Some(ProgramType::struct_type(name)),
                        },
                    });
                }
                // A field no layout resolved has no offset to address.
                if matches!(lowered, ProgramExpression::Load(_)) {
                    return Err(self.error(format!(
                        "address-of field `{field}` requires a base whose record type is known"
                    )));
                }
                let source_base = (**base).clone();
                let Some(base) = contract_expression_as_program_expression(base) else {
                    return Err(self.error("address-of field requires a current C pointer base"));
                };
                return Ok(crate::surface::lowering::contract_c_unary(
                    source_base,
                    ProgramExpression::PointerOffsetBytes {
                        pointer: Box::new(base),
                        bytes: *offset_bytes,
                    },
                ));
            }
            if matches!(&expression, SyntaxTerm::Index(base, _)
                if matches!(base.as_ref(), SyntaxTerm::Field { .. }))
            {
                return Ok(SyntaxTerm::CUnary {
                    operand: Box::new(expression),
                    op: CUnaryOp::AddressOf { member: None },
                });
            }
            if matches!(
                self.current_result_interface_type,
                Some(InterfaceType::Struct(_))
            ) && matches!(&expression, SyntaxTerm::ProgramExpression(
                    ProgramExpression::Variable(name)) if name.is_named("result"))
            {
                return Ok(SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(
                    Box::new(ProgramExpression::Variable(crate::kernel::CONTRACT_RESULT)),
                )));
            }
            let source_expression = expression.clone();
            let Some(expression) = contract_expression_as_program_expression(&expression) else {
                return Err(self.error("address-of is only supported on current C expressions"));
            };
            self.record_address(&expression);
            return Ok(crate::surface::lowering::contract_c_unary(
                source_expression,
                ProgramExpression::AddressOf(Box::new(expression)),
            ));
        }

        self.parse_contract_postfix()
    }

    fn parse_contract_postfix(&mut self) -> Result<SyntaxTerm, ClickError> {
        let expression = self.parse_contract_primary()?;
        self.parse_contract_postfix_suffix(expression)
    }

    /// Leave qualified objects and function-local statics to the lvalue parser.
    fn try_qualified_function_address(&mut self) -> Result<Option<SyntaxTerm>, ClickError> {
        let start = self.position;
        self.position += 1;
        if self.is_qualified_program_name() {
            let (alias, name) = self.parse_c_source_member()?;
            let source = self
                .lookup_source_alias(&alias)?
                .expect("known source alias");
            let written = format!("{alias}::{name}");
            if !matches!(
                self.peek(),
                Some(
                    Token::ColonColon | Token::LParen | Token::LBracket | Token::Dot | Token::Arrow
                )
            ) && let Some(target) = self.qualified_functions.get(&(source.clone(), name))
            {
                let signature = target.signature.ok_or_else(|| {
                    self.error(format!("unsupported function address `&{written}`"))
                })?;
                return Ok(Some(SyntaxTerm::CUnary {
                    operand: Box::new(SyntaxTerm::Binding(written)),
                    op: CUnaryOp::FunctionAddress {
                        key: target.execution.clone(),
                        signature,
                    },
                }));
            }
        }
        self.position = start;
        Ok(None)
    }

    /// The function `&name` addresses at `&`, with its declared signature:
    /// `name` is a C function no value in scope shadows, and no postfix
    /// operator follows it.
    fn c_function_address_follows(&self) -> Option<(String, crate::kernel::CallbackSignature)> {
        let Some(Token::Ident(name)) = self.peek_next() else {
            return None;
        };
        if self.names.contains_any(NameKind::VALUES, name)
            || matches!(
                self.tokens.get(self.position + 2),
                Some(
                    Token::ColonColon | Token::LParen | Token::LBracket | Token::Dot | Token::Arrow
                )
            )
        {
            return None;
        }
        self.function_addresses.get(name).cloned().flatten()
    }

    /// Native parameter and result aliases name their referents.
    fn is_reference_binding(&self, name: &str) -> bool {
        self.names.contains(NameKind::ReferenceParameter, name)
            || self.names.contains(NameKind::ReferenceResult, name)
    }

    fn reference_binding_carrier(&self, name: &str) -> crate::kernel::BindingName {
        if self.names.contains(NameKind::ReferenceResult, name) {
            "result".into()
        } else {
            crate::kernel::BindingName::reference_carrier(name)
        }
    }

    /// The address of a reference referent (`&value` or `&result`) is its
    /// existing pointer carrier. Keep this out of the recursive parser frame.
    #[inline(never)]
    fn at_reference_parameter_address(&self) -> bool {
        matches!(self.peek_next(), Some(Token::Ident(name)) if self.is_reference_binding(name))
            && !matches!(
                self.tokens.get(self.position + 2),
                Some(Token::Arrow | Token::Dot | Token::LBracket)
            )
    }

    /// Consumes `&name` where [`Self::at_reference_parameter_address`] holds.
    #[inline(never)]
    fn parse_reference_parameter_address(&mut self) -> Result<SyntaxTerm, ClickError> {
        let Some(Token::Ident(name)) = self.peek_next() else {
            return Err(self.error("expected a reference binding after `&`"));
        };
        let carrier = self.reference_binding_carrier(name);
        self.position += 2;
        Ok(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            carrier,
        )))
    }

    /// A reference parameter's name is its referent. The pointer that
    /// carries it is named as the referent's address. A scalar referent is
    /// the element behind that pointer; a struct referent is reached through
    /// the pointer, as its fields are. Out of line for the same reason as
    /// [`Self::parse_reference_parameter_address`].
    #[inline(never)]
    fn resolve_reference_parameter(
        &mut self,
        mut expression: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        if let SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) = &expression
            && self.is_reference_binding(name)
        {
            let name = name.clone();
            let carrier = self.reference_binding_carrier(&name);
            let is_struct = self.named_struct(carrier.source_name()).is_some();
            if is_struct && !matches!(self.peek(), Some(Token::Arrow | Token::Dot)) {
                return Err(self.error(format!(
                    "`{name}` is a struct reference; name a field as `{name}.field`, or its address as `&{name}`"
                )));
            }
            if is_struct {
                expression = SyntaxTerm::ProgramExpression(ProgramExpression::Variable(carrier));
            } else {
                if self.peek() == Some(&Token::LBracket) {
                    return Err(self.error(format!(
                        "`{name}` is a reference and names the value it refers to, so it takes no index; write `{name}`"
                    )));
                }
                expression = if self.implicit_intro && carrier.reference_referent().is_some() {
                    SyntaxTerm::Binding(name)
                } else {
                    SyntaxTerm::reference_read(carrier)
                };
            }
        }
        Ok(expression)
    }

    fn has_contract_postfix(&self) -> bool {
        match self.peek() {
            Some(Token::LBracket | Token::Arrow | Token::Dot) => true,
            Some(Token::LParen) => !self.certificate_operand_boundary,
            _ => false,
        }
    }

    // Keep postfix metadata and field-lowering temporaries out of the
    // recursive expression parser frame. Nested `match` expressions only
    // retain this small dispatcher while their primary is parsed.
    #[inline(never)]
    fn parse_contract_postfix_suffix(
        &mut self,
        mut expression: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        if matches!(&expression, SyntaxTerm::RegionParameter { .. })
            || (matches!(&expression, SyntaxTerm::RegionResult(_))
                && self.peek() == Some(&Token::Dot))
        {
            return self.parse_call_value_suffix(expression);
        }
        expression = self.resolve_reference_parameter(expression)?;
        // Plain bindings do not need any field or array layout queries.
        if !self.has_contract_postfix() {
            return Ok(expression);
        }
        // Replay names a shadowed slice by its declaration, e.g.
        // f.local(5).as_ptr(). Keep that exact binding when projecting it.
        if let SyntaxTerm::ProgramExpression(
            slice @ ProgramExpression::Variable(binding @ crate::kernel::BindingName::Local(_)),
        ) = &expression
            && binding
                .program_type()
                .is_some_and(ProgramType::is_slice_pointer)
            && let Some(length) = self.take_slice_projection()
        {
            let slice = Box::new(slice.clone());
            expression = SyntaxTerm::ProgramExpression(if length {
                ProgramExpression::SliceLength(slice)
            } else {
                ProgramExpression::SliceData(slice)
            });
        }
        let mut place_type = self.contract_place_type(&expression);
        let mut box_reference = if let Some(boxed) = self.rust_boxed_record(&expression) {
            place_type = Some(InterfaceType::struct_type(boxed).ptr());
            true
        } else {
            false
        };
        let array = self.declared_array(&expression);
        let mut struct_array_element_width = array
            .and_then(StorageDeclaration::struct_name)
            .and_then(|name| self.struct_layouts.get(name))
            .and_then(|layout| layout.size().bytes());
        let mut struct_array_type = array
            .filter(|d| d.struct_name().is_some())
            .and_then(StorageDeclaration::index_type);
        let mut scalar_array_type = array
            .filter(|d| d.struct_name().is_none())
            .and_then(StorageDeclaration::index_type);
        let mut postfixes = 0;
        loop {
            if !self.has_contract_postfix() {
                return Ok(expression);
            }
            self.check_expression_chain_limit(postfixes)?;
            postfixes += 1;
            let owner = place_type.map(Self::member_owner);
            let struct_name = owner.and_then(InterfaceType::struct_name);
            let union_name = owner.and_then(InterfaceType::union_name);
            match self.peek() {
                Some(Token::LParen) => {
                    self.position += 1;
                    let mut arguments = Vec::new();
                    if self.peek() != Some(&Token::RParen) {
                        loop {
                            arguments.push(self.parse_contract_expression()?);
                            if self.peek() != Some(&Token::Comma) {
                                break;
                            }
                            self.position += 1;
                        }
                    }
                    self.expect(Token::RParen)?;
                    expression = SyntaxTerm::Apply {
                        function: Box::new(expression),
                        arguments,
                    };
                    place_type = None;
                }
                // A Rust slice's range is its subslice, a method on the
                // slice value.
                Some(Token::LBracket)
                    if self.contract_bracket_is_range()
                        && self.rust_slice_data(&expression).is_some() =>
                {
                    expression = self.parse_method_index(expression)?;
                }
                // A Rust index reads through the data pointer, for both
                // a fixed array reference and a wide slice.
                Some(Token::LBracket)
                    if let Some(data) = self.rust_element_pointer(&expression, true) =>
                {
                    expression = data;
                    postfixes -= 1;
                    continue;
                }
                // An index or range index on a value of a Click type is a
                // method, resolved by the receiver's type.
                Some(Token::LBracket) if self.is_click_valued_receiver(&expression) => {
                    expression = self.parse_method_index(expression)?;
                }
                Some(Token::LBracket) => {
                    self.position += 1;
                    let index = self.parse_place_index()?;
                    self.expect(Token::RBracket)?;
                    if let Some(element_width) = struct_array_element_width.or_else(|| {
                        struct_name
                            .and_then(|name| self.struct_layouts.get(name))
                            .and_then(|layout| layout.size().bytes())
                    }) && let Some(base_struct_name) = struct_name
                        && self.struct_layouts.contains_key(base_struct_name)
                    {
                        let base = contract_expression_as_program_expression(&expression)
                            .ok_or_else(|| {
                                self.error(
                                    "struct array indexing is only supported on current C fragments",
                                )
                            })?;
                        let source_index = index.clone();
                        let index =
                            contract_expression_as_program_expression(&index).ok_or_else(|| {
                                self.error("struct array indices must be current C expressions")
                            })?;
                        let mut indexes = vec![source_index];
                        while struct_array_type.is_some() && self.peek() == Some(&Token::LBracket) {
                            self.position += 1;
                            let next_index = self.parse_contract_expression()?;
                            self.expect(Token::RBracket)?;
                            contract_expression_as_program_expression(&next_index).ok_or_else(
                                || self.error("struct array indices must be current C expressions"),
                            )?;
                            indexes.push(next_index);
                        }
                        let array_type = struct_array_type
                            .take()
                            .unwrap_or_else(|| ProgramType::struct_type(base_struct_name).ptr());
                        let offset = if array_type.array_length().is_some() || indexes.len() > 1 {
                            let strides = array_type
                                .index_strides()
                                .ok_or_else(|| self.error("array stride overflow"))?;
                            if indexes.len() != strides.len() {
                                return Err(self.error(format!(
                                    "multidimensional struct array field requires {} indices, got {}",
                                    strides.len(),
                                    indexes.len()
                                )));
                            }
                            flatten_array_indices(
                                indexes
                                    .iter()
                                    .map(|index| {
                                        contract_expression_as_program_expression(index)
                                            .expect("validated C index")
                                    })
                                    .collect(),
                                &strides,
                            )
                        } else {
                            index
                        };
                        // Keep the subscripts as written beside the element
                        // address, so the access prints back as `a[i]`
                        // rather than as the byte arithmetic it lowers to.
                        expression = SyntaxTerm::ArrayIndex {
                            base: Box::new(expression),
                            indexes,
                            array_type,
                            lowered: {
                                if !matches!(self.peek(), Some(Token::Arrow | Token::Dot)) {
                                    return Err(self.error(format!(
                                        "a subscript of `struct {base_struct_name}` yields a struct; name a field after the subscript"
                                    )));
                                }
                                record_element_address(
                                    base,
                                    offset,
                                    base_struct_name,
                                    element_width,
                                )
                            },
                        };
                        place_type = owner;
                        struct_array_element_width = None;
                    } else if let Some(array_type) = struct_array_type.take() {
                        let strides = array_type
                            .index_strides()
                            .ok_or_else(|| self.error("array stride overflow"))?;
                        contract_expression_as_program_expression(&index).ok_or_else(|| {
                            self.error("struct array indices must be current C expressions")
                        })?;
                        let mut indexes = vec![index.clone()];
                        while self.peek() == Some(&Token::LBracket)
                            && !self.contract_bracket_is_range()
                        {
                            self.position += 1;
                            let next_index = self.parse_contract_expression()?;
                            self.expect(Token::RBracket)?;
                            contract_expression_as_program_expression(&next_index).ok_or_else(
                                || self.error("struct array indices must be current C expressions"),
                            )?;
                            indexes.push(next_index);
                        }
                        if indexes.len() != strides.len() {
                            return Err(self.error(format!(
                                "multidimensional scalar array field requires {} indices, got {}",
                                strides.len(),
                                indexes.len()
                            )));
                        }
                        let offset = flatten_array_indices(
                            indexes
                                .iter()
                                .map(|index| {
                                    contract_expression_as_program_expression(index)
                                        .expect("validated C index")
                                })
                                .collect(),
                            &strides,
                        );
                        // Keep the source rank of a multidimensional field
                        // access, as a global array access does: the
                        // flattened index alone prints as one subscript,
                        // which does not parse back.
                        expression = match contract_expression_as_program_expression(&expression) {
                            Some(lowered_base) if indexes.len() > 1 => SyntaxTerm::ArrayIndex {
                                base: Box::new(expression),
                                indexes,
                                array_type,
                                lowered: ProgramExpression::Index(
                                    Box::new(flattened_array_base(lowered_base, array_type)),
                                    Box::new(offset),
                                ),
                            },
                            _ => {
                                let offset = indexes
                                    .into_iter()
                                    .zip(&strides)
                                    .map(|(expression, &stride)| {
                                        if stride == 1 {
                                            expression
                                        } else {
                                            SyntaxTerm::Multiply(
                                                Box::new(expression),
                                                Box::new(SyntaxTerm::ProgramExpression(
                                                    crate::kernel::program_expression::stride_literal(stride),
                                                )),
                                            )
                                        }
                                    })
                                    .reduce(|left, right| {
                                        SyntaxTerm::Add(Box::new(left), Box::new(right))
                                    })
                                    .expect("array has indices");
                                SyntaxTerm::Index(Box::new(expression), Box::new(offset))
                            }
                        };
                        place_type = array_type.indexed_leaf_type().map(InterfaceType::from);
                        struct_array_element_width = None;
                    } else if let Some(array_type) = scalar_array_type.take() {
                        let strides = array_type
                            .index_strides()
                            .ok_or_else(|| self.error("array stride overflow"))?;
                        contract_expression_as_program_expression(&index).ok_or_else(|| {
                            self.error("global array indices must be current C expressions")
                        })?;
                        let mut indexes = vec![index.clone()];
                        while self.peek() == Some(&Token::LBracket)
                            && !self.contract_bracket_is_range()
                        {
                            self.position += 1;
                            let next_index = self.parse_contract_expression()?;
                            self.expect(Token::RBracket)?;
                            contract_expression_as_program_expression(&next_index).ok_or_else(
                                || self.error("global array indices must be current C expressions"),
                            )?;
                            indexes.push(next_index);
                        }
                        if indexes.len() != strides.len() {
                            return Err(self.error(format!(
                                "multidimensional global array requires {} indices, got {}",
                                strides.len(),
                                indexes.len()
                            )));
                        }
                        let lowered_base = contract_expression_as_program_expression(&expression)
                            .ok_or_else(|| {
                            self.error("global array base must be a current C expression")
                        })?;
                        let offset = flatten_array_indices(
                            indexes
                                .iter()
                                .map(|index| {
                                    contract_expression_as_program_expression(index)
                                        .expect("validated C index")
                                })
                                .collect(),
                            &strides,
                        );
                        expression = SyntaxTerm::ArrayIndex {
                            base: Box::new(expression),
                            indexes,
                            array_type,
                            lowered: ProgramExpression::Index(
                                Box::new(flattened_array_base(lowered_base, array_type)),
                                Box::new(offset),
                            ),
                        };
                        place_type = array_type.indexed_leaf_type().map(InterfaceType::from);
                        struct_array_element_width = None;
                    } else {
                        expression = SyntaxTerm::Index(Box::new(expression), Box::new(index));
                        place_type = place_type.and_then(InterfaceType::subscript_type);
                        struct_array_element_width = None;
                        struct_array_type = None;
                        scalar_array_type = None;
                    }
                }
                Some(Token::Arrow | Token::Dot) => {
                    // A pointer model field in a definition is a program value.
                    // Its members are the record's fields, not child resources.
                    if let SyntaxTerm::ResourceField(access) = &mut expression
                        && !place_type.is_some_and(|ty| ty.is_thin_pointer())
                    {
                        if self.peek() != Some(&Token::Dot) {
                            return Err(self.error("resource children use `.`, not `->`"));
                        }
                        self.position += 1;
                        let next = self.expect_ident("resource child or field name")?;
                        access
                            .children
                            .push(std::mem::replace(&mut access.field, next));
                        access.click_type = None;
                        continue;
                    }
                    if let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(owner),
                    )) = &expression
                        && self.peek() == Some(&Token::Dot)
                        && self.names.ended_instance_names.contains_key(owner)
                        && !self.names.is_bound(owner)
                        && self.at_depth == 0
                    {
                        return Err(self.unknown_instance(owner, "resource instance"));
                    }
                    // Inside `at(point, ..)`, a name whose block has ended
                    // names the instance it named at the point: lowering
                    // resolves it through the point's recorded scope.
                    let point_scoped = match &expression {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::BindingName::Named(owner),
                        )) if self.peek() == Some(&Token::Dot)
                            && self.at_depth > 0
                            && !self.names.is_bound(owner) =>
                        {
                            match self.names.ended_instance_names.get(owner) {
                                Some(Some(binding)) => Some(binding.clone()),
                                Some(None) => {
                                    return Err(self.error(format!(
                                        "`{owner}` named instances of different resources in blocks that have ended, so `at` cannot read its fields; give the instances different names"
                                    )));
                                }
                                None => None,
                            }
                        }
                        _ => None,
                    };
                    if let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(owner),
                    )) = &expression
                        && let Some((identity, resource_name)) = point_scoped
                            .clone()
                            .or_else(|| self.names.resource_bindings.get(owner).cloned())
                    {
                        let point_scope = if point_scoped.is_some() {
                            crate::surface::PointScope::PointOnly
                        } else if self.at_depth > 0 {
                            crate::surface::PointScope::PointThenLexical
                        } else {
                            crate::surface::PointScope::Lexical
                        };
                        if self.peek() != Some(&Token::Dot) {
                            return Err(self.error("resource fields use `.`, not `->`"));
                        }
                        let owner = owner.clone();
                        self.position += 1;
                        let field = self.expect_ident("resource field name")?;
                        if let Some(hidden) = self.hidden_child_field(&owner, &field) {
                            expression = hidden;
                            continue;
                        }
                        expression = SyntaxTerm::ResourceField(ResourceFieldAccess {
                            owner,
                            resource_name,
                            identity: identity
                                .instance()
                                .ok_or_else(|| self.error("a mutex authority has no fields"))?
                                .into(),
                            children: vec![],
                            field,
                            field_index: 0,
                            click_type: None,
                            point_scope,
                        });
                        continue;
                    }
                    // A tuple projection, `t.0`: no C field starts with a
                    // digit, so the receiver's type resolves it as it does
                    // a method (`design/tuples.md`).
                    // A Rust tuple struct's `s.0` is its field `_0`, read below.
                    if self.peek() == Some(&Token::Dot)
                        && let Some(Token::Number(index)) = self.tokens.get(self.position + 1)
                        && !struct_name.is_some_and(|name| self.struct_layouts.contains_key(name))
                    {
                        let method = crate::surface::tuples::projection_method(*index);
                        self.position += 2;
                        expression = SyntaxTerm::MethodCall {
                            receiver: Box::new(expression),
                            method,
                            arguments: Vec::new(),
                        };
                        continue;
                    }
                    // A method on a value of a Click type, resolved by the
                    // receiver's type during declaration expansion.
                    if self.peek() == Some(&Token::Dot)
                        && self.is_click_valued_receiver(&expression)
                        && matches!(self.tokens.get(self.position + 1), Some(Token::Ident(_)))
                        && self.tokens.get(self.position + 2) == Some(&Token::LParen)
                    {
                        self.position += 1;
                        let method = self.expect_ident("method name")?;
                        let arguments = self.parse_method_arguments()?;
                        expression = SyntaxTerm::MethodCall {
                            receiver: Box::new(expression),
                            method,
                            arguments,
                        };
                        continue;
                    }
                    if struct_array_element_width.is_some() {
                        return Err(self.error(
                            "arrays of embedded structs require an index before field access",
                        ));
                    }
                    self.position += 1;
                    let field_name = self.expect_field_name()?;
                    let surface_base = expression.clone();
                    let base = match &expression {
                        SyntaxTerm::Old(inner)
                        | SyntaxTerm::Exact(inner)
                        | SyntaxTerm::At {
                            expression: inner, ..
                        } => contract_expression_as_program_expression(inner),
                        _ => resource_body_program_expression(&expression),
                    }
                    .ok_or_else(|| self.error("field access requires a C pointer expression"))?;
                    let base = if std::mem::take(&mut box_reference) {
                        ProgramExpression::Load(Box::new(base))
                    } else {
                        base
                    };
                    if let Some(base_union_name) = union_name
                        && self.union_layouts.contains_key(base_union_name)
                    {
                        let field =
                            self.resolve_union_field_metadata(base_union_name, &field_name)?;
                        let pointer = self.union_member_pointer(base, &field);
                        place_type = Some(field.interface_type);
                        struct_array_element_width = None;
                        struct_array_type = None;
                        expression = SyntaxTerm::Field {
                            base: Box::new(surface_base),
                            field: field_name,
                            field_type: field.value_type(),
                            lowered: lowered_field_expression(pointer, &field),
                            offset_bytes: field.offset,
                        };
                    } else if let Some(base_struct_name) = struct_name
                        && self.struct_layouts.contains_key(base_struct_name)
                    {
                        let field = self.resolve_struct_field_metadata(
                            base_struct_name,
                            &field_name,
                            FieldUse::Load,
                        )?;
                        let pointer = self.member_field_pointer(base, &field);
                        place_type = Some(field.interface_type);
                        struct_array_element_width = field.array_element_width();
                        struct_array_type = field.indexed_type();
                        scalar_array_type = None;
                        expression = SyntaxTerm::Field {
                            base: Box::new(surface_base),
                            field: field_name,
                            field_type: field.value_type(),
                            lowered: lowered_field_expression(pointer, &field),
                            offset_bytes: field.offset,
                        };
                    } else {
                        expression = SyntaxTerm::Field {
                            base: Box::new(surface_base),
                            field: field_name.clone(),
                            field_type: None,
                            lowered: self.resolve_field_load(base, &field_name)?,
                            offset_bytes: crate::kernel::LayoutOffset::Bytes(0),
                        };
                        place_type = None;
                        struct_array_element_width = None;
                        struct_array_type = None;
                        scalar_array_type = None;
                    }
                }
                _ => unreachable!("postfix expression token checked above"),
            }
        }
    }

    /// Keep fields read through `R.parameter(name)` or `R.result` by
    /// name until the layout at the call is known ([`SyntaxTerm::call_field`]).
    fn parse_call_value_suffix(
        &mut self,
        mut expression: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        loop {
            match self.peek() {
                Some(Token::Dot) => {
                    self.position += 1;
                    let field = self.expect_field_name()?;
                    expression = SyntaxTerm::call_field(expression, field);
                }
                Some(Token::LBracket) => {
                    self.position += 1;
                    let index = self.parse_contract_expression()?;
                    self.expect(Token::RBracket)?;
                    expression = SyntaxTerm::Index(Box::new(expression), Box::new(index));
                }
                _ => return Ok(expression),
            }
        }
    }

    fn contract_bracket_is_range(&self) -> bool {
        if self.peek() != Some(&Token::LBracket) {
            return false;
        }
        let mut depth = 0usize;
        for token in self.tokens.iter().skip(self.position) {
            match token {
                Token::LBracket => depth += 1,
                Token::DotDot if depth == 1 => return true,
                Token::RBracket => {
                    if depth == 0 {
                        return false;
                    }
                    depth -= 1;
                    if depth == 0 {
                        return false;
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn parse_contract_match(&mut self) -> Result<SyntaxTerm, ClickError> {
        let bool_arms = std::mem::take(&mut self.bool_value_context);
        self.position += 1;
        let scrutinee = self.parse_contract_expression()?;
        self.expect(Token::LBrace)?;
        if self.starts_package_pattern() {
            return self.parse_package_expression(scrutinee, bool_arms);
        }
        let mut arms = Vec::new();
        while self.peek() != Some(&Token::RBrace) {
            // A tuple pattern, `(a, b) => ...` (`design/tuples.md`).
            let tuple_bindings = if self.peek() == Some(&Token::LParen) {
                Some(self.parse_tuple_components(|parser| {
                    parser.expect_surface_binder("tuple pattern binding")
                })?)
            } else {
                None
            };
            let (type_name, variant) = match &tuple_bindings {
                Some(bindings) => {
                    let name = crate::surface::tuples::type_name(bindings.len());
                    (name.clone(), name)
                }
                None => {
                    let type_name = self.expect_ident("match pattern datatype")?;
                    self.expect(Token::ColonColon)?;
                    (type_name, self.expect_ident("match pattern variant")?)
                }
            };
            let tuple_pattern = tuple_bindings.is_some();
            let mut bindings = tuple_bindings.unwrap_or_default();
            if self.peek() == Some(&Token::LParen) && !tuple_pattern {
                self.position += 1;
                if self.peek() != Some(&Token::RParen) {
                    loop {
                        bindings.push(self.expect_surface_binder("match pattern binding")?);
                        match self.peek() {
                            Some(Token::Comma) => self.position += 1,
                            Some(Token::RParen) => break,
                            Some(token) => {
                                return Err(self.error(format!(
                                    "expected `,` or `)` after match binding, got {}",
                                    token.describe()
                                )));
                            }
                            None => {
                                return Err(self.error("expected `)` after match bindings"));
                            }
                        }
                    }
                }
                self.expect(Token::RParen)?;
            }
            self.expect(Token::FatArrow)?;
            let newly_bound = bindings
                .iter()
                .filter_map(|binding| binding.written().map(str::to_owned))
                .filter(|binding| {
                    self.names
                        .insert(NameKind::ContractBinding, (*binding).clone())
                })
                .collect::<Vec<_>>();
            let names = self.names.scope();
            for binding in &bindings {
                self.names.shadow_outer_value(binding);
            }
            self.bind_program_payloads(
                &scrutinee,
                &variant,
                bindings.iter().map(|binding| binding.written()),
            );
            let body = self.parse_branch_value(bool_arms);
            self.names.end(names);
            for binding in newly_bound {
                self.names.remove(NameKind::ContractBinding, &binding);
            }
            let (_, body) = self.close_result_binder(&mut bindings, body?)?;
            arms.push(AlgebraicMatchArm {
                type_name,
                variant,
                bindings,
                body,
            });
            if self.peek() == Some(&Token::Comma) {
                self.position += 1;
            } else if self.peek() != Some(&Token::RBrace) {
                return Err(self.error("expected `,` or `}` after match arm"));
            }
        }
        self.expect(Token::RBrace)?;
        Ok(SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    /// Whether a `<region>.result` starts here: a `statement(...)` or
    /// `region(N)` region followed by `.result`. Read ahead only.
    fn looks_like_region_result(&mut self) -> bool {
        if !matches!(
            self.peek_ident(),
            Some("statement" | "region" | "call" | "loop")
        ) || self.peek_next() != Some(&Token::LParen)
        {
            return false;
        }
        let start = self.position;
        let found = self.parse_code_region_ref().is_ok()
            && self.peek() == Some(&Token::Dot)
            && matches!(self.peek_next(), Some(Token::Ident(name)) if name == "result" || name == "allocation" || name == "parameter");
        self.position = start;
        found
    }

    fn finish_string_literal_reference(
        &mut self,
        source: Option<String>,
        function: String,
    ) -> Result<SyntaxTerm, ClickError> {
        self.position += 2;
        self.expect(Token::LParen)?;
        let ordinal = self.expect_index("string literal ordinal")?;
        self.expect(Token::RParen)?;
        let source = if source.is_some() {
            source
        } else {
            let owners = self.string_literal_owners.get(&function).ok_or_else(|| {
                self.error(format!("C function `{function}` has no string literals"))
            })?;
            if owners.len() != 1 {
                return Err(self.error(format!(
                    "literal owner `{function}` is ambiguous; qualify its C source"
                )));
            }
            owners.first().expect("registered owner").clone()
        };
        let mut id = crate::kernel::StringLiteralId::new(
            function,
            u32::try_from(ordinal).map_err(|_| self.error("string literal ordinal exceeds u32"))?,
        );
        if let Some(source) = source {
            id = id.with_source(source);
        }
        let value = self
            .string_literal_values
            .get(&id)
            .cloned()
            .ok_or_else(|| self.error(format!("unknown string literal `{id}`")))?;
        self.named_string_literals.insert(id);
        Ok(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            value,
        )))
    }

    fn finish_static_reference(
        &mut self,
        query: crate::kernel::StaticBindingId,
    ) -> Result<SyntaxTerm, ClickError> {
        crate::instrumentation::record_deterministic_work(1);
        let id = self
            .local_bindings
            .statics
            .get_key_value(&query)
            .map(|(id, _)| id.clone())
            .ok_or_else(|| self.error(format!("unknown C static declaration `{query}`")))?;
        if self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("storage".into()))
            && self.tokens.get(self.position + 2) == Some(&Token::LParen)
        {
            self.position += 2;
            self.expect(Token::LParen)?;
            self.expect(Token::RParen)?;
            return Ok(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                ProgramValue::typed_pointer(
                    Address::new(
                        crate::kernel::AddressBase::StaticObject { binding: id },
                        crate::kernel::AddressOffset::constant(0),
                    ),
                    ProgramType::UInt8.ptr(),
                ),
            )));
        }
        Ok(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            id.into(),
        )))
    }

    fn take_binding_reference(
        &mut self,
        allow_string_literal: bool,
    ) -> Result<Option<SyntaxTerm>, ClickError> {
        let start = self.position;
        let first = match self.peek() {
            Some(Token::Ident(name)) => (false, name.clone()),
            Some(Token::String(name)) => (true, name.clone()),
            _ => return Ok(None),
        };
        self.position += 1;
        let (source, function) = if self.peek() == Some(&Token::ColonColon) {
            self.position += 1;
            let Some(Token::Ident(function)) = self.peek() else {
                self.position = start;
                return Ok(None);
            };
            let function = function.clone();
            self.position += 1;
            let source = if first.0 {
                first.1.clone()
            } else {
                // Source aliases use the same qualification as C objects.
                match self.lookup_source_alias(&first.1)? {
                    Some(source) => source.clone(),
                    None => {
                        self.position = start;
                        return Ok(None);
                    }
                }
            };
            (Some(source), function)
        } else {
            if first.0 {
                self.position = start;
                return Ok(None);
            }
            if let Some((alias, name)) = first.1.split_once("::") {
                let Some(source) = self.lookup_source_alias(alias)?.cloned() else {
                    self.position = start;
                    return Ok(None);
                };
                (Some(source), name.to_string())
            } else {
                (None, first.1.clone())
            }
        };
        if allow_string_literal
            && self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("string_literal".into()))
        {
            return self
                .finish_string_literal_reference(source, function)
                .map(Some);
        }
        // A file owns its static declarations directly; a function's statics
        // use the same tree selector as its parameters and automatic locals.
        if function == "static" && self.peek() == Some(&Token::LParen) {
            self.position += 1;
            let source = if source.is_some() {
                source
            } else {
                if self.local_bindings.static_files.len() != 1 {
                    return Err(self.error("file-static owner is ambiguous; qualify its C source"));
                }
                self.local_bindings
                    .static_files
                    .first()
                    .expect("one file-static owner")
                    .clone()
            };
            let ordinal = u32::try_from(self.expect_index("static declaration ordinal")?)
                .map_err(|_| self.error("static declaration ordinal exceeds u32"))?;
            self.expect(Token::RParen)?;
            let query = crate::kernel::StaticBindingId::new(
                crate::kernel::StaticBindingOwner::File(source),
                ordinal,
                String::new(),
            );
            return self.finish_static_reference(query).map(Some);
        }
        if self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("static".into()))
        {
            self.position += 2;
            self.expect(Token::LParen)?;
            let source = if source.is_some() {
                source
            } else {
                let owners = self.local_bindings.owners.get(&function).ok_or_else(|| {
                    self.error(format!("unknown C declaration owner `{function}`"))
                })?;
                if owners.len() != 1 {
                    return Err(self.error(format!(
                        "declaration owner `{function}` is ambiguous; qualify its C source"
                    )));
                }
                owners.first().expect("one declaration owner").clone()
            };
            let ordinal = u32::try_from(self.expect_index("static declaration ordinal")?)
                .map_err(|_| self.error("static declaration ordinal exceeds u32"))?;
            self.expect(Token::RParen)?;
            let query = crate::kernel::StaticBindingId::new(
                crate::kernel::StaticBindingOwner::Function(crate::kernel::LocalFunctionId::new(
                    source, function,
                )),
                ordinal,
                String::new(),
            );
            return self.finish_static_reference(query).map(Some);
        }
        let mut path = Vec::new();
        while self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("statement".into()))
            && self.tokens.get(self.position + 2) == Some(&Token::LParen)
        {
            self.position += 2;
            self.expect(Token::LParen)?;
            path.push(
                u32::try_from(self.expect_index("statement ordinal")?)
                    .map_err(|_| self.error("statement ordinal exceeds u32"))?,
            );
            self.expect(Token::RParen)?;
        }
        if self.tokens.get(self.position + 2) != Some(&Token::LParen) {
            self.position = start;
            return Ok(None);
        }
        let (parameter, compound_literal) = match (self.peek(), self.peek_next()) {
            (Some(Token::Dot), Some(Token::Ident(selector))) if selector == "local" => {
                (false, false)
            }
            (Some(Token::Dot), Some(Token::Ident(selector)))
                if selector == "parameter" && path.is_empty() =>
            {
                (true, false)
            }
            (Some(Token::Dot), Some(Token::Ident(selector)))
                if selector == "compound_literal" && path.is_empty() =>
            {
                (false, true)
            }
            _ => {
                self.position = start;
                return Ok(None);
            }
        };
        // A code region's existing `.parameter(name)` names a by-value
        // call copy. Numeric declaration selectors use a separate grammar.
        if parameter && !matches!(self.tokens.get(self.position + 3), Some(Token::Number(_))) {
            self.position = start;
            return Ok(None);
        }
        self.position += 2;
        self.expect(Token::LParen)?;
        let source = if source.is_some() {
            source
        } else {
            let owners =
                self.local_bindings.owners.get(&function).ok_or_else(|| {
                    self.error(format!("unknown C declaration owner `{function}`"))
                })?;
            if owners.len() != 1 {
                return Err(self.error(format!(
                    "declaration owner `{function}` is ambiguous; qualify its C source"
                )));
            }
            owners
                .first()
                .expect("registered declaration owner")
                .clone()
        };
        let id = if path.is_empty() {
            let ordinal_kind = if compound_literal {
                "compound literal ordinal"
            } else {
                "declaration ordinal"
            };
            let ordinal = u32::try_from(self.expect_index(ordinal_kind)?)
                .map_err(|_| self.error(format!("{ordinal_kind} exceeds u32")))?;
            let owner = crate::kernel::LocalFunctionId::new(source, function);
            let query = if compound_literal {
                crate::kernel::LocalBindingId::compound_literal(owner, ordinal)
            } else {
                crate::kernel::LocalBindingId::new(owner, parameter, ordinal, None)
            };
            self.local_bindings
                .declarations
                .get_key_value(&query)
                .map(|(id, _)| id.clone())
                .ok_or_else(|| {
                    let kind = if compound_literal {
                        "compound literal"
                    } else {
                        "declaration"
                    };
                    self.error(format!("unknown C {kind} `{query}`"))
                })?
        } else {
            let name = self.expect_ident("local declaration name")?;
            self.local_bindings
                .sites
                .get(&(source, function.clone(), path, name.clone()))
                .cloned()
                .ok_or_else(|| {
                    self.error(format!(
                        "statement of `{function}` does not declare local `{name}`"
                    ))
                })?
        };
        self.expect(Token::RParen)?;
        if self.peek() == Some(&Token::Dot)
            && self.peek_next() == Some(&Token::Ident("storage".into()))
            && self.tokens.get(self.position + 2) == Some(&Token::LParen)
        {
            self.position += 2;
            self.expect(Token::LParen)?;
            let kind = self.expect_ident("storage instance kind")?;
            let instance = match kind.as_str() {
                "implicit" => crate::kernel::LocalStorageInstance::Implicit,
                "parameter" => crate::kernel::LocalStorageInstance::ValueParameter,
                "lifetime" | "frame" => {
                    self.expect(Token::Comma)?;
                    let number = self.expect_index("storage instance number")? as u64;
                    if kind == "lifetime" {
                        crate::kernel::LocalStorageInstance::Lifetime(number)
                    } else {
                        crate::kernel::LocalStorageInstance::Frame(number)
                    }
                }
                _ => {
                    return Err(self.error(
                        "storage kind must be `implicit`, `parameter`, `lifetime` or `frame`",
                    ));
                }
            };
            self.expect(Token::RParen)?;
            self.addressed_names.push(id.clone().into());
            return Ok(Some(SyntaxTerm::ProgramExpression(
                ProgramExpression::value(ProgramValue::typed_pointer(
                    Address::new(
                        crate::kernel::AddressBase::AutomaticLocal {
                            binding: id,
                            instance,
                        },
                        crate::kernel::AddressOffset::constant(0),
                    ),
                    ProgramType::UInt8.ptr(),
                )),
            )));
        }
        Ok(Some(SyntaxTerm::ProgramExpression(
            ProgramExpression::Variable(id.into()),
        )))
    }

    fn parse_contract_primary(&mut self) -> Result<SyntaxTerm, ClickError> {
        if let Some(literal) = self.parse_struct_value_literal()? {
            return Ok(literal);
        }
        if let Some(binding) = self.take_binding_reference(true)? {
            return Ok(binding);
        }
        let start = self.position;
        // A region member starts with a label and a dot or an indexed
        // selector. Do not build a rejected region diagnostic for every
        // literal, or read a whole path again for each possible member.
        if self.peek_ident().is_some()
            && matches!(self.peek_next(), Some(Token::Dot | Token::LParen))
            && let Ok(region) = self.parse_code_region_ref()
            && self.peek() == Some(&Token::Dot)
            && let Some(Token::Ident(member)) = self.peek_next()
        {
            match (region, member.as_str()) {
                (region, "footprint") => {
                    self.position += 2;
                    return Ok(SyntaxTerm::Resource(Box::new(ResourceSubject::Footprint(
                        region,
                    ))));
                }
                (CodeRegionRef::Loop(index), "iter") => {
                    self.position += 2;
                    if let Some(expression) = self.take_rust_iterator_method("iter", Some(index))? {
                        return Ok(expression);
                    }
                    return Err(self.error(format!(
                        "`loop({index}).iter` is read through one of Rust's accessors, such as `loop({index}).iter.len()`"
                    )));
                }
                (CodeRegionRef::Loop(index), crate::surface::LOOP_ITERATIONS_NAME) => {
                    self.position += 2;
                    return Ok(SyntaxTerm::Binding(
                        crate::surface::loop_iterations_spelling(index),
                    ));
                }
                _ => {}
            }
        }
        self.position = start;
        // A proof may need the previous binding of a name shadowed by an
        // introduced quantifier. Keep the qualification on the variable name
        // until the proof scope substitutes its checked binder identity.
        if self.proof_nesting > 0
            && self.peek_ident() == Some("outer")
            && self.peek_next() == Some(&Token::Dot)
            // A record or resource instance named `outer` still has
            // ordinary field accesses in proofs.
            && !self.names.resource_bindings.contains_key("outer")
            && self.named_struct("outer").is_none()
            && self.named_struct("&outer").is_none()
            && !self.names.object_declarations.contains_key("outer")
        {
            let start = self.position;
            let mut depth = 0;
            while self.peek_ident() == Some("outer") && self.peek_next() == Some(&Token::Dot) {
                self.position += 2;
                depth += 1;
            }
            if let Some(name) = self.peek_ident().map(str::to_string) {
                self.position += 1;
                return Ok(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    format!("{}{}", "outer.".repeat(depth), name).into(),
                )));
            }
            self.position = start;
        }
        if self.is_qualified_program_name() {
            let (name, lowered) = self.parse_qualified_program_name()?;
            return Ok(SyntaxTerm::QualifiedC { name, lowered });
        }
        // Region values sit beside their `entry` and `exit` points: `.result`
        // is the returned value; `.allocation` is the fresh heap identity.
        if self.looks_like_region_result() {
            let region = self.parse_code_region_ref()?;
            let allocation = self.peek_next() == Some(&Token::Ident("allocation".to_string()));
            let parameter = self.peek_next() == Some(&Token::Ident("parameter".to_string()));
            self.position += 2;
            // `.parameter(name)` is a call's copy of a by-value aggregate
            // argument: an object whose layout the call bound.
            if parameter {
                self.expect(Token::LParen)?;
                let name = self.expect_ident("parameter name")?;
                self.expect(Token::RParen)?;
                return Ok(SyntaxTerm::RegionParameter { region, name });
            }
            // A generated Rust proof may refer to the slice returned by a
            // call directly, without binding its result to a local first.
            if !allocation
                && self.verifies_rust()
                && let Some(length) = self.take_slice_projection()
            {
                return Ok(SyntaxTerm::Call {
                    name: if length {
                        RUST_SLICE_LEN
                    } else {
                        RUST_SLICE_AS_PTR
                    }
                    .into(),
                    arguments: vec![SyntaxTerm::RegionResult(region)].into(),
                });
            }
            return Ok(if allocation {
                SyntaxTerm::RegionAllocation(region)
            } else {
                SyntaxTerm::RegionResult(region)
            });
        }
        if self.peek_ident() == Some("match") {
            if self.match_nesting >= MATCH_NESTING_LIMIT {
                return Err(self.error(format!(
                    "match nesting exceeds Click's supported depth of {MATCH_NESTING_LIMIT}"
                )));
            }
            self.match_nesting += 1;
            let result = self.parse_contract_match();
            self.match_nesting -= 1;
            return result;
        }
        if self.peek_ident() == Some("if") {
            if self.contract_if_nesting >= CONTRACT_IF_NESTING_LIMIT {
                return Err(self.error(format!(
                    "contract conditional expression nesting exceeds Click's supported depth of {CONTRACT_IF_NESTING_LIMIT}"
                )));
            }
            self.contract_if_nesting += 1;
            let result = self.parse_contract_if_expression();
            self.contract_if_nesting -= 1;
            return result;
        }

        self.parse_contract_non_match_primary()
    }

    #[inline(never)]
    fn parse_contract_non_match_primary(&mut self) -> Result<SyntaxTerm, ClickError> {
        // Exact outcome storage identities. Naming one grants no access rights.
        if matches!(self.peek_ident(), Some("result" | "exception"))
            && self.tokens.get(self.position + 1) == Some(&Token::Dot)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(name)) if name == "storage")
            && self.tokens.get(self.position + 3) == Some(&Token::LParen)
        {
            let exceptional = self.peek_ident() == Some("exception");
            self.position += 4;
            let block = if exceptional {
                crate::kernel::AddressBase::ContractException
            } else if self.peek() == Some(&Token::RParen) {
                crate::kernel::AddressBase::ContractResult
            } else {
                let kind = self.expect_ident("return storage kind `frame`")?;
                if kind != "frame" {
                    return Err(self.error("return storage kind must be `frame`"));
                }
                self.expect(Token::Comma)?;
                let frame = self.expect_u64("return storage frame")?;
                crate::kernel::AddressBase::AggregateReturn { frame }
            };
            self.expect(Token::RParen)?;
            return Ok(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                ProgramValue::typed_pointer(
                    Address::new(block, crate::kernel::AddressOffset::constant(0)),
                    ProgramType::UInt8.ptr(),
                ),
            )));
        }

        if self.peek_ident() == Some("unpack") && self.peek_next() == Some(&Token::LessThan) {
            return self.parse_package_observation();
        }
        if self.peek_next() == Some(&Token::LParen) {
            match self.peek_ident() {
                Some(name @ ("pack" | "tag")) if self.package_builtin(name) => {
                    let form = if name == "pack" {
                        super::PackageForm::Pack
                    } else {
                        super::PackageForm::Tag
                    };
                    self.position += 2;
                    let operand = self.parse_contract_expression()?;
                    self.expect(Token::RParen)?;
                    return Ok(form.apply(operand));
                }
                Some("type_of") if self.package_builtin("type_of") => {
                    self.position += 2;
                    let expression = self.parse_contract_expression()?;
                    self.expect(Token::RParen)?;
                    return Ok(SyntaxTerm::TypeOf(Box::new(expression)));
                }
                Some("type") => {
                    self.position += 2;
                    let (ty, _) = self.parse_click_type()?;
                    self.expect(Token::RParen)?;
                    return Ok(SyntaxTerm::TypeValue(Box::new(ty)));
                }
                Some("float32_from_bits") => return self.parse_float_bits(32),
                Some("float64_from_bits") => return self.parse_float_bits(64),
                _ => {}
            }
        }
        if self.peek_ident() == Some("prop") && self.peek_next() == Some(&Token::LBrace) {
            self.position += 2;
            let proposition = self.parse_proposition()?;
            self.expect(Token::RBrace)?;
            return Ok(SyntaxTerm::Proposition(Box::new(proposition)));
        }
        if self.peek() == Some(&Token::Pipe) {
            self.position += 1;
            let mut parameters = Vec::new();
            let mut bound = BTreeSet::new();
            if self.peek() != Some(&Token::Pipe) {
                loop {
                    let name = self.expect_surface_binder("lambda parameter name")?;
                    self.refuse_bool_literal_binder(&name)?;
                    if !bound.insert(name.clone()) {
                        return Err(self.error(format!("duplicate lambda parameter `{name}`")));
                    }
                    self.expect(Token::Colon)?;
                    let (click_type, _) = self.parse_click_type()?;
                    parameters.push((name, click_type));
                    if self.peek() != Some(&Token::Comma) {
                        break;
                    }
                    self.position += 1;
                }
            }
            self.expect(Token::Pipe)?;
            self.expect(Token::Arrow)?;
            let (result, _) = self.parse_click_type()?;
            self.expect(Token::LBrace)?;
            let previous_bool = std::mem::replace(&mut self.bool_value_context, false);
            let previous_integer = std::mem::replace(
                &mut self.integer_literal_context,
                result == ClickType::Integer,
            );
            let scope = self.names.scope();
            let mut shadowed = Vec::new();
            for (name, ty) in &parameters {
                self.names.shadow_outer_value(name);
                self.names.set_scoped(NameKind::ContractBinding, name, true);
                self.names
                    .set_scoped(NameKind::IntegerParameter, name, *ty == ClickType::Integer);
                self.names.set_scoped(NameKind::IntegerLet, name, false);
                self.names.set_scoped_spec_type(name, ty.interface_type());
                shadowed.push(self.bind_let_operand(name, Some(ty), None));
            }
            let body = if result == ClickType::Proposition {
                self.parse_proposition()
                    .map(|body| SyntaxTerm::Proposition(Box::new(body)))
            } else {
                self.parse_branch_value(result == ClickType::Program(InterfaceType::Bool))
                    .and_then(|body| match &result {
                        ClickType::Integer => Ok(self.at_integer_position(body)),
                        ClickType::Program(ty) => {
                            self.typed_let_literal("lambda result", *ty, body)
                        }
                        _ => Ok(body),
                    })
            };
            self.unbind_let_operands(shadowed);
            self.names.end(scope);
            self.bool_value_context = previous_bool;
            self.integer_literal_context = previous_integer;
            let body = body?;
            self.expect(Token::RBrace)?;
            let (_, body) =
                self.close_result_binder(parameters.iter_mut().map(|(name, _)| name), body)?;
            super::lambdas::validate_body_state(&body)?;
            return Ok(SyntaxTerm::Lambda {
                parameters,
                result,
                body: Box::new(body),
            });
        }

        if self.looks_like_algebraic_constructor() {
            let algebraic_type = self.parse_algebraic_type_application()?;
            self.expect(Token::ColonColon)?;
            let variant = self.expect_ident("algebraic constructor variant")?;
            let mut arguments = Vec::new();
            if self.peek() == Some(&Token::LParen) {
                self.position += 1;
                if self.peek() != Some(&Token::RParen) {
                    arguments.push(self.parse_contract_expression()?);
                    while self.peek() == Some(&Token::Comma) {
                        self.position += 1;
                        arguments.push(self.parse_contract_expression()?);
                    }
                }
                self.expect(Token::RParen)?;
            }
            let arguments = self.observe_integer_fields(&algebraic_type.name, &variant, arguments);
            return Ok(SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments,
            });
        }

        if self.peek() == Some(&Token::LBracket) {
            return self.parse_contract_sequence_literal();
        }

        if self.peek_ident() == Some("offsetof") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            return self
                .parse_offsetof_expression()
                .map(SyntaxTerm::ProgramExpression);
        }

        // `alignof(type)`: a number, or an abstract type's `alignof(T)` term.
        if self.peek_ident() == Some("alignof") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let alignment = self.parse_alignof_operand()?;
            self.expect(Token::RParen)?;
            let expression = match alignment {
                Alignment::Bytes(bytes) => {
                    crate::kernel::program_expression::uint64_literal(u64::from(bytes))
                }
                Alignment::Of(parameter) => parameter.alignment_expression(),
            };
            return Ok(SyntaxTerm::ProgramExpression(expression));
        }

        if self.peek_ident() == Some("sizeof") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let bytes = if self.peek_ident() == Some("struct") {
                self.position += 1;
                let name = self.expect_ident("struct name")?;
                self.expect(Token::RParen)?;
                let size = self
                    .struct_layouts
                    .get(&name)
                    .ok_or_else(|| self.error(format!("unknown struct declaration `{name}`")))?
                    .size();
                if let crate::kernel::LayoutSize::Of(layout) = size {
                    return Ok(SyntaxTerm::ProgramExpression(layout.size_expression()));
                }
                size.concrete()
            } else if let Some(name) = self
                .peek_ident()
                .filter(|name| self.theorem_element_types.contains(*name))
                && self.peek_next() == Some(&Token::RParen)
            {
                // A theorem's element size: each use of the theorem reads it
                // as its own element's (`generics::fix_element_sizes`).
                let parameter = crate::kernel::TypeParameterName::intern(name);
                self.position += 2;
                return Ok(SyntaxTerm::ProgramExpression(parameter.size_expression()));
            } else {
                // A Rust sidecar names the type as Rust does, `crate::Node`.
                let parsed_type = if self.verifies_rust() {
                    self.parse_rust_type()?
                } else {
                    self.parse_type()?
                };
                self.expect(Token::RParen)?;
                if parsed_type.interface_type == InterfaceType::Void {
                    return Err(self.error("`sizeof(void)` is not supported"));
                }
                // The size of an abstract type is the type's own, a number
                // Click does not know: `sizeof(T)`, which each instance reads
                // as its type argument's size.
                if let InterfaceType::Parameter(parameter) = parsed_type.interface_type {
                    return Ok(SyntaxTerm::ProgramExpression(parameter.size_expression()));
                }
                match parsed_type.interface_type.struct_name() {
                    Some(name) => {
                        // A symbolic struct's size is its `sizeof` term, a
                        // number the instance fixes, as `sizeof(T)` is.
                        if let Some(crate::kernel::LayoutSize::Of(layout)) =
                            self.struct_layouts.get(name).map(|layout| layout.size())
                        {
                            return Ok(SyntaxTerm::ProgramExpression(layout.size_expression()));
                        }
                        self.struct_layouts
                            .get(name)
                            .ok_or_else(|| {
                                self.error(format!("unknown struct declaration `{name}`"))
                            })?
                            .size_bytes()
                    }
                    _ => parsed_type.interface_type.abi_size_bytes(),
                }
            };
            return Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::layout_bytes_literal(bytes),
            ));
        }
        if self.peek_ident() == Some("let") {
            if self.contract_expression_nesting >= CONTRACT_LET_RECURSION_LIMIT {
                return Err(self.error(format!(
                    "nested contract value binding exceeds Click's supported depth of {CONTRACT_LET_RECURSION_LIMIT}"
                )));
            }
            self.contract_expression_nesting += 1;
            let result = self.parse_contract_value_let_expression();
            self.contract_expression_nesting -= 1;
            return result;
        }

        if self.peek_ident() == Some("old") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let expression = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            self.refuse_result_in_program_point_expression(None, &expression)?;
            return Ok(SyntaxTerm::Old(Box::new(expression)));
        }

        if self.peek_ident() == Some("exact") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let place = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            return Ok(SyntaxTerm::Exact(Box::new(place)));
        }

        // A declaration or binder named `shadowed` keeps its own meaning.
        if self.starts_shadowed() {
            return self.parse_shadowed_term();
        }

        if self.peek_ident() == Some("at") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let selector = self.parse_program_point_selector()?;
            self.expect(Token::Comma)?;
            self.at_depth += 1;
            let expression = self.parse_contract_expression();
            self.at_depth -= 1;
            let expression = expression?;
            self.expect(Token::RParen)?;
            self.refuse_result_in_program_point_expression(Some(&selector), &expression)?;
            return Ok(SyntaxTerm::At {
                selector,
                expression: Box::new(expression),
            });
        }

        // `program::name` names the verified program's binding `name`, as the
        // program itself resolves it at this point, where a Click name has the
        // same spelling (`result`, `iterations`). The form is the same in every
        // source language.
        if self.peek_ident() == Some("program")
            && self.peek_next() == Some(&Token::ColonColon)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(_)))
        {
            self.position += 2;
            let name = self.expect_ident("program binding name")?;
            if let Some(component) = self.take_rust_slice_method(&name, true) {
                return Ok(component);
            }
            self.refuse_unknown_loop_value(&name)?;
            return Ok(SyntaxTerm::ProgramBinding(name));
        }
        // The earlier language-named forms are refused with their replacement.
        if matches!(self.peek_ident(), Some("c" | "rust"))
            && self.peek_next() == Some(&Token::LParen)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(_)))
            && self.tokens.get(self.position + 3) == Some(&Token::RParen)
            && !matches!(
                self.peek_ident()
                    .and_then(|name| self.specification_binding_kind(name)),
                Some(spec_arithmetic::SpecificationBinding::Function { .. })
            )
        {
            let (Some(Token::Ident(form)), Some(Token::Ident(name))) = (
                self.tokens.get(self.position),
                self.tokens.get(self.position + 2),
            ) else {
                unreachable!("checked above");
            };
            return Err(self.error(format!(
                "`{form}({name})` is no longer Click syntax: a program binding is `program::{name}`"
            )));
        }

        if self.peek_ident() == Some("address") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let pointer = self.parse_contract_expression()?;
            let source_pointer = pointer;
            self.expect(Token::RParen)?;
            let op = CUnaryOp::Cast(CastShape::new(
                ProgramType::UInt64,
                crate::kernel::IntegerCastMode::Standard,
            ));
            // As with numeric casts, the contract operand supplies the value.
            // Saved reads and named call results need not have a current C AST.
            let Some(pointer) = contract_expression_as_program_expression(&source_pointer) else {
                let term = SyntaxTerm::CUnary {
                    operand: Box::new(source_pointer),
                    op,
                };
                self.address_terms.insert(term.clone());
                return Ok(term);
            };
            let cast = op.apply(pointer);
            self.address_casts.insert(cast.clone());
            // Preserve the canonical C form for ordinary names (alignment
            // recognition and stored-origin inference use it). Historical and
            // constructed operands retain their authoritative Surface operand.
            if matches!(
                &source_pointer,
                SyntaxTerm::Binding(_)
                    | SyntaxTerm::ProgramBinding(_)
                    | SyntaxTerm::ProgramExpression(_)
                    | SyntaxTerm::QualifiedC { .. }
            ) {
                return Ok(crate::surface::lowering::contract_c_unary(
                    source_pointer,
                    cast,
                ));
            }
            return Ok(SyntaxTerm::CUnary {
                operand: Box::new(source_pointer),
                op,
            });
        }

        if self.peek_ident() == Some("byte_offset") && self.peek_next() == Some(&Token::LParen) {
            self.position += 2;
            let source_pointer = self.parse_contract_expression()?;
            self.expect(Token::Comma)?;
            let bytes = match self.next() {
                Some(Token::Number(bytes)) => bytes,
                Some(token) => {
                    return Err(self.error(format!(
                        "byte offset expects a nonnegative byte count, got {token}"
                    )));
                }
                None => {
                    return Err(self
                        .error("byte offset expects a nonnegative byte count, got end of input"));
                }
            };
            self.expect(Token::RParen)?;
            return Ok(crate::surface::lowering::byte_offset_term(
                source_pointer,
                bytes,
            ));
        }

        if let Some(TypedLoadHead {
            value_type,
            volatile,
            pointee_constant,
        }) = self.take_typed_load_head()?
        {
            self.expect(Token::LParen)?;
            let pointer = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            let source_pointer = pointer.clone();
            if let Some(pointer) = contract_expression_as_program_expression(&pointer) {
                return Ok(crate::surface::lowering::contract_c_unary(
                    source_pointer,
                    ProgramExpression::TypedLoad {
                        pointer: Box::new(pointer),
                        value_type,
                        volatile,
                        pointee_constant,
                        access_class: None,
                        source: Default::default(),
                    },
                ));
            }
            // The operand remains authoritative during spec lowering. A
            // historical pointer selects an address, while this load uses
            // the surrounding clause's memory state.
            return Ok(SyntaxTerm::MemoryLoad {
                pointer: Box::new(source_pointer),
                value_type,
                volatile,
                pointee_constant,
            });
        }

        // `count(resource(args))` is the declared-resource population operator.
        // Keep the existing pure `count(array, lo, hi, value)` function
        // unambiguous by recognizing the operator only when its first token is
        // itself visibly a resource call.
        if self.peek_ident() == Some("count")
            && self.peek_next() == Some(&Token::LParen)
            && self.looks_like_resource_count()
        {
            self.position += 2;
            let resource = self.parse_resource_count_pattern()?;
            self.expect(Token::RParen)?;
            return Ok(SyntaxTerm::ResourceCount(Box::new(resource)));
        }

        if let Some((receiver, width)) = self.object_resource_field_selector() {
            let owner = object_model::object_resource_spelling(receiver);
            if let Some((identity, resource_name)) =
                self.names.resource_bindings.get(&owner).cloned()
            {
                self.position += width + 1;
                let field = self.expect_ident("object resource field")?;
                return Ok(SyntaxTerm::ResourceField(ResourceFieldAccess {
                    owner,
                    resource_name,
                    identity: identity
                        .instance()
                        .ok_or_else(|| self.error("an object resource must be an instance"))?
                        .into(),
                    children: vec![],
                    field,
                    field_index: 0,
                    click_type: None,
                    point_scope: crate::surface::PointScope::Lexical,
                }));
            }
        }

        if self.peek_ident().is_some() && self.call_open().is_some() {
            let (name, arguments) = self.parse_call_arguments("function name")?;
            if self.names.contains(NameKind::ContractBinding, &name)
                || matches!(
                    self.specification_binding_kind(&name),
                    Some(spec_arithmetic::SpecificationBinding::Function { .. })
                )
            {
                if !arguments.types.is_empty() {
                    return Err(
                        self.error(format!("a callback `{name}` does not take type arguments"))
                    );
                }
                return Ok(SyntaxTerm::Apply {
                    function: Box::new(SyntaxTerm::Binding(name)),
                    arguments: arguments.values,
                });
            }
            let call = SyntaxTerm::Call {
                name: name.clone(),
                arguments,
            };
            if self.peek() == Some(&Token::Dot) && self.declared_resource_fields.contains_key(&name)
            {
                let target = self.names.resource_targets.select(&call).map_err(|()| {
                    self.error(format!(
                        "resource selector `{}` is ambiguous; use an instance name",
                        crate::surface::diagnostics::describe_contract_expression(&call)
                    ))
                })?;
                if target.is_none()
                    && self.names.has_opened_composite_call(&call)
                    && let Some(Token::Ident(slot)) = self.peek_next()
                    && self
                        .declared_resource_witnesses
                        .get(&name)
                        .is_some_and(|witnesses| witnesses.contains(slot))
                {
                    let selector = crate::surface::diagnostics::describe_contract_expression(&call);
                    let binding = SyntaxTerm::Binding(format!("{selector}.{slot}"));
                    self.position += 2;
                    return Ok(binding);
                }
                let target = target.ok_or_else(|| {
                    let selector = crate::surface::diagnostics::describe_contract_expression(&call);
                    if self.names.resource_targets.has_from_call(&name) {
                        self.error(format!(
                            "resource selector `{selector}` has no instance in scope; an \
                                 instance of `{name}` a step produced took its arguments from \
                                 the call, so select it by its binder name"
                        ))
                    } else {
                        self.error(format!(
                            "resource selector `{selector}` has no instance in scope"
                        ))
                    }
                })?;
                let ResourceClause::Named { binding, .. } = target else {
                    unreachable!()
                };
                let identity = binding.identity;
                let mut path = Vec::new();
                while self.peek() == Some(&Token::Dot) {
                    self.position += 1;
                    path.push(self.expect_ident("resource child or field name")?);
                }
                // Hidden records retain a flat schema key such as first.v.
                // This selects that exact slot, without opening the child.
                return Ok(SyntaxTerm::ResourceField(ResourceFieldAccess {
                    owner: crate::surface::diagnostics::describe_contract_expression(&call),
                    resource_name: name,
                    identity: identity
                        .instance()
                        .ok_or_else(|| self.error("a mutex authority has no fields"))?
                        .into(),
                    children: vec![],
                    field: path.join("."),
                    field_index: 0,
                    click_type: None,
                    point_scope: crate::surface::PointScope::Lexical,
                }));
            }
            return Ok(call);
        }

        match self.next() {
            Some(Token::Ident(name)) if name == "by" => {
                Err(self.error("expected contract expression, got `by`"))
            }
            Some(Token::Ident(name)) => {
                if let Some(field) = self.names.resource_fields.get(&name) {
                    return Ok(SyntaxTerm::ResourceField(field.clone()));
                }
                // Inside a loop, `iter` is the loop's iterator, read through
                // its accessors, even where the function has a local of
                // that name, which is `program::iter`.
                if name == "iter"
                    && let Some(expression) = self.take_rust_iterator_method(&name, None)?
                {
                    return Ok(expression);
                }
                if self.names.contains_any(NameKind::VALUES, &name)
                    || self.specification_binding_kind(&name).is_some()
                    || self.is_slice_binding(&name)
                {
                    Ok(SyntaxTerm::Binding(name))
                } else {
                    match self.names.algebraic_params.get(&name) {
                        Some((algebraic_type, binder_index)) => {
                            Ok(SyntaxTerm::AlgebraicVariable {
                                name: name.into(),
                                algebraic_type: algebraic_type.clone(),
                                binder_index: *binder_index,
                            })
                        }
                        None => match self.bool_literal_spelling(&name) {
                            Some(value) => Ok(bool_literal(value)),
                            None => self.c_variable_expression(name),
                        },
                    }
                }
            }
            // Keep unsuffixed specification numerals contextual until typing.
            // A surrounding conversion or Integer-valued expression may supply
            // that context even when the enclosing theorem has only C params.
            Some(Token::Number(value)) => Ok(SyntaxTerm::IntegerLiteral(value.to_string())),
            Some(Token::RustInteger(literal)) => literal.contract_expression(false).map_err(|message| self.error(message)),
            Some(Token::BigNumber(value)) => Ok(SyntaxTerm::IntegerLiteral(value)),
            Some(Token::UnsuffixedInt64(value)) => {
                Ok(SyntaxTerm::IntegerLiteral(value.to_string()))
            }
            Some(Token::UnsuffixedUInt64(value)) => {
                Ok(SyntaxTerm::IntegerLiteral(value.to_string()))
            }
            Some(Token::ByteString(bytes)) => Ok(byte_list_expression(&bytes)),
            Some(Token::UInt8Number(value)) => Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint8_literal(value),
            )),
            Some(Token::UInt32Number(value)) => Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint32_literal(value),
            )),
            Some(Token::Int64MinimumMagnitude) => Err(self.error(
                "positive int64 literal `9223372036854775808i64` is outside 0..9223372036854775807; this magnitude is allowed only after unary minus",
            )),
            Some(Token::Int64Number(value)) => Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::int64_literal(value),
            )),
            Some(Token::UInt64Number(value)) => Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint64_literal(value),
            )),
            Some(Token::CharLiteral(value)) => Ok(SyntaxTerm::ProgramExpression(
                ProgramExpression::value(self.character_constant_value(value)?),
            )),
            Some(Token::LParen) => {
                let start = self.position;
                // The unit value `()` and a tuple `(a, b)` or `(a,)`
                // (`design/tuples.md`); `(a)` stays the parenthesized `a`.
                if self.peek() == Some(&Token::RParen) {
                    self.position += 1;
                    return Ok(crate::surface::tuples::constructor(Vec::new()));
                }
                let boundary = std::mem::replace(&mut self.certificate_operand_boundary, false);
                let expression = self.parse_contract_expression();
                self.certificate_operand_boundary = boundary;
                let expression = expression?;
                if self.peek() == Some(&Token::Comma) {
                    self.position = start - 1;
                    let boundary =
                        std::mem::replace(&mut self.certificate_operand_boundary, false);
                    let components =
self.parse_tuple_components(|parser| {
                            let component = parser.parse_contract_expression()?;
                            parser.refuse_struct_member(&component, "a tuple component")?;
                            Ok(component)
                        });
                    self.certificate_operand_boundary = boundary;
                    return Ok(crate::surface::tuples::constructor(components?));
                }
                if self.continues_as_rust_bool_value() {
                    // Rust's `(x > 3)` is a `bool` value: the proposition's
                    // truth value, as in a `-> bool` body.
                    self.position = start;
                    let proposition = self.parse_proposition()?;
                    self.expect(Token::RParen)?;
                    return proposition_bool_value(proposition)
                        .map_err(|message| self.error(message));
                }
                if self.peek() == Some(&Token::DotDot) {
                    self.position += 1;
                    let end = self.parse_contract_expression()?;
                    self.expect(Token::RParen)?;
                    return self.parse_range_fold(expression, end);
                }
                if self.peek() == Some(&Token::Colon) {
                    self.position += 1;
                    let (ty, _) = self.parse_click_type()?;
                    self.expect(Token::RParen)?;
                    return self.integer_type_context(expression, ty);
                }
                self.expect(Token::RParen)?;
                Ok(expression)
            }
            Some(token) => Err(self.error(format!("expected contract expression, got {token}"))),
            None => Err(self.error("expected contract expression, got end of input")),
        }
    }

    fn parse_contract_sequence_literal(&mut self) -> Result<SyntaxTerm, ClickError> {
        let mut frames = vec![Vec::new()];
        self.position += 1;
        loop {
            if self.peek() == Some(&Token::RBracket) {
                self.position += 1;
                let sequence =
                    SyntaxTerm::SequenceLiteral(frames.pop().expect("sequence literal frame"));
                if let Some(parent) = frames.last_mut() {
                    parent.push(sequence);
                    if self.peek() == Some(&Token::Comma) {
                        self.position += 1;
                    }
                    continue;
                }
                return Ok(sequence);
            }

            if self.peek() == Some(&Token::LBracket) {
                self.check_expression_chain_limit(frames.len())?;
                self.position += 1;
                frames.push(Vec::new());
                continue;
            }

            let element = self.parse_contract_expression()?;
            self.refuse_struct_member(&element, "a list element")?;
            let Some(frame) = frames.last_mut() else {
                unreachable!("sequence literal parser always has a frame")
            };
            frame.push(element);
            match self.peek() {
                Some(Token::Comma) => self.position += 1,
                Some(Token::RBracket) => {}
                Some(token) => {
                    return Err(self.error(format!(
                        "expected `,` or `]` after sequence element, got {token}"
                    )));
                }
                None => return Err(self.error("expected `]` after sequence element")),
            }
        }
    }

    fn parse_contract_value_let_expression(&mut self) -> Result<SyntaxTerm, ClickError> {
        if self.peek_next() == Some(&Token::LParen) {
            return self.parse_tuple_let_expression();
        }
        let bool_body = std::mem::take(&mut self.bool_value_context);
        let mut bindings = Vec::new();
        let mut shadowed_lets = Vec::new();
        let names = self.names.scope();
        loop {
            if bindings.len() >= CONTRACT_LET_CHAIN_LIMIT {
                return Err(self.error(format!(
                    "contract value-binding chain exceeds Click's supported depth of {CONTRACT_LET_CHAIN_LIMIT}"
                )));
            }
            let binding = self.parse_contract_let_binding()?;
            let ContractLetBindingKind::Value(value) = binding.kind else {
                return Err(self.error("let ... where is a proposition binding, not an expression"));
            };
            self.names.shadow_outer_value(&binding.name);
            let binding_was_in_scope = !self
                .names
                .insert(NameKind::ContractBinding, binding.name.clone());
            shadowed_lets.push(self.bind_let_operand(
                &binding.name,
                binding.click_type.as_ref(),
                Some(&value),
            ));
            let previous_integer_context = self.integer_literal_context;
            let click_type = binding.click_type;
            self.integer_literal_context |= matches!(click_type, Some(ClickType::Integer));
            bindings.push((
                binding.name,
                click_type,
                value,
                binding_was_in_scope,
                previous_integer_context,
            ));
            if self.peek_ident() != Some("let") {
                break;
            }
        }

        let body = self.parse_branch_value(bool_body);
        self.unbind_let_operands(shadowed_lets);
        self.names.end(names);
        for (name, _, _, binding_was_in_scope, previous_integer_context) in bindings.iter().rev() {
            self.integer_literal_context = *previous_integer_context;
            if !*binding_was_in_scope {
                self.names.remove(NameKind::ContractBinding, name);
            }
        }
        let mut body = body?;
        for (name, click_type, value, _, _) in bindings.into_iter().rev() {
            let mut name = SurfaceBinder::from(name);
            (_, body) = self.close_result_binder([&mut name], body)?;
            body = SyntaxTerm::Let {
                name,
                click_type,
                value: Box::new(value),
                body: Box::new(body),
            };
        }
        Ok(body)
    }

    /// `let (a, b) = t; body`: the match `match t { (a, b) => body }`
    /// (`design/tuples.md`).
    fn parse_tuple_let_expression(&mut self) -> Result<SyntaxTerm, ClickError> {
        let bool_body = std::mem::take(&mut self.bool_value_context);
        self.expect_ident_spelling("let")?;
        let mut bindings = self.parse_tuple_components(|parser| {
            parser.expect_surface_binder("tuple pattern binding")
        })?;
        if self.peek() == Some(&Token::Colon) {
            return Err(self.error(
                "a destructuring `let` takes its type from its value; write the type on the value, \
                 `let t: (A, B) = value;`, and destructure `t`",
            ));
        }
        self.expect(Token::Equal)?;
        let value = self.parse_contract_expression()?;
        self.expect(Token::Semicolon)?;
        let newly_bound = bindings
            .iter()
            .filter_map(|binding| binding.written().map(str::to_owned))
            .filter(|binding| {
                self.names
                    .insert(NameKind::ContractBinding, (*binding).clone())
            })
            .collect::<Vec<_>>();
        let names = self.names.scope();
        for binding in &bindings {
            self.names.shadow_outer_value(binding);
        }
        let body = self.parse_branch_value(bool_body);
        self.names.end(names);
        for binding in newly_bound {
            self.names.remove(NameKind::ContractBinding, &binding);
        }
        let (_, body) = self.close_result_binder(&mut bindings, body?)?;
        Ok(SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(value),
            arms: vec![crate::surface::tuples::arm(bindings, body)],
        })
    }

    /// The value of an `if` branch, `match` arm or `let` body: a `bool`
    /// value when the enclosing expression is one.
    fn parse_branch_value(&mut self, bool_value: bool) -> Result<SyntaxTerm, ClickError> {
        if bool_value {
            self.parse_bool_value()
        } else {
            self.parse_contract_expression()
        }
    }

    /// A value of a `bool` context: a pure function's `-> bool` body, or a
    /// branch of one. A proposition written here is its truth value, so
    /// `x > 0` is `if x > 0 { true } else { false }`; a value written alone
    /// is itself. `if`, `match` and `let` pass the context to their branches.
    fn parse_bool_value(&mut self) -> Result<SyntaxTerm, ClickError> {
        if matches!(self.peek_ident(), Some("if" | "match" | "let"))
            && self.peek_next() != Some(&Token::LParen)
        {
            let start = self.position;
            self.bool_value_context = true;
            let value = self.parse_contract_primary();
            self.bool_value_context = false;
            // `let ... where` is a proposition: read it as one below.
            if !(value.is_err()
                && self
                    .tokens
                    .get(start)
                    .is_some_and(|token| matches!(token, Token::Ident(word) if word == "let")))
            {
                return value;
            }
            self.position = start;
        }
        let proposition = self.parse_proposition()?;
        proposition_bool_value(proposition).map_err(|message| self.error(message))
    }

    /// In a Rust sidecar, whether a parenthesized value continues as a
    /// comparison or connective, which Rust reads as a `bool` value.
    fn continues_as_rust_bool_value(&self) -> bool {
        self.verifies_rust()
            && match self.peek() {
                Some(
                    Token::EqualEqual
                    | Token::BangEqual
                    | Token::LessThan
                    | Token::LessEqual
                    | Token::GreaterThan
                    | Token::GreaterEqual,
                ) => true,
                Some(Token::Ident(word)) => matches!(word.as_str(), "and" | "or" | "implies"),
                _ => false,
            }
    }

    /// Whether the token after a value ends the proposition it stands in.
    fn at_proposition_end(&self) -> bool {
        match self.peek() {
            None => true,
            Some(
                Token::Semicolon
                | Token::RParen
                | Token::RBrace
                | Token::LBrace
                | Token::RBracket
                | Token::Comma
                | Token::FatArrow,
            ) => true,
            Some(Token::Ident(word)) => matches!(
                word.as_str(),
                "and" | "or" | "implies" | "by" | "using" | "else" | "if" | "produces"
            ),
            Some(_) => false,
        }
    }

    fn parse_contract_if_expression(&mut self) -> Result<SyntaxTerm, ClickError> {
        let bool_branches = std::mem::take(&mut self.bool_value_context);
        self.position += 1;
        // These children are boxed in the AST. Box each one as soon as it is
        // parsed so a nested conditional does not retain large enum values in
        // every parser stack frame while parsing its next child.
        let condition = Box::new(self.parse_proposition()?);
        self.expect(Token::LBrace)?;
        let then_branch = Box::new(self.parse_branch_value(bool_branches)?);
        self.expect(Token::RBrace)?;
        if self.peek_ident() != Some("else") {
            return Err(self.error("expected `else` in `if` expression"));
        }
        self.position += 1;
        self.expect(Token::LBrace)?;
        let else_branch = Box::new(self.parse_branch_value(bool_branches)?);
        self.expect(Token::RBrace)?;
        Ok(SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        })
    }

    /// Whether an identifier starts `Name::Variant` or `Name<arguments>::Variant`.
    fn looks_like_algebraic_constructor(&self) -> bool {
        if !matches!(self.peek(), Some(Token::Ident(_))) {
            return false;
        }
        // `program::name` is a program binding, never a datatype's variant.
        if self.peek_ident() == Some("program") {
            return false;
        }
        if self.peek_next() == Some(&Token::ColonColon) {
            return true;
        }
        self.after_type_arguments()
            .is_some_and(|next| self.tokens.get(next) == Some(&Token::ColonColon))
    }

    /// The opening parenthesis of a call, with or without type arguments.
    /// Look ahead without splitting a shift or consuming a comparison.
    fn call_open(&self) -> Option<usize> {
        match self.peek_next()? {
            Token::LParen => Some(self.position + 1),
            Token::LessThan => {
                let open = self.after_type_arguments()?;
                (self.tokens.get(open) == Some(&Token::LParen)
                    && self.matching_parentheses[open].is_some())
                .then_some(open)
            }
            _ => None,
        }
    }

    fn after_type_arguments(&self) -> Option<usize> {
        if self.peek_next() != Some(&Token::LessThan) {
            return None;
        }
        // A type argument list ends before anything that ends the
        // proposition around it, so the scan stops there: an ordinary
        // comparison `x < y` reads only to the end of its own conjunct, not
        // to the end of the file.
        let mut index = self.position + 2;
        let mut nested = 1usize;
        let mut enclosed = 0usize;
        while let Some(token) = self.tokens.get(index) {
            #[cfg(test)]
            CONSTRUCTOR_LOOKAHEAD_TOKENS.with(|count| count.set(count.get() + 1));
            match token {
                Token::LParen | Token::LBracket => enclosed += 1,
                Token::RParen | Token::RBracket if enclosed == 0 => return None,
                Token::RParen | Token::RBracket => enclosed -= 1,
                Token::Semicolon if enclosed == 0 => return None,
                Token::LBrace
                | Token::RBrace
                | Token::FatArrow
                | Token::Equal
                | Token::EqualEqual
                | Token::BangEqual
                | Token::LessEqual
                | Token::GreaterEqual => return None,
                Token::Ident(word)
                    if matches!(
                        word.as_str(),
                        "and" | "or" | "implies" | "by" | "using" | "else" | "if" | "produces"
                    ) =>
                {
                    return None;
                }
                Token::LessThan => nested += 1,
                Token::GreaterThan => {
                    nested -= 1;
                    if nested == 0 {
                        return Some(index + 1);
                    }
                }
                Token::ShiftRight if nested == 1 => return None,
                Token::ShiftRight => {
                    nested -= 2;
                    if nested == 0 {
                        return Some(index + 1);
                    }
                }
                _ => {}
            }
            index += 1;
        }
        None
    }

    fn parse_algebraic_type_application(&mut self) -> Result<AlgebraicTypeApplication, ClickError> {
        let name = self.expect_ident("algebraic datatype name")?;
        if self.peek() == Some(&Token::LessThan) {
            if self.algebraic_type_nesting >= ALGEBRAIC_TYPE_NESTING_LIMIT {
                return Err(self.error(format!(
                    "algebraic datatype nesting exceeds Click's supported depth of {ALGEBRAIC_TYPE_NESTING_LIMIT}"
                )));
            }
            self.algebraic_type_nesting += 1;
            let result = self.parse_algebraic_type_application_arguments(name);
            self.algebraic_type_nesting -= 1;
            return result;
        }
        Ok(AlgebraicTypeApplication {
            rigid: false,
            name,
            arguments: Vec::new(),
        })
    }

    /// `&u8` as a type argument in a Rust sidecar: the pointer type of a
    /// shared reference to a scalar. `&[u8]`, a shared slice, is the
    /// library's `Slice<u8>`. Nothing is consumed otherwise.
    fn take_rust_reference_type_argument(&mut self) -> Option<ClickType> {
        if !self.verifies_rust() || self.peek() != Some(&Token::Amp) {
            return None;
        }
        if self.peek_next() == Some(&Token::LBracket)
            && let Some(Token::Ident(element)) = self.tokens.get(self.position + 2)
            && self.tokens.get(self.position + 3) == Some(&Token::RBracket)
        {
            let element = rust_syntax::rust_scalar_type(element)?;
            let slice = crate::surface::generics::slice_of_element(&ClickType::Program(element))?;
            self.position += 4;
            return Some(ClickType::Program(slice));
        }
        let Some(Token::Ident(pointee)) = self.peek_next() else {
            return None;
        };
        let element = rust_syntax::rust_scalar_type(pointee)?;
        if !matches!(
            element,
            InterfaceType::Int8
                | InterfaceType::UInt8
                | InterfaceType::Int16
                | InterfaceType::UInt16
                | InterfaceType::Int32
                | InterfaceType::UInt32
        ) {
            return None;
        }
        let pointer = element.ptr();
        self.position += 2;
        Some(ClickType::Program(pointer))
    }

    fn parse_algebraic_type_application_arguments(
        &mut self,
        name: String,
    ) -> Result<AlgebraicTypeApplication, ClickError> {
        Ok(AlgebraicTypeApplication {
            rigid: false,
            name,
            arguments: self.parse_type_arguments(true)?,
        })
    }

    fn parse_type_arguments(&mut self, datatype: bool) -> Result<Vec<ClickType>, ClickError> {
        self.position += 1;
        let mut arguments = Vec::new();
        loop {
            // A Rust sidecar writes the library's `Option` of a shared
            // reference to a scalar as Rust does, `Option<&u8>`: the item a
            // slice iterator yields. The value is that reference's pointer.
            let (argument, parsed_c_type) = match self.take_rust_reference_type_argument() {
                Some(reference) => (reference, None),
                None => self.parse_click_type()?,
            };
            if datatype
                && let Some(parsed) = parsed_c_type
                && !algebraic_field_c_type_supported(parsed.interface_type)
            {
                return Err(self.error("algebraic datatype arguments must be value types"));
            }
            arguments.push(argument);
            match self.peek() {
                Some(Token::Comma) => self.position += 1,
                Some(Token::GreaterThan) => {
                    self.position += 1;
                    break;
                }
                Some(Token::ShiftRight) => {
                    self.tokens[self.position] = Token::GreaterThan;
                    break;
                }
                Some(token) => {
                    return Err(self.error(format!(
                        "expected `,` or `>` after datatype argument, got {}",
                        token.describe()
                    )));
                }
                None => return Err(self.error("expected `>` after datatype arguments")),
            }
        }
        Ok(arguments)
    }

    /// Refuses `result` in a state that precedes the return; see
    /// [`program_point_can_name_result`]. Kept out of the recursive parser frame,
    /// like the other helpers here.
    #[inline(never)]
    fn refuse_result_in_program_point_expression(
        &self,
        selector: Option<&ProgramPointSelector>,
        expression: &SyntaxTerm,
    ) -> Result<(), ClickError> {
        let mut names = BTreeSet::new();
        collect_current_contract_expression_variables(expression, &mut names);
        self.refuse_result_in_program_point(selector, names.contains("result"))
    }

    #[inline(never)]
    fn refuse_result_in_program_point_proposition(
        &self,
        selector: &ProgramPointSelector,
        proposition: &SyntaxProposition,
    ) -> Result<(), ClickError> {
        self.refuse_result_in_program_point(Some(selector), proposition_names_result(proposition))
    }

    fn refuse_result_in_program_point(
        &self,
        selector: Option<&ProgramPointSelector>,
        names_result: bool,
    ) -> Result<(), ClickError> {
        if !names_result || program_point_can_name_result(selector) {
            return Ok(());
        }
        let point_form = match selector {
            None => "old(...)".to_string(),
            Some(selector) => format!(
                "at({}, ...)",
                diagnostics::describe_program_point_selector(selector)
            ),
        };
        Err(self.error(format!(
            "`result` cannot be named inside `{point_form}`: that program point precedes the \
             return, where `result` does not exist yet; state the claim about `result` \
             outside that `at` or `old` expression, or at `function.exit`"
        )))
    }

    fn parse_program_point_selector(&mut self) -> Result<ProgramPointSelector, ClickError> {
        if let (Some(Token::Ident(name)), Some(Token::Comma)) = (self.peek(), self.peek_next()) {
            let name = name.clone();
            if let Some(point) = self.resolve_point_alias(&name)? {
                self.position += 1;
                return Ok(ProgramPointSelector::ProgramPoint(point));
            }
            return Err(self.error(format!(
                "unknown program point `{name}`; bind it with `let {name} = <point>;`"
            )));
        }
        Ok(ProgramPointSelector::ProgramPoint(
            self.parse_program_point_ref()?,
        ))
    }

    fn resolve_point_alias(&self, name: &str) -> Result<Option<ProgramPointRef>, ClickError> {
        if let Some(point) = self.names.point_aliases.get(name) {
            return Ok(Some(point.clone()));
        }
        if self.names.ended_point_aliases.contains(name) {
            let in_scope = self
                .names
                .point_aliases
                .keys()
                .map(|name| format!("`{name}`"))
                .collect::<Vec<_>>();
            let listed = if in_scope.is_empty() {
                "no point names are in scope here".to_string()
            } else {
                format!("point names in scope: {}", in_scope.join(", "))
            };
            return Err(self.error(format!(
                "unknown point name `{name}`: its `let {name} = ...;` block has ended; {listed}"
            )));
        }
        Ok(None)
    }

    fn parse_program_point_ref(&mut self) -> Result<ProgramPointRef, ClickError> {
        let region = self.parse_code_region_ref()?;
        self.parse_program_point_after_region(region)
    }

    fn parse_execution_point(&mut self) -> Result<ExecutionPoint, ClickError> {
        // Bare `loop` in this spelling means the active iteration.
        if self.peek_ident() == Some("loop")
            && self.peek_next() == Some(&Token::Dot)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Ident(name)) if name == "back_edge")
        {
            self.position += 3;
            return Ok(ExecutionPoint::BackEdge(None));
        }
        let alias = match (self.peek(), self.peek_next()) {
            (Some(Token::Ident(name)), Some(Token::RParen)) => self.resolve_point_alias(name)?,
            _ => None,
        };
        let point = if let Some(point) = alias {
            self.position += 1;
            point
        } else {
            let region = self.parse_code_region_ref()?;
            if let CodeRegionRef::Loop(index) = &region
                && self.peek() == Some(&Token::Dot)
                && matches!(self.peek_next(), Some(Token::Ident(name)) if name == "back_edge")
            {
                self.position += 2;
                return Ok(ExecutionPoint::BackEdge(Some(*index)));
            }
            if self.peek() == Some(&Token::RParen) {
                return Err(self.error("`step_until` requires an explicit program point, such as `loop(0).entry` or `function.exit`"));
            }
            self.parse_program_point_after_region(region)?
        };
        if point.kind != ProgramPointKind::Entry
            && !(point.region == CodeRegionRef::Function && point.kind == ProgramPointKind::Exit)
        {
            return Err(self.error(
                "`step_until` supports entry points, `function.exit`, and loop back edges",
            ));
        }
        Ok(ExecutionPoint::ProgramPoint(point))
    }

    fn parse_program_point_after_region(
        &mut self,
        region: CodeRegionRef,
    ) -> Result<ProgramPointRef, ClickError> {
        self.expect(Token::Dot)?;
        let kind = match self.expect_ident("program point kind")?.as_str() {
            "entry" => ProgramPointKind::Entry,
            "exit" => ProgramPointKind::Exit,
            "effect" => ProgramPointKind::Effect,
            "head" if matches!(region, CodeRegionRef::Loop(_) | CodeRegionRef::Label(_)) => {
                ProgramPointKind::Head
            }
            kind => {
                return Err(self.error(format!(
                    "expected program point kind `entry` or `exit`, got `{kind}`"
                )));
            }
        };
        Ok(ProgramPointRef { region, kind })
    }

    fn parse_range_fold(
        &mut self,
        start: SyntaxTerm,
        end: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        self.expect(Token::Dot)?;
        let method = self.expect_ident("range method")?;
        if method != "fold" {
            return Err(self.error(format!(
                "unsupported range method `{method}`; expected `fold`"
            )));
        }

        self.expect(Token::LParen)?;
        let initial = self.parse_contract_expression()?;
        self.expect(Token::Comma)?;
        // The untyped two-name spelling is contextual lambda sugar.
        // A typed literal or any other expression is an ordinary step value.
        let untyped_binder = self.peek() == Some(&Token::Pipe)
            && matches!(self.peek_next(), Some(Token::Ident(_)))
            && self.tokens.get(self.position + 2) == Some(&Token::Comma);
        if !untyped_binder {
            let step = self.parse_contract_expression()?;
            self.expect(Token::RParen)?;
            return Ok(lambdas::range_fold(start, end, initial, step));
        }
        self.expect(Token::Pipe)?;
        let mut accumulator = self.expect_surface_binder("fold accumulator name")?;
        self.expect(Token::Comma)?;
        let mut item = self.expect_surface_binder("fold item name")?;
        self.expect(Token::Pipe)?;
        let binder_scope = self.loop_proof_value_names.clone();
        let names = self.names.scope();
        self.names.shadow_outer_value(&accumulator);
        self.names.shadow_outer_value(&item);
        if let Some(name) = accumulator.written() {
            self.loop_proof_value_names = self.loop_proof_value_names.with_value(name.to_owned());
        }
        if let Some(name) = item.written() {
            self.loop_proof_value_names = self.loop_proof_value_names.with_value(name.to_owned());
        }
        let body = if self.peek() == Some(&Token::LBrace) {
            self.position += 1;
            let body = self.parse_contract_expression()?;
            self.expect(Token::RBrace)?;
            body
        } else {
            self.parse_contract_expression()?
        };
        self.expect(Token::RParen)?;

        self.names.end(names);
        self.loop_proof_value_names = binder_scope;
        let (_, body) = self.close_result_binder([&mut accumulator, &mut item], body)?;
        Ok(SyntaxTerm::RangeFold {
            start: Box::new(start),
            end: Box::new(end),
            initial: Box::new(initial),
            accumulator,
            item,
            body: Box::new(body),
        })
    }

    fn parse_ensure_unary(&mut self) -> Result<CExpression, ClickError> {
        self.parse_ensure_unary_at_depth(0)
    }

    fn parse_ensure_unary_at_depth(&mut self, depth: usize) -> Result<CExpression, ClickError> {
        if self.peek() == Some(&Token::Minus) {
            self.check_unary_nesting_limit(depth)?;
            if let Some((literal, end)) = self.negated_rust_literal() {
                self.position = end;
                return literal
                    .program_expression(true)
                    .map_err(|message| self.error(message));
            }
            if self.peek_next() == Some(&Token::Int64MinimumMagnitude) {
                self.position += 2;
                return Ok(CExpression::Int64Literal(i64::MIN, LongRank::Long));
            }
            if let Some(value) = self.peek_next().and_then(negatable_int32_magnitude) {
                self.position += 2;
                return Ok(CExpression::Int32Literal(0u32.wrapping_sub(value)));
            }
            self.position += 1;
            return Ok(CExpression::Subtract(
                Box::new(CExpression::Int32Literal(0)),
                Box::new(self.parse_ensure_unary_at_depth(depth + 1)?),
            ));
        }
        if self.peek() == Some(&Token::Tilde) {
            self.check_unary_nesting_limit(depth)?;
            self.position += 1;
            return Ok(CExpression::BitwiseNot(Box::new(
                self.parse_ensure_unary_at_depth(depth + 1)?,
            )));
        }
        if self.peek() == Some(&Token::Amp) && self.at_reference_parameter_address() {
            let Some(Token::Ident(name)) = self.peek_next() else {
                unreachable!()
            };
            let carrier = self.reference_binding_carrier(name);
            self.position += 2;
            return Ok(CExpression::Variable(carrier));
        }
        if self.peek() == Some(&Token::Amp) {
            self.check_unary_nesting_limit(depth)?;
            self.position += 1;
            let place = self.parse_ensure_unary_at_depth(depth + 1)?;
            let mut names = BTreeSet::new();
            mentioned_names(&place, &mut names);
            self.addressed_names.extend(names);
            return Ok(CExpression::AddressOf(Box::new(place)));
        }

        self.parse_ensure_postfix()
    }

    fn parse_ensure_postfix(&mut self) -> Result<CExpression, ClickError> {
        let mut expression = self.parse_ensure_primary()?;
        let mut postfixes = 0;
        loop {
            if !matches!(
                self.peek(),
                Some(Token::LBracket | Token::Arrow | Token::Dot)
            ) {
                return Ok(expression);
            }
            self.check_expression_chain_limit(postfixes)?;
            postfixes += 1;
            match self.peek() {
                Some(Token::LBracket) => {
                    self.position += 1;
                    let index = self.parse_ensure_expression()?;
                    self.expect(Token::RBracket)?;
                    expression = CExpression::Index(Box::new(expression), Box::new(index), None);
                }
                Some(Token::Arrow | Token::Dot) => {
                    self.position += 1;
                    let field_name = self.expect_field_name()?;
                    let base = expression;
                    expression = self
                        .resolve_c_field_load(base.clone(), &field_name)?
                        .unwrap_or_else(|| CExpression::Load(Box::new(base), None));
                }
                _ => unreachable!("postfix expression token checked above"),
            }
        }
    }

    fn parse_ensure_primary(&mut self) -> Result<CExpression, ClickError> {
        match self.next() {
            Some(Token::Ident(name)) if name == "by" => {
                Err(self.error("expected result expression, got `by`"))
            }
            Some(Token::Ident(name)) if self.is_reference_binding(&name) => {
                let carrier = self.reference_binding_carrier(&name);
                let is_struct = self.named_struct(carrier.source_name()).is_some();
                let carrier = CExpression::Variable(carrier);
                Ok(if is_struct {
                    carrier
                } else {
                    CExpression::Index(
                        Box::new(carrier),
                        Box::new(CExpression::Int32Literal(0)),
                        None,
                    )
                })
            }
            Some(Token::Ident(name)) => {
                self.refuse_unknown_loop_value(&name)?;
                Ok(CExpression::Variable(name.into()))
            }
            Some(Token::RustInteger(literal)) => literal.program_expression(false).map_err(|message| self.error(message)),
            Some(Token::Number(value)) => Ok(CExpression::Int32Literal(value)),
            Some(Token::UInt8Number(value)) => Ok(CExpression::UInt8Literal(value)),
            Some(Token::UInt32Number(value)) => Ok(CExpression::UInt32Literal(value)),
            Some(Token::Int64MinimumMagnitude) => Err(self.error(
                "positive int64 literal `9223372036854775808i64` is outside 0..9223372036854775807; this magnitude is allowed only after unary minus",
            )),
            Some(Token::Int64Number(value)) => Ok(CExpression::Int64Literal(value, LongRank::Long)),
            Some(Token::UInt64Number(value)) => Ok(CExpression::UInt64Literal(value, LongRank::Long)),
            Some(Token::CharLiteral(value)) => Ok(
                match self.character_constant_value(value)? {
                    ProgramValue::Int32(literal_word) if let Some(bits) = literal_word.operand_view().written_word32_bits() => CExpression::Int32Literal(constant_u32(bits)),
                    _ => CExpression::UInt8Literal(value),
                },
            ),
            Some(Token::LParen) => {
                self.position -= 1;
                if self.peek_next() == Some(&Token::Ident("void".to_string()))
                    && self.tokens.get(self.position + 2) == Some(&Token::Star)
                    && self.tokens.get(self.position + 3) == Some(&Token::RParen)
                {
                    self.position += 4;
                    let operand = self.parse_ensure_unary()?;
                    crate::surface::validation::validate_void_pointer_cast_source(
                        &operand.to_kernel_expression(), &self.names.program_parameter_types, "contract expression"
                    )?;
                    return Ok(CExpression::Cast {
                        expression: Box::new(operand),
                        interface_type: InterfaceType::Void.ptr(),
                        struct_size: None,
                        pointee_volatile: false,
                        pointee_constant: false,
                        explicit_qualification: false,
                    });
                }
                if let Some(cast) = self.peek_struct_pointer_cast() {
                    self.consume_struct_pointer_cast(&cast)?;
                    let operand = self.parse_ensure_unary()?;
                    self.record_parameter_struct_cast(
                        &operand.to_kernel_expression(), &cast.struct_name,
                    )?;
                    let struct_size = self.converted_struct_size(
                        &operand.to_kernel_expression(),
                        &cast.struct_name,
                    );
                    return Ok(CExpression::Cast {
                        expression: Box::new(operand),
                        interface_type: InterfaceType::struct_type(&cast.struct_name).ptr(),
                        struct_size,
                        pointee_volatile: false,
                        pointee_constant: cast.pointee_constant,
                        explicit_qualification: false,
                    });
                }
                self.position += 1;
                let expression = self.parse_ensure_expression()?;
                self.expect(Token::RParen)?;
                Ok(expression)
            }
            Some(token) => Err(self.error(format!("expected result expression, got {token}"))),
            None => Err(self.error("expected result expression, got end of input")),
        }
    }

    fn check_expression_chain_limit(&self, operands: usize) -> Result<(), ClickError> {
        if operands >= EXPRESSION_CHAIN_LIMIT {
            Err(self.error(format!(
                "expression operator nesting exceeds Click's supported depth of {EXPRESSION_CHAIN_LIMIT}"
            )))
        } else {
            Ok(())
        }
    }

    fn check_unary_nesting_limit(&self, depth: usize) -> Result<(), ClickError> {
        if depth >= UNARY_NESTING_LIMIT {
            Err(self.error(format!(
                "expression unary nesting exceeds Click's supported depth of {UNARY_NESTING_LIMIT}"
            )))
        } else {
            Ok(())
        }
    }

    /// The Click declaration a written name refers to: a selectively
    /// imported name reads as its library declaration here, and only here,
    /// since only a reference reads the import. A C function, a binder or a
    /// declaration of the same spelling keeps its own meaning.
    fn expect_reference_name(&mut self, expected: &str) -> Result<String, ClickError> {
        let at = self.error_context();
        let name = self.expect_ident(expected)?;
        let Some(position) = at.clone() else {
            return Ok(name);
        };
        self.symbols
            .reference(name, &position)
            .map_err(|refusal| self.error_at(at, refusal))
    }

    /// A C or C++ declaration name as written. A library path such as
    /// `list::append` is joined before parsing into the library declaration
    /// it names; a C++ namespace member of that spelling reads it back.
    fn expect_c_declaration_ident(&mut self, expected: &str) -> Result<String, ClickError> {
        let written = self
            .here()
            .and_then(|position| self.symbols.written_path(&position))
            .map(str::to_string);
        let name = self.expect_ident(expected)?;
        Ok(written.unwrap_or(name))
    }

    fn starts_shadowed(&self) -> bool {
        self.peek_ident() == Some("shadowed")
            && self.peek_next() == Some(&Token::LParen)
            && matches!(self.tokens.get(self.position + 2), Some(Token::Number(_)))
            && self.tokens.get(self.position + 3) == Some(&Token::Comma)
            && !self.names.is_bound("shadowed")
            && self.specification_binding_kind("shadowed").is_none()
    }

    fn parse_shadowed(&mut self) -> Result<(u32, String), ClickError> {
        self.position += 2;
        let Some(Token::Number(depth)) = self.peek().cloned() else {
            return Err(self.error(
                "`shadowed(k, name)` takes a positive integer literal `k`: how many bindings of `name` back",
            ));
        };
        if depth == 0 {
            return Err(
                self.error("`shadowed(0, name)` is `name` itself; `k` counts bindings back from 1")
            );
        }
        self.position += 1;
        self.expect(Token::Comma)?;
        let owner = self.expect_ident("resource instance name")?;
        self.expect(Token::RParen)?;
        if self.at_depth > 0 {
            return Err(self.error(
                "`shadowed(k, name)` reads the current proof scope, so it is not written inside `at(point, ..)`",
            ));
        }
        if !self
            .names
            .resource_bindings
            .get(&owner)
            .is_some_and(|(identity, _)| identity.instance().is_some())
        {
            return Err(self.unknown_instance(&owner, "resource instance"));
        }
        Ok((depth, owner))
    }

    fn parse_shadowed_term(&mut self) -> Result<SyntaxTerm, ClickError> {
        let (depth, owner) = self.parse_shadowed()?;
        if self.peek() != Some(&Token::Dot) {
            return Ok(SyntaxTerm::Resource(Box::new(ResourceSubject::Shadowed {
                depth,
                name: owner,
            })));
        }
        let (identity, resource_name) = self.names.resource_bindings[&owner].clone();
        self.position += 1;
        let field = self.expect_ident("resource field name")?;
        Ok(SyntaxTerm::ResourceField(ResourceFieldAccess {
            owner,
            resource_name,
            identity: identity
                .instance()
                .ok_or_else(|| self.error("a mutex authority has no fields"))?
                .into(),
            children: vec![],
            field,
            field_index: 0,
            click_type: None,
            point_scope: crate::surface::PointScope::Shadowed(depth),
        }))
    }

    fn expect_ident(&mut self, expected: &str) -> Result<String, ClickError> {
        let at = self.error_context();
        match self.next() {
            Some(Token::Ident(name)) => Ok(name),
            Some(token) => {
                Err(self.error_at(at, format!("expected {expected}, got {}", token.describe())))
            }
            None => Err(self.error_at(at, format!("expected {expected}, got end of input"))),
        }
    }

    fn expect_ident_spelling(&mut self, expected: &str) -> Result<(), ClickError> {
        let at = self.error_context();
        match self.next() {
            Some(Token::Ident(name)) if name == expected => Ok(()),
            Some(token) => Err(self.error_at(
                at,
                format!("expected `{expected}`, got {}", token.describe()),
            )),
            None => Err(self.error_at(at, format!("expected `{expected}`, got end of input"))),
        }
    }

    /// A receiver's modeled resource, or the distinguished resource slot in
    /// the contract of a pack or unpack call.
    fn object_resource_selector(&self) -> Option<(Option<&str>, usize)> {
        if self.peek_ident() != Some(object_model::OBJECT_RESOURCE)
            || self.peek_next() != Some(&Token::LParen)
        {
            return None;
        }
        match (
            self.tokens.get(self.position + 2),
            self.tokens.get(self.position + 3),
        ) {
            (Some(Token::RParen), _) => Some((None, 3)),
            (Some(Token::Ident(receiver)), Some(Token::RParen)) => Some((Some(receiver), 4)),
            _ => None,
        }
    }

    fn object_resource_field_selector(&self) -> Option<(Option<&str>, usize)> {
        self.object_resource_selector()
            .filter(|(_, width)| self.tokens.get(self.position + width) == Some(&Token::Dot))
    }

    fn expect_resource_binder(&mut self, expected: &str) -> Result<String, ClickError> {
        if let Some((receiver, width)) = self.object_resource_selector() {
            let spelling = object_model::object_resource_spelling(receiver);
            self.position += width;
            Ok(spelling)
        } else {
            self.expect_ident(expected)
        }
    }

    fn expect_surface_binder(&mut self, expected: &str) -> Result<SurfaceBinder, ClickError> {
        self.expect_ident(expected).map(Into::into)
    }

    fn expect_number(&mut self, expected: &str) -> Result<u32, ClickError> {
        let at = self.error_context();
        match self.next() {
            Some(Token::RustInteger(literal)) => {
                literal
                    .program_expression(false)
                    .map_err(|message| self.error_at(at.clone(), message))?;
                literal
                    .digits
                    .parse::<u32>()
                    .map_err(|_| self.error_at(at, format!("expected {expected} to fit in uint32")))
            }
            Some(Token::Number(value)) => Ok(value),
            Some(token) => {
                Err(self.error_at(at, format!("expected {expected}, got {}", token.describe())))
            }
            None => Err(self.error_at(at, format!("expected {expected}, got end of input"))),
        }
    }

    fn expect_u64(&mut self, expected: &str) -> Result<u64, ClickError> {
        let at = self.error_context();
        match self.next() {
            Some(Token::Number(value)) => Ok(u64::from(value)),
            Some(Token::UnsuffixedUInt64(value) | Token::UInt64Number(value)) => Ok(value),
            Some(Token::UnsuffixedInt64(value) | Token::Int64Number(value)) => u64::try_from(value)
                .map_err(|_| self.error_at(at, format!("expected nonnegative {expected}"))),
            Some(Token::RustInteger(literal)) => {
                literal
                    .program_expression(false)
                    .map_err(|message| self.error_at(at.clone(), message))?;
                literal
                    .digits
                    .parse::<u64>()
                    .map_err(|_| self.error_at(at, format!("expected {expected} to fit in uint64")))
            }
            Some(token) => {
                Err(self.error_at(at, format!("expected {expected}, got {}", token.describe())))
            }
            None => Err(self.error_at(at, format!("expected {expected}, got end of input"))),
        }
    }

    fn expect_index(&mut self, expected: &str) -> Result<usize, ClickError> {
        usize::try_from(self.expect_number(expected)?)
            .map_err(|_| self.error(format!("{expected} does not fit in usize")))
    }

    fn expect_string(&mut self, expected: &str) -> Result<String, ClickError> {
        let at = self.error_context();
        match self.next() {
            Some(Token::String(value)) => Ok(value),
            Some(token) => {
                Err(self.error_at(at, format!("expected {expected}, got {}", token.describe())))
            }
            None => Err(self.error_at(at, format!("expected {expected}, got end of input"))),
        }
    }

    fn expect(&mut self, expected: Token) -> Result<(), ClickError> {
        let at = self.error_context();
        match self.next() {
            Some(token) if token == expected => Ok(()),
            Some(token) => Err(self.error_at(
                at,
                format!("expected {}, got {}", expected.describe(), token.describe()),
            )),
            None => Err(self.error_at(
                at,
                format!("expected {}, got end of input", expected.describe()),
            )),
        }
    }

    fn next(&mut self) -> Option<Token> {
        let token = self.tokens.get(self.position).cloned()?;
        crate::instrumentation::record_deterministic_work(1);
        self.position += 1;
        Some(token)
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.position)
    }

    fn peek_next(&self) -> Option<&Token> {
        self.tokens.get(self.position + 1)
    }

    fn peek_ident(&self) -> Option<&str> {
        match self.peek() {
            Some(Token::Ident(name)) => Some(name),
            _ => None,
        }
    }

    fn looks_like_resource_count(&self) -> bool {
        if !matches!(self.tokens.get(self.position + 2), Some(Token::Ident(_)))
            || self.tokens.get(self.position + 3) != Some(&Token::LParen)
        {
            return false;
        }
        let mut depth = 0usize;
        for index in (self.position + 3)..self.tokens.len() {
            match self.tokens.get(index) {
                Some(Token::LParen) => depth += 1,
                Some(Token::RParen) => {
                    depth -= 1;
                    if depth == 0 {
                        return self.tokens.get(index + 1) == Some(&Token::RParen);
                    }
                }
                _ => {}
            }
        }
        false
    }

    fn looks_like_range_proposition_method(&self) -> bool {
        let Some(close) = self
            .matching_parentheses
            .get(self.position)
            .cloned()
            .flatten()
        else {
            return false;
        };
        self.tokens.get(close + 1) == Some(&Token::Dot)
            && matches!(
                self.tokens.get(close + 2),
                Some(Token::Ident(method)) if matches!(method.as_str(), "all" | "any")
            )
    }

    fn starts_float_pointer_cast_at(&self, index: usize) -> bool {
        self.tokens.get(index) == Some(&Token::LParen)
            && matches!(self.tokens.get(index + 1), Some(Token::Ident(name)) if matches!(name.as_str(), "float" | "double"))
            && self.tokens.get(index + 2) == Some(&Token::Star)
            && self.tokens.get(index + 3) == Some(&Token::RParen)
    }

    fn starts_contract_scalar_cast(&self) -> bool {
        if self.peek() != Some(&Token::LParen) {
            return false;
        }
        let mut index = self.position + 1;
        while matches!(self.tokens.get(index), Some(Token::Ident(name)) if matches!(name.as_str(), "const" | "volatile"))
        {
            index += 1;
        }
        match self.tokens.get(index) {
            Some(Token::Ident(name)) if matches!(name.as_str(), "struct" | "union") => {
                matches!(self.tokens.get(index + 1), Some(Token::Ident(_)))
                    && matches!(self.tokens.get(index + 2), Some(Token::Star))
            }
            Some(Token::Ident(name)) if matches!(name.as_str(), "void" | "float" | "double") => {
                self.tokens.get(index + 1) == Some(&Token::Star)
                    || (index == self.position + 1
                        && matches!(name.as_str(), "float" | "double")
                        && self.tokens.get(index + 1) == Some(&Token::RParen))
            }
            Some(Token::Ident(name)) => matches!(
                name.as_str(),
                "int8"
                    | "uint8"
                    | "int16"
                    | "uint16"
                    | "uint32"
                    | "int32"
                    | "uint64"
                    | "int64"
                    | "int128"
                    | "uint128"
            ),
            _ => false,
        }
    }

    fn parenthesized_atom_continues_as_contract_expression(&self) -> bool {
        if self.starts_contract_scalar_cast() {
            return true;
        }
        let Some(close) = self
            .matching_parentheses
            .get(self.position)
            .cloned()
            .flatten()
        else {
            return false;
        };
        let next = self.tokens.get(close + 1);
        matches!(next, Some(Token::LParen))
            || next.is_some_and(Token::continues_expression)
            || self.starts_cast_at(close + 1)
    }

    /// Whether `as` at `index` begins a cast: `as` and a numeric type name,
    /// or `as (` with a pointer type, so `(a + b) as uint32 == c` reads its
    /// parentheses as an expression.
    fn starts_cast_at(&self, index: usize) -> bool {
        if !matches!(self.tokens.get(index), Some(Token::Ident(name)) if name == "as") {
            return false;
        }
        if self.starts_float_pointer_cast_at(index + 1) {
            return true;
        }
        match self.tokens.get(index + 1) {
            Some(Token::Ident(name)) => {
                rust_syntax::click_numeric_cast_type(name).is_some()
                    || name == UNTYPED_POINTER_TYPE
                    || (self.verifies_rust() && rust_syntax::rust_scalar_type(name).is_some())
            }
            Some(Token::LParen) => matches!(
                self.tokens.get(index + 2),
                Some(Token::Ident(name)) if matches!(name.as_str(), "void" | "struct" | "union" | "const" | "volatile")
                    || rust_syntax::click_numeric_cast_type(name).is_some()
            ),
            // A Rust raw pointer type, `p as *mut u32`.
            Some(Token::Star) => {
                self.verifies_rust()
                    && matches!(self.tokens.get(index + 2), Some(Token::Ident(word)) if matches!(word.as_str(), "mut" | "const"))
            }
            _ => false,
        }
    }

    /// The source position of the next unconsumed token, or of the last
    /// token when every token has been consumed.
    fn here(&self) -> Option<SourcePosition> {
        self.positions
            .get(self.position)
            .or_else(|| self.positions.last())
            .cloned()
    }

    /// Captures the position of the next unconsumed token so an error can
    /// still point at it after the token is consumed.
    fn error_context(&self) -> Option<SourcePosition> {
        self.here()
    }

    /// A `;` after a closing brace ends nothing: it is accepted there and
    /// never required.
    fn skip_redundant_semicolon(&mut self) {
        if self.peek() == Some(&Token::Semicolon) {
            self.position += 1;
        }
    }

    fn error_at(&self, at: Option<SourcePosition>, message: impl Into<String>) -> ClickError {
        match at {
            Some(position) => ClickError::new(format!("{position}: {}", message.into()))
                .with_kind(ClickErrorKind::Syntax),
            None => ClickError::new(message).with_kind(ClickErrorKind::Syntax),
        }
    }

    /// The value of a sidecar character constant, as C gives it (C11
    /// 6.4.4.4p10): the `int` value of a plain `char` holding the byte. A
    /// byte below 0x80 means the same under every target and stays an
    /// unsigned byte; a higher byte needs the target's plain `char`.
    fn character_constant_value(&self, byte: u8) -> Result<ProgramValue, ClickError> {
        if byte < 0x80 {
            return Ok(crate::kernel::uint8(u32::from(byte)));
        }
        match self.plain_char {
            Some(syntax::PlainChar::Unsigned) => {
                Ok(crate::kernel::uint8(u32::from(byte)))
            }
            Some(plain @ syntax::PlainChar::Signed) => Ok(crate::kernel::int32(plain.character_value(byte) as i32 as u32,)),
            None => Err(self.error(format!(
                "character constant `'{}'` has a target-dependent value, and no C target is selected here",
                (byte as char).escape_default()
            ))),
        }
    }

    fn error(&self, message: impl Into<String>) -> ClickError {
        self.error_at(self.here(), message)
    }
}

/// How a diagnostic names one `loop` clause. A loop has no signature, so its
/// own label is the only name it can carry at parse time.
fn loop_clause_description(label: Option<&str>) -> String {
    match label {
        Some(label) => format!("the loop `{label}`"),
        None => "the loop".to_string(),
    }
}

fn expand_aggregate_resource_clause(resource: ResourceClause) -> Vec<ResourceClause> {
    match resource {
        ResourceClause::MemoryAggregate { access, segments } => segments
            .into_iter()
            .map(|segment| match access {
                ResourceAccessMode::Own => ResourceClause::OwnMemory(segment),
                ResourceAccessMode::View => ResourceClause::ViewMemory(segment),
            })
            .collect(),
        ResourceClause::Quantified { quantity, resource } => {
            expand_aggregate_resource_clause(*resource)
                .into_iter()
                .map(|resource| ResourceClause::Quantified {
                    quantity: quantity.clone(),
                    resource: Box::new(resource),
                })
                .collect()
        }
        resource => vec![resource],
    }
}

fn expand_aggregate_requirement(requirement: Requirement) -> Vec<Requirement> {
    match requirement {
        Requirement::Resource(resource) => expand_aggregate_resource_clause(resource)
            .into_iter()
            .map(Requirement::Resource)
            .collect(),
        requirement => vec![requirement],
    }
}

fn expand_aggregate_ensure_clause(clause: EnsureClause) -> Vec<EnsureClause> {
    let EnsureClause {
        refinement,
        proof_bindings,
        proof_goal,
        name,
        ensure,
        proof,
        borrowed,
        view_source,
        condition,
    } = clause;
    match ensure {
        Ensure::Resource(resource) => expand_aggregate_resource_clause(resource)
            .into_iter()
            .map(|resource| EnsureClause {
                refinement: refinement.clone(),
                proof_bindings: proof_bindings.clone(),
                proof_goal: proof_goal.clone(),
                name: name.clone(),
                ensure: Ensure::Resource(resource),
                proof: proof.clone(),
                borrowed,
                view_source,
                condition: condition.clone(),
            })
            .collect(),
        ensure => vec![EnsureClause {
            refinement,
            proof_bindings,
            proof_goal,
            name,
            ensure,
            proof,
            borrowed,
            view_source,
            condition,
        }],
    }
}

/// Names the object a contract segment's base refers to.
///
/// A segment may spell its base directly (`object.field`) or by address
/// (`&object.field`); both name the same object, so field resolution has to
/// see through the address-of. Anything else is not a named place.
/// The magnitude of a literal that a leading `-` turns into an `int32`.
///
/// `int32` reaches one further below zero than above it, so the magnitude
/// 2^31 is negatable even though the positive spelling of it is not an
/// `int32`. The tokenizer therefore hands that one over as a wider literal
/// and it narrows here, where the minus sign is in hand.
fn negatable_int32_magnitude(token: &Token) -> Option<u32> {
    match token {
        Token::Number(value) if *value <= i32::MAX as u32 => Some(*value),
        Token::Int64Number(value) | Token::UnsuffixedInt64(value)
            if *value == i32::MAX as i64 + 1 =>
        {
            Some(i32::MAX as u32 + 1)
        }
        _ => None,
    }
}

fn named_place_base(expression: &ProgramExpression) -> Option<&crate::kernel::BindingName> {
    match expression {
        ProgramExpression::Variable(name) => Some(name),
        ProgramExpression::AddressOf(inner) => match inner.as_ref() {
            ProgramExpression::Variable(name) => Some(name),
            _ => None,
        },
        _ => None,
    }
}

/// A flattened index counts cells instead of rows. Make that projection
/// explicit so the expression and the source declaration keep their types.
pub(in crate::surface) fn flattened_array_base(
    base: ProgramExpression,
    array_type: ProgramType,
) -> ProgramExpression {
    let row = array_type
        .array_element_type()
        .or_else(|| array_type.pointee());
    match row.and_then(ProgramType::array_leaf_type) {
        Some(cell) => crate::kernel::program_expression::array_data(base, cell),
        None => base,
    }
}

pub(in crate::surface) fn flatten_array_indices(
    indexes: Vec<ProgramExpression>,
    strides: &[u32],
) -> ProgramExpression {
    assert!(
        indexes.len() <= strides.len(),
        "more subscripts than dimensions"
    );
    let mut terms = Vec::with_capacity(indexes.len());
    for (expression, &stride) in indexes.into_iter().zip(strides) {
        terms.push(if stride == 1 {
            expression
        } else {
            ProgramExpression::Multiply(
                Box::new(expression),
                Box::new(crate::kernel::program_expression::stride_literal(stride)),
            )
        });
    }
    let mut terms = terms.into_iter();
    let mut offset = terms
        .next()
        .expect("a multidimensional access has at least one index");
    for term in terms {
        offset = ProgramExpression::Add(Box::new(offset), Box::new(term));
    }
    offset
}

/// A scalar member load whose place is narrowed to the member, for a
/// contract's `&p->f`: the address keeps the member's bounds as the C
/// frontend's member address does. The specification lowers the address as
/// one C fragment, so the kernel evaluates the narrowing.
fn contract_member_lvalue(load: &ProgramExpression) -> ProgramExpression {
    let mut load = load.clone();
    if let ProgramExpression::TypedLoad {
        pointer,
        value_type,
        ..
    } = &mut load
    {
        let width = value_type.byte_width();
        if width != 0 {
            let member = std::mem::replace(
                pointer.as_mut(),
                ProgramExpression::Variable((String::new()).into()),
            );
            **pointer = ProgramExpression::Subobject {
                pointer: Box::new(member),
                width,
            };
        }
    }
    load
}

fn lowered_field_expression(
    pointer: ProgramExpression,
    field: &ResolvedField,
) -> ProgramExpression {
    if matches!(
        field.interface_type,
        InterfaceType::Struct(_) | InterfaceType::Union(_)
    ) {
        pointer
    } else {
        ProgramExpression::TypedLoad {
            pointer: Box::new(pointer),
            value_type: field.interface_type.to_kernel_type(),
            volatile: false,
            pointee_constant: field.pointee_constant,
            access_class: None,
            source: Default::default(),
        }
    }
}

fn field_has_direct_memory_place(field: &ResolvedField) -> bool {
    if field.interface_type.without_array_bounds().is_aggregate() {
        return false;
    }
    matches!(
        field.interface_type,
        InterfaceType::Int8
            | InterfaceType::Int16
            | InterfaceType::Int32
            | InterfaceType::Char(_)
            | InterfaceType::UInt8
            | InterfaceType::UInt16
            | InterfaceType::UInt32
            | InterfaceType::Int64(_)
            | InterfaceType::UInt64(_)
            | InterfaceType::Array(..)
    )
}

/// The written subscripts of a multidimensional array place, with the
/// array's dimensions, as a clause's `a[i][j]` keeps them: a row written
/// before a range, `a[i][0..n]`, has fewer subscripts than dimensions. A
/// one-dimensional subscript stays a plain index.
fn shaped_index_surface(
    base: SyntaxTerm,
    indexes: Vec<SyntaxTerm>,
    array_type: ProgramType,
    lowered_base: &ProgramExpression,
    offset: &ProgramExpression,
) -> SyntaxTerm {
    if !array_type
        .array_element_type()
        .or_else(|| array_type.pointee())
        .is_some_and(|row| row.array_length().is_some())
    {
        return indexes.into_iter().fold(base, |base, index| {
            SyntaxTerm::Index(Box::new(base), Box::new(index))
        });
    }
    SyntaxTerm::ArrayIndex {
        base: Box::new(base),
        indexes,
        array_type,
        lowered: ProgramExpression::Index(Box::new(lowered_base.clone()), Box::new(offset.clone())),
    }
}

fn scalar_array_field_element(field: &ResolvedField) -> Option<(u32, ProgramType)> {
    if field.interface_type.base_type().struct_name().is_some()
        || field.interface_type.base_type().union_name().is_some()
        || field.indexed_type().is_none()
    {
        return None;
    }
    let element = field.interface_type.array_leaf_type()?.to_kernel_type();
    Some((element.byte_width(), element))
}

fn validate_parenthesis_nesting(
    tokens: &[Token],
    positions: &[SourcePosition],
) -> Result<Vec<Option<usize>>, ClickError> {
    let mut openings = Vec::new();
    let mut matching = vec![None; tokens.len()];
    let mut structural_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut quantifier_depth = 0usize;
    let mut proof_depth = 0usize;
    let mut pending_quantifier = false;
    let mut pending_proof_blocks = 0usize;
    let mut brace_kinds = Vec::new();
    for (index, token) in tokens.iter().enumerate() {
        crate::instrumentation::record_deterministic_work(1);
        match token {
            Token::Ident(name) if matches!(name.as_str(), "forall" | "exists") => {
                pending_quantifier = true;
            }
            Token::Ident(name)
                if name == "by" && matches!(tokens.get(index + 1), Some(Token::LBrace)) =>
            {
                pending_proof_blocks = pending_proof_blocks.saturating_add(1);
            }
            Token::LParen => {
                structural_depth += 1;
                openings.push(index);
                if openings.len() > PARENTHESIS_NESTING_LIMIT {
                    let message = format!(
                        "parenthesis nesting exceeds Click's supported depth of {PARENTHESIS_NESTING_LIMIT}"
                    );
                    return Err(match positions.get(index) {
                        Some(position) => ClickError::new(format!("{position}: {message}")),
                        None => ClickError::new(message),
                    }
                    .with_kind(ClickErrorKind::Syntax));
                }
                if structural_depth > DELIMITER_NESTING_LIMIT {
                    return Err(delimiter_nesting_error(index, positions));
                }
            }
            Token::LBracket => {
                structural_depth += 1;
                bracket_depth += 1;
                if bracket_depth >= STRUCTURAL_NESTING_LIMIT {
                    return Err(source_nesting_error(
                        index,
                        positions,
                        "bracket",
                        STRUCTURAL_NESTING_LIMIT,
                    ));
                }
                if structural_depth > DELIMITER_NESTING_LIMIT {
                    return Err(delimiter_nesting_error(index, positions));
                }
            }
            Token::LBrace => {
                structural_depth += 1;
                let quantifier = pending_quantifier;
                pending_quantifier = false;
                let parent_is_proof = brace_kinds
                    .last()
                    .is_some_and(|(_, parent_proof, _)| *parent_proof);
                let proof = pending_proof_blocks != 0 || parent_is_proof;
                pending_proof_blocks = pending_proof_blocks.saturating_sub(1);
                let preceding = index.checked_sub(1).and_then(|i| tokens.get(i));
                // An `all` container groups its arms. Only their
                // bodies contribute to proof nesting.
                let all_container = matches!(preceding, Some(Token::Ident(name)) if name == "all");
                // Proof `if` else blocks are read by the iterative spine
                // parser. They retain a scope, but no recursive parser frame.
                let recursive_proof = proof
                    && !all_container
                    && !matches!(preceding, Some(Token::Ident(name)) if name == "else");
                brace_kinds.push((quantifier, proof, recursive_proof));
                if quantifier {
                    if quantifier_depth + 1 >= STRUCTURAL_NESTING_LIMIT {
                        return Err(source_nesting_error(
                            index,
                            positions,
                            "quantifier",
                            STRUCTURAL_NESTING_LIMIT,
                        ));
                    }
                    quantifier_depth += 1;
                }
                if recursive_proof {
                    if proof_depth + 1 >= STRUCTURAL_NESTING_LIMIT {
                        return Err(source_nesting_error(
                            index,
                            positions,
                            "proof",
                            STRUCTURAL_NESTING_LIMIT,
                        ));
                    }
                    proof_depth += 1;
                }
                if structural_depth > DELIMITER_NESTING_LIMIT {
                    return Err(delimiter_nesting_error(index, positions));
                }
            }
            Token::RParen => {
                structural_depth = structural_depth.saturating_sub(1);
                if let Some(open) = openings.pop() {
                    matching[open] = Some(index);
                    matching[index] = Some(open);
                }
            }
            Token::RBracket => {
                structural_depth = structural_depth.saturating_sub(1);
                bracket_depth = bracket_depth.saturating_sub(1);
            }
            Token::RBrace => {
                structural_depth = structural_depth.saturating_sub(1);
                if let Some((quantifier, _, recursive_proof)) = brace_kinds.pop() {
                    if quantifier {
                        quantifier_depth = quantifier_depth.saturating_sub(1);
                    }
                    if recursive_proof {
                        proof_depth = proof_depth.saturating_sub(1);
                    }
                }
            }
            _ => {}
        }
    }
    Ok(matching)
}

fn delimiter_nesting_error(index: usize, positions: &[SourcePosition]) -> ClickError {
    source_nesting_error_message("delimiter", DELIMITER_NESTING_LIMIT, index, positions)
}

fn source_nesting_error(
    index: usize,
    positions: &[SourcePosition],
    kind: &str,
    limit: usize,
) -> ClickError {
    source_nesting_error_message(kind, limit, index, positions)
}

fn source_nesting_error_message(
    kind: &str,
    limit: usize,
    index: usize,
    positions: &[SourcePosition],
) -> ClickError {
    let message = format!("{kind} nesting exceeds Click's supported depth of {limit}");
    match positions.get(index) {
        Some(position) => ClickError::new(format!("{position}: {message}")),
        None => ClickError::new(message),
    }
    .with_kind(ClickErrorKind::Syntax)
}

/// `aligned(p, n)` is sugar for `address(p) & (n - 1) == 0`; the kernel
/// decides that shape from the pointer's formation.
/// An alignment `alignof(...)` names: a number, or an abstract type's, which
/// is its `alignof(T)` term.
enum Alignment {
    Bytes(u32),
    Of(crate::kernel::TypeParameterName),
}

/// `aligned(p, alignof(T))` for an abstract `T`: `(p as uint64) &
/// (alignof(T) - 1) == 0`, the comparison `aligned(p, n)` is, at the term.
fn aligned_to_term(pointer: ProgramExpression, alignment: ProgramExpression) -> SyntaxProposition {
    let SyntaxProposition::Comparison {
        left: SyntaxTerm::BitwiseAnd(address, _),
        operator,
        right,
    } = aligned_proposition(pointer, 1)
    else {
        unreachable!("an alignment is a masked comparison")
    };
    let mask = SyntaxTerm::Subtract(
        Box::new(SyntaxTerm::ProgramExpression(alignment)),
        Box::new(SyntaxTerm::ProgramExpression(
            crate::kernel::program_expression::uint64_literal(1),
        )),
    );
    SyntaxProposition::Comparison {
        left: SyntaxTerm::BitwiseAnd(address, Box::new(mask)),
        operator,
        right,
    }
}

fn aligned_proposition(pointer: ProgramExpression, alignment: u64) -> SyntaxProposition {
    let uint64 = |value: u64| {
        SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint64_literal(value))
    };
    SyntaxProposition::Comparison {
        left: SyntaxTerm::BitwiseAnd(
            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
                expression: Box::new(pointer),
                target_type: ProgramType::UInt64,
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            })),
            Box::new(uint64(alignment - 1)),
        ),
        operator: ComparisonOperator::Equal,
        right: uint64(0),
    }
}

/// The alignment fact a required complete-object clause carries: a live
/// object of a struct type is placed at that type's alignment, so a
/// required `*p` (but not `uninitialized(*p)`, which is storage and no live
/// object) states `aligned(p, alignof(struct))`, which the
/// caller proves and the function relies on. A produced object and a
/// resource body state alignment explicitly (`ensures aligned(result, n)`,
/// `fact aligned(p, n)`): a function may return an object it received
/// inside a resource without knowing its alignment, and a generated body
/// fact would make a counted population require a positive witness.
fn object_alignment_fact(clause: &ResourceClause) -> Option<SyntaxProposition> {
    let (ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment)) = clause else {
        return None;
    };
    // `uninitialized(*p)` is the object's storage, not a live object of its
    // type: freeing it, as `Box::drop` does, needs no alignment.
    if segment.uninitialized {
        return None;
    }
    let alignment = match &segment.surface {
        ContractSegmentSurface::Object(layout)
        | ContractSegmentSurface::ObjectPlace { layout, .. } => layout.layout.alignment_bytes(),
        _ => return None,
    };
    let alignment = u64::from(alignment);
    (alignment >= 2).then(|| aligned_proposition(segment.base.clone(), alignment))
}

fn requirement_object_alignment_facts(requirement: &Requirement, out: &mut Vec<SyntaxProposition>) {
    match requirement {
        Requirement::Resource(clause) => out.extend(object_alignment_fact(clause)),
        Requirement::LoadableSegment { .. } | Requirement::Proposition(_) => {}
    }
}

/// `Bool` for a Rust reference to a `bool`, whose clause carries the fact
/// about its byte (`object_boolean_facts`).
fn boolean_referent(place: Option<InterfaceType>) -> Option<ProgramType> {
    (place?.pointee()? == InterfaceType::Bool).then_some(ProgramType::Bool)
}

/// `*(base + bytes)` as a byte is at most 1: the `_Bool` there holds a value
/// of its type.
fn boolean_byte_fact(base: ProgramExpression, bytes: u32) -> SyntaxProposition {
    SyntaxProposition::Comparison {
        left: SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad {
            pointer: Box::new(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(base),
                bytes: crate::kernel::LayoutOffset::Bytes(bytes),
            }),
            value_type: ProgramType::UInt8,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        }),
        operator: ComparisonOperator::LessEqual,
        right: SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint8_literal(1)),
    }
}

/// The facts a live object's clause carries about its `_Bool` members: each
/// holds 0 or 1. A caller proves them of a required object and a function of
/// one it returns, as each `_Bool` read owes. An array of `_Bool` carries
/// none, which would be one fact for each element; a contract states what its
/// function reads.
fn object_boolean_facts(clause: &ResourceClause) -> Vec<SyntaxProposition> {
    let (ResourceClause::OwnMemory(segment) | ResourceClause::ViewMemory(segment)) = clause else {
        return Vec::new();
    };
    if segment.uninitialized {
        return Vec::new();
    }
    let layout = match &segment.surface {
        ContractSegmentSurface::Object(layout)
        | ContractSegmentSurface::ObjectPlace { layout, .. } => layout,
        ContractSegmentSurface::Field {
            ty: Some(ProgramType::Bool),
            ..
        } => {
            return super::validation::constant_program_expression_i64(&segment.start)
                .and_then(|start| u32::try_from(start).ok())
                .map(|start| boolean_byte_fact(segment.base.clone(), start))
                .into_iter()
                .collect();
        }
        ContractSegmentSurface::Range { .. } if segment.element_type == Some(ProgramType::Bool) => {
            return vec![boolean_byte_fact(segment.base.clone(), 0)];
        }
        _ => return Vec::new(),
    };
    (layout.layout.boolean_offsets())
        .map(|bytes| boolean_byte_fact(segment.base.clone(), bytes))
        .collect()
}

#[cfg(test)]
thread_local! {
    /// Tokens `looks_like_algebraic_constructor` has examined on this thread.
    static CONSTRUCTOR_LOOKAHEAD_TOKENS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/parser.rs");
}

#[test]
fn program_expression_precedence_and_chain_limits() {
    let parse = |source: &str| {
        let mut parser = Parser::new(source).unwrap();
        let expression = parser.parse_ensure_expression()?;
        assert!(parser.peek().is_none());
        Ok::<_, ClickError>(expression)
    };
    assert_eq!(
        parse("1 | 2 ^ 3 & 4 << 5 - 6 + 7 * 8 / 9 % 10").unwrap(),
        parse("1 | (2 ^ (3 & (4 << ((5 - 6) + (((7 * 8) / 9) % 10)))))").unwrap()
    );
    let chain = vec!["1"; EXPRESSION_CHAIN_LIMIT].join("+");
    assert!(parse(&format!("{chain} | {chain}")).is_ok());
    assert!(parse(&format!("{chain} + 1")).is_err());
    let mut parser = Parser::new("1 ++ 2").unwrap();
    parser.parse_ensure_expression().unwrap();
    assert_eq!(parser.peek(), Some(&Token::PlusPlus));
}

/// An operation written into a proof reads back as the same term, with no pair of
/// parentheses its source did not need, so an expression at the nesting limit
/// is still at the limit once printed.
#[test]
fn printed_operators_read_back_without_redundant_parentheses() {
    let parse = |source: &str| {
        Parser::new(source)
            .and_then(|mut parser| parser.parse_contract_expression())
            .unwrap_or_else(|error| panic!("{source}: {}", error.message()))
    };
    let print = |term: &SyntaxTerm| crate::surface::diagnostics::describe_contract_expression(term);
    let _written_proof = crate::surface::diagnostics::WrittenProofScope::enter();
    let operators = ["|", "^", "&", "<<", ">>", "+", "-", "*", "/", "%"];
    for outer in operators {
        for inner in operators {
            for [grouped, bare] in [
                [
                    format!("((a {inner} b) {outer} c)"),
                    format!("(a {inner} b {outer} c)"),
                ],
                [
                    format!("(a {outer} (b {inner} c))"),
                    format!("(a {outer} b {inner} c)"),
                ],
            ] {
                let term = parse(&grouped);
                let needed = if parse(&bare) == term { bare } else { grouped };
                assert_eq!(print(&term), needed);
            }
        }
    }
    let deepest = (0..PARENTHESIS_NESTING_LIMIT)
        .fold("a".to_string(), |term, _| format!("({term} >> 1 | 1u64)"));
    assert_eq!(print(&parse(&deepest)), deepest);
}

#[cfg(test)]
mod authority_resource_parser_tests {
    use super::*;

    #[test]
    fn parses_exact_unary_authority_resource_type() {
        let mut parser = Parser::new("authority(reference(p))").unwrap();
        let clause = parser.parse_declared_resource_call().unwrap();
        let ResourceClause::Declared {
            name,
            arguments,
            resource_type_arguments,
            ..
        } = clause
        else {
            panic!("authority is a declared built-in resource");
        };
        assert_eq!(name, "authority");
        assert!(arguments.is_empty());
        let [
            ResourceClause::Declared {
                name: protected_name,
                arguments: protected_arguments,
                ..
            },
        ] = resource_type_arguments.as_slice()
        else {
            panic!("authority has one protected resource type");
        };
        assert_eq!(protected_name, "reference");
        assert_eq!(protected_arguments.len(), 1);
        assert!(
            Parser::new("authority()")
                .unwrap()
                .parse_declared_resource_call()
                .is_err()
        );
        assert!(
            Parser::new("authority(reference(p), reference(q))")
                .unwrap()
                .parse_declared_resource_call()
                .is_err()
        );
    }

    #[test]
    fn unfold_grouping_preserves_target_kind() {
        for target in [
            "reference(p)",
            "authority(reference(p))",
            "(n + 1) of reference(p)",
            "reference(p)[i]",
            "reference(p)[..]",
        ] {
            let parse = |source: &str| Parser::new(source).unwrap().parse_proof_tactic().unwrap();
            let bare = parse(&format!("unfold({target});"));
            assert_eq!(parse(&format!("unfold((({target})));")), bare, "{target}");
        }
    }

    #[test]
    fn destroy_authority_retains_protected_resource_type() {
        let mut parser = Parser::new("destroy(authority(reference(p)));").unwrap();
        let ProofTactic::DestroyResource(ResourceClause::Declared {
            name,
            resource_type_arguments,
            ..
        }) = parser.parse_proof_tactic_inner().unwrap()
        else {
            panic!("authority destruction must be a resource tactic");
        };
        assert_eq!(name, "authority");
        assert_eq!(resource_type_arguments.len(), 1);
    }
}

#[cfg(test)]
mod integer_quantifier_parser_tests {
    use super::*;

    #[test]
    fn parses_integer_forall_and_restores_literal_context() {
        let mut parser =
            Parser::new("forall (z: Integer) { z + 100000000000000000000 > z }").unwrap();
        let proposition = parser.parse_proposition().unwrap();
        assert!(matches!(
            proposition,
            SyntaxProposition::ForAll {
                click_type: ClickType::Integer,
                ..
            }
        ));
        assert!(parser.names.is_empty(NameKind::IntegerParameter));
        assert!(!parser.integer_literal_context);
    }

    #[test]
    fn match_argument_shadows_a_resource_only_inside_its_arm() {
        let mut parser = Parser::new(
            "match value { Wrap::Node(path) => inspect(path), Wrap::Empty => inspect(path) }",
        )
        .unwrap();
        let identity = parser.fresh_resource_identity(Some("tree"));
        parser
            .names
            .bind_instance("path".into(), (identity, "tree".into()));
        let SyntaxTerm::AlgebraicMatch { arms, .. } = parser.parse_contract_expression().unwrap()
        else {
            panic!("expected match");
        };
        let argument = |index: usize| {
            let SyntaxTerm::Call { arguments, .. } = &arms[index].body else {
                panic!("expected inspect");
            };
            &arguments[0]
        };
        assert!(matches!(argument(0), SyntaxTerm::Binding(name) if name == "path"));
        assert!(matches!(argument(1), SyntaxTerm::Resource(_)));
    }

    #[test]
    fn explicit_generic_calls_leave_comparisons_and_shifts_intact() {
        let _session = crate::kernel::VerificationSession::enter();
        let comparison = |source: &str| {
            let mut parser = Parser::new(source).unwrap();
            let SyntaxProposition::Comparison {
                left,
                right,
                operator: ComparisonOperator::LessThan,
            } = parser.parse_proposition().unwrap()
            else {
                panic!("expected comparison: {source}");
            };
            assert!(parser.peek().is_none(), "{source}");
            (left, right)
        };
        for source in ["x < y >> (1)", "load < y >> (1)"] {
            let (left, right) = comparison(source);
            assert!(!matches!(left, SyntaxTerm::Call { .. }));
            assert!(matches!(right, SyntaxTerm::ShiftRight(..)));
        }
        let (left, right) = comparison("x < f<List<uint32>>(y >> 1)");
        assert!(!matches!(left, SyntaxTerm::Call { .. }));
        let SyntaxTerm::Call { arguments, .. } = right else {
            panic!("missing call")
        };
        assert_eq!(arguments.type_suffix(), "<List<uint32>>");
        assert!(matches!(arguments.as_slice(), [SyntaxTerm::ShiftRight(..)]));
        let (left, _) = comparison("f<List<uint32>>(y) + 1 < z");
        assert!(matches!(left, SyntaxTerm::Add(..)));
        let (left, _) = comparison("f<List<uint32>>(y) >> 1 < z");
        assert!(matches!(left, SyntaxTerm::ShiftRight(..)));
    }

    #[test]
    fn explicit_generic_calls_require_complete_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        for partial in ["f < x", "f<T>", "f<T>(x", "x < y >> (1)", "f<T>::C(x)"] {
            let parser = Parser::new(partial).unwrap();
            assert_eq!(parser.call_open(), None, "{partial}");
        }
        let mut parser = Parser::new("f<>(x)").unwrap();
        let message = parser.parse_contract_expression().unwrap_err();
        assert!(message.message().contains("empty type argument list"));
    }

    #[test]
    fn nested_program_binder_restores_integer_shadowing() {
        let mut parser =
            Parser::new("forall (z: Integer) { exists (z: int32) { z == 0 } }").unwrap();
        let proposition = parser.parse_proposition().unwrap();
        assert!(matches!(
            proposition,
            SyntaxProposition::ForAll {
                click_type: ClickType::Integer,
                ..
            }
        ));
        assert!(parser.names.is_empty(NameKind::IntegerParameter));
        assert!(parser.names.is_empty(NameKind::ContractBinding));
    }

    #[test]
    fn c_shadow_preserves_wide_literal_source_for_validation() {
        let mut rejected =
            Parser::new("forall (z: Integer) { exists (z: int32) { z == 100000000000000000000 } }")
                .unwrap();
        // Literal source text is retained through parsing.  The C-range
        // rejection belongs to semantic lowering, where the binder type is
        // available, rather than to the parser's context-sensitive grammar.
        assert!(rejected.parse_proposition().is_ok());

        let mut restored =
            Parser::new("forall (z: Integer) { exists (z: int32) { z == 0 } and z > 0 }").unwrap();
        assert!(restored.parse_proposition().is_ok());
    }

    #[test]
    fn integer_comparison_observes_a_let_body_in_its_lexical_scope() {
        for text in [
            "to_integer(x) == (let saved: int32 = x; to_integer(saved))",
            "to_integer(x) == (let saved: Integer = to_integer(x); saved)",
            "to_integer(x) == (let saved = to_integer(x); saved)",
        ] {
            let mut parser = Parser::new(text).unwrap();
            parser.integer_arithmetic = true;
            let SyntaxProposition::Comparison { right, .. } = parser.parse_proposition().unwrap()
            else {
                panic!("expected a comparison");
            };
            assert!(matches!(right, SyntaxTerm::Let { .. }), "{text}: {right:?}");
        }
        let mut parser = Parser::new(
            "to_integer(x) == (let saved: Integer = to_integer(x); let saved: int32 = x; saved)",
        )
        .unwrap();
        parser.integer_arithmetic = true;
        let SyntaxProposition::Comparison { right, .. } = parser.parse_proposition().unwrap()
        else {
            panic!("expected a comparison");
        };
        assert!(matches!(right, SyntaxTerm::Call { name, arguments }
            if name == "to_integer" && matches!(arguments.as_slice(), [SyntaxTerm::Let { .. }])));
    }

    #[test]
    fn function_integer_let_scope_is_available_then_restored() {
        let source = r#"
            int32 first(int32 x) {
                let saved: Integer = to_integer(x);
                ensures saved == saved;
            }
            int32 second(int32 saved) {
                ensures saved == saved;
            }
        "#;
        let file = Parser::new(source)
            .unwrap()
            .parse_file_items(&[])
            .expect("adjacent function contracts should parse");
        let Ensure::Proposition(SyntaxProposition::Comparison { left, .. }) =
            file.function_blocks()[0].ensures()[0].ensure()
        else {
            panic!("expected the first function's proposition");
        };
        assert!(matches!(
            left,
            SyntaxTerm::Let { body, .. }
                if matches!(body.as_ref(), SyntaxTerm::Binding(name) if name == "saved")
        ));
        let Ensure::Proposition(SyntaxProposition::Comparison { left, .. }) =
            file.function_blocks()[1].ensures()[0].ensure()
        else {
            panic!("expected the second function's proposition");
        };
        assert!(matches!(
            left,
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) if name.is_named("saved")
        ));
    }

    #[test]
    fn state_of_pure_call_can_continue_into_comparison() {
        let source = r#"
            function identity(x: int32) -> int32 { x }
            theorem state_call(x: int32) {
                ensures x == x by {
                    have at(saved.entry, identity(x)) == at(saved.entry, 1) by { close(); }
                    close();
                }
            }
        "#;
        Parser::new(source).unwrap().parse_file_items(&[]).expect(
            "an expression at a program point must not parse as a proposition at that point",
        );
    }
}

/// The address used to select a field in a record array. The first
/// element is already at the base, so `p[0].f` designates exactly the
/// subobject of `p->f`, even when only that field is held. The written
/// subscripts remain on the surface term. For a displacement, match
/// the source's widened byte stride and restore the record pointer. As in
/// the source, scaling only retypes the pointer: it is no conversion to a
/// character pointer, which would forget the bounds of `p`.
fn record_element_address(
    base: ProgramExpression,
    index: ProgramExpression,
    tag: &str,
    width: u32,
) -> ProgramExpression {
    use crate::kernel::program_expression::{array_data, cast};
    if let ProgramExpression::Value(value) = &index
        && value
            .machine_literal()
            .is_some_and(|constant| constant.bits() == 0)
    {
        return base;
    }
    let stride = ProgramExpression::Multiply(
        Box::new(cast(index, ProgramType::Int64)),
        Box::new(ProgramExpression::value(
            crate::kernel::ProgramValue::int64_literal(i64::from(width)),
        )),
    );
    let bytes = ProgramExpression::Add(
        Box::new(array_data(base, ProgramType::UInt8)),
        Box::new(stride),
    );
    array_data(bytes, ProgramType::struct_type(tag))
}

#[cfg(test)]
mod tactic_classification_tests {
    use super::*;
    use crate::surface::proof_certificate::certificate_step_class;

    /// A proof block the file ends inside is a syntax error at its `{`,
    /// for each block form, not a read past the last token.
    #[test]
    fn a_proof_block_cut_off_by_the_end_of_input_names_its_opening_brace() {
        for source in [
            "verifying \"r.c\";\nint f() {\n    ensures true;\n} by {\n    step();\n",
            "verifying \"r.c\";\nint f() {\n    ensures true;\n} by {\n    if true {\n",
            "verifying \"r.c\";\nint f() {\n    ensures true;\n} by {\n    have true by {\n",
        ] {
            let error = super::parse_file_items(source).unwrap_err();
            assert_eq!(error.kind(), ClickErrorKind::Syntax, "{source}");
            assert!(
                error
                    .message()
                    .contains("expected `}` to close this proof block, got end of input"),
                "{}",
                error.message()
            );
        }
    }

    #[test]
    fn logical_bindings_use_let_and_round_trip() {
        let source = "let ih = induct(n);";
        let tactic = Parser::new(source).unwrap().parse_proof_tactic().unwrap();
        let printed =
            super::super::printing::format_partial_tactic_sequence(std::slice::from_ref(&tactic));
        assert_eq!(printed, source);
        Parser::new(&printed).unwrap().parse_proof_tactic().unwrap();
        assert!(matches!(
            tactic,
            ProofTactic::Induct { parameter, hypothesis }
                if parameter == "n" && hypothesis == "ih"
        ));
        let removed = Parser::new("let x = intro();")
            .unwrap()
            .parse_proof_tactic()
            .unwrap_err();
        assert!(removed.message().contains("intro(name) { ... }"));
        let removed = Parser::new("intro();")
            .unwrap()
            .parse_proof_tactic()
            .unwrap_err();
        assert!(removed.message().contains("intro() { ... }"));
        for source in [
            "intro() as x;",
            "intro() as binder(7);",
            "let binder(7) = intro();",
            "induct(n) as ih;",
            "let x = intro(3);",
            "let ih = induct(n, m);",
            "let ih = induct();",
            "let { x: y } = intro();",
            "let { x: y } = induct(n);",
            "let x = intro()",
            "let ih = induct(n)",
        ] {
            assert!(
                Parser::new(source).unwrap().parse_proof_tactic().is_err(),
                "{source}"
            );
        }
        for source in [
            "induct(xs) as ih { List::Nil => {} }",
            "induct(xs) { List::Nil => {} }",
        ] {
            assert!(
                Parser::new(source).unwrap().parse_proof_tactic().is_err(),
                "{source}"
            );
        }
    }

    #[test]
    fn witness_accepts_only_nonempty_positional_values() {
        for (source, count) in [
            ("witness(3);", 1),
            ("witness(3, 4);", 2),
            ("witness(3, 4,);", 2),
        ] {
            let ProofTactic::Witness(witness) =
                Parser::new(source).unwrap().parse_proof_tactic().unwrap()
            else {
                panic!("expected witness: {source}");
            };
            assert_eq!(witness.values().count(), count);
        }
        for source in [
            "witness();",
            "witness { x: 3 };",
            "witness(x: 3);",
            "witness(3,,4);",
            "witness(3)",
        ] {
            assert!(
                Parser::new(source).unwrap().parse_proof_tactic().is_err(),
                "{source}"
            );
        }
    }

    #[test]
    fn retired_normalize_forms_are_refused() {
        for source in ["normalize();", "normalize() using { x == 0; };"] {
            let error = Parser::new(source)
                .unwrap()
                .parse_proof_tactic()
                .unwrap_err();
            assert!(
                error.message().contains("`normalize()` was removed"),
                "{source}: {error}"
            );
            assert!(error.message().contains("`deduce(...)`"), "{error}");
        }
    }

    /// One written instance of every public tactic form. The parser is given
    /// a contract `Contract`, a callee `f`, and a user tactic `name`, each
    /// declaring one supplied binder `cell`, and a held instance `c`.
    const FORM_INSTANCES: &[(&str, &str)] = &[
        ("point-let", "let name = statement(0).entry;"),
        ("step", "step();"),
        ("step-result", "let { result: value } = step();"),
        ("step-contract", "step(Plain);"),
        ("step-contract-application", "step(Contract, { cell: c });"),
        ("step-call", "step(f, { cell: c });"),
        (
            "step-contract-map",
            "let { result: r } = step(Contract, { cell: c });",
        ),
        ("step-by", "step() by { rewrite(x, 1); }"),
        (
            "step-requires",
            "step() { requires x == 1 by { rewrite(x, 1); }; }",
        ),
        ("user-tactic", "name(x, { cell: c });"),
        ("step-until", "step_until(label.entry);"),
        ("reveal-function", "reveal(f(x));"),
        ("reveal-predicate", "reveal(predicate(x));"),
        ("unfold-resource", "unfold(reference(p));"),
        ("create-resource", "create(reference(p));"),
        ("destroy-resource", "destroy(reference(p));"),
        ("fold-resource", "fold(reference(p));"),
        ("release-view", "release_view(*p);"),
        ("unfold-slot", "unfold(reference(p)[0]);"),
        ("fold-slot", "fold(reference(p)[0]);"),
        ("fold-iterated-clause", "fold(reference(p)[..]);"),
        ("unfold-iterated-clause", "unfold(reference(p)[..]);"),
        ("induct", "let ih = induct(n);"),
        (
            "proof-match",
            "match value { List::Nil => { rewrite(x, 1); } }",
        ),
        ("apply-induction", "apply(ih(m));"),
        ("apply-fact", "apply(x > 0 implies y > 0);"),
        ("apply-theorem", "apply(theorem(x));"),
        ("have", "have x == 1 by { rewrite(x, 1); }"),
        ("with", "with(reference(p)) { rewrite(x, 1); }"),
        ("if", "if x == 1 { rewrite(x, 1); } else { rewrite(x, 1); }"),
        (
            "cases",
            "cases { x == 1 => { rewrite(x, 1); } x != 1 => { rewrite(x, 1); } }",
        ),
        (
            "all",
            "all { x == 1 => { rewrite(x, 1); } x <= 1 => { rewrite(x, 1); } }",
        ),
        (
            "branch",
            "branch ensuring { fact x == 1; } { true => { rewrite(x, 1); } false => { rewrite(x, 1); } }",
        ),
        ("finish", "finish();"),
        (
            "outcomes",
            "outcomes { returned => { rewrite(x, 1); } threw => { rewrite(x, 1); } }",
        ),
        (
            "loop",
            "loop { invariant x == 1; initialize by { rewrite(x, 1); } maintain by { rewrite(x, 1); } }",
        ),
        ("observe-resource", "observe(reference(p));"),
        ("witness", "witness(1);"),
        ("obtain", "let x = obtain(exists (k: Integer) { k == k });"),
        ("close", "close();"),
        ("intro", "intro() { rewrite(x, 1); }"),
        ("intro-as", "intro(name) { rewrite(x, 1); }"),
        ("enumerate", "enumerate();"),
        ("rewrite", "rewrite(x, 1);"),
        ("instantiate", "instantiate(F, 1);"),
        ("check-uintn", "check_uintn(x == 1);"),
        ("deduce", "deduce(x == 1);"),
        ("check-termination-local", "check_termination_local(\"f\");"),
        (
            "check-termination-component",
            "check_termination_component(\"f\", normal);",
        ),
        (
            "check-termination-callbacks",
            "check_termination_callbacks();",
        ),
    ];

    #[test]
    fn rejects_retired_premise_blocks() {
        assert!(parse("theorem f() { ensures true by { close() using {}; } }").is_err());
        assert!(parse("theorem f() { ensures true by { close() using bounds {}; } }").is_err());
    }

    #[test]
    fn retired_contradiction_forms_are_rejected() {
        for tactic in ["contradiction();", "contradiction(x == 0);"] {
            let source = format!("theorem f(x: int32) {{ ensures false by {{ {tactic} }} }}");
            let error = parse(&source).unwrap_err();
            assert!(error.message().contains("unknown tactic `contradiction`"));
        }
    }

    #[test]
    fn branch_requires_two_distinct_labeled_arms() {
        for (branch, expected) in [
            ("branch { true => {} }", "`branch` needs both"),
            (
                "branch { true => {} true => {} }",
                "duplicate `branch` arm `true`",
            ),
            (
                "branch { yes => {} false => {} }",
                "`branch` arms are `true` and `false`",
            ),
        ] {
            let source = format!("void f() {{}} by {{ {branch} }}");
            assert!(parse(&source).unwrap_err().message().contains(expected));
        }
        assert!(parse("void f() {} by { branch {} else {} }").is_err());
        assert!(
            parse("void f() {} by { branch ensuring { fact true; } then {} else {} }").is_err()
        );
    }

    fn label(class: TacticClass) -> &'static str {
        match class {
            TacticClass::Simple(_) => "simple",
            TacticClass::Smart(_) => "smart",
            TacticClass::Control(_) => "control",
            TacticClass::Sorry => "sorry",
        }
    }

    #[test]
    fn rejects_removed_transport_tactic() {
        let error = parse("void f() {} by { transport(true, true); }").unwrap_err();
        assert!(
            error.message().contains("unknown tactic `transport`"),
            "{error}"
        );
    }

    #[test]
    fn grouping_a_tactic_argument_preserves_its_target() {
        // The groups cover only the marked argument, including when a second
        // argument or a proof block follows it.
        for (form, argument) in [
            ("observe(@);", "reference(p)"),
            ("observe(@);", "(n + 1) of reference(p)"),
            ("observe(@);", "p[0..n]"),
            ("observe(@);", "memory(*p)"),
            ("release_view(@);", "p[0..n]"),
            ("release_view(@);", "(p + i)[0..n]"),
            ("create(@);", "reference(p)"),
            ("destroy(@);", "reference(p)"),
            ("fold(@);", "reference(p)"),
            ("fold(@);", "reference(p)[i]"),
            ("fold(@);", "reference(p)[..]"),
            ("let r = fold(@, { tag: 0 });", "reference(p)"),
            ("with(@) {}", "reference(p)"),
            ("step(@);", "callee"),
            ("step(@, {});", "callee"),
            ("step_until(@);", "loop(0).entry"),
            ("let ih = induct(@);", "n"),
            ("intro(@) { close(); }", "x"),
        ] {
            let parse = |target: &str| {
                let source = form.replace('@', target);
                Parser::new(&source)
                    .unwrap()
                    .parse_proof_tactic()
                    .unwrap_or_else(|error| panic!("{source}: {error}"))
            };
            assert_eq!(parse(&format!("(({argument}))")), parse(argument), "{form}");
        }
    }

    #[test]
    fn grouping_an_apply_target_preserves_its_role() {
        for argument in [
            "lemma(x)",
            "separate(x, y)",
            "h",
            "p(x) implies q(x)",
            "(p(x)) implies q(x)",
        ] {
            let parse = |target| {
                Parser::new(&format!("apply({target});"))
                    .unwrap()
                    .parse_proof_tactic()
                    .unwrap()
            };
            assert_eq!(
                parse(format!("(({argument}))")),
                parse(argument.to_owned()),
                "{argument}"
            );
        }
    }

    #[test]
    fn named_theorem_application_rejects_an_evidence_list() {
        let mut parser = Parser::new("apply(lemma(x)) using { x == 1; };").unwrap();
        let error = parser.parse_proof_tactic().unwrap_err();
        assert!(
            error
                .message()
                .contains("application takes no `using` list")
        );
    }

    #[test]
    fn binding_tactics_reserve_their_own_names() {
        for name in ["induct", "obtain"] {
            let source = format!("tactic {name}() {{}} by {{}}");
            let error = crate::surface::parse(&source).unwrap_err();
            assert!(
                error
                    .message()
                    .contains(&format!("tactic `{name}` would shadow")),
                "{error:?}"
            );
        }
    }

    /// Catches a tactic whose class is stored inconsistently: the registry
    /// (and through `tests/documentation.rs` the reference table), the parsed
    /// tactic's `class()`, and the class of the certificate step it prints as
    /// must agree for every public form.
    #[test]
    fn every_public_form_has_one_class() {
        let instances = FORM_INSTANCES.iter().map(|&(id, _)| id).collect::<Vec<_>>();
        let forms = PUBLIC_TACTIC_FORMS.iter();
        let registry = forms.clone().map(|form| form.id).collect::<Vec<_>>();
        assert_eq!(instances, registry, "one instance per checked form");
        let mut failures = Vec::new();
        for (form, &(_, written)) in forms.zip(FORM_INSTANCES) {
            let parsed = Parser::new(written).and_then(|mut parser| {
                let cell = BTreeMap::from([(
                    "cell".to_string(),
                    CalleeResourceBinder {
                        transfer: None,
                        identity: crate::kernel::ResourceBinder::Instance(
                            InstanceId::from_variable(Variable(1)),
                        ),
                        family: Some("reference".to_string()),
                        resource: None,
                        parameter_names: Vec::new(),
                        kind: CalleeResourceBinderKind::Supplied,
                    },
                )]);
                parser.tactic_names.insert("name".to_string());
                for callee in ["f", "name"] {
                    parser
                        .callee_resource_binders
                        .insert(callee.to_string(), cell.clone());
                }
                parser
                    .contract_resource_binders
                    .insert("Contract".to_string(), cell);
                parser
                    .contract_resource_binders
                    .entry("Plain".into())
                    .or_default();
                parser.names.resource_bindings.insert(
                    "c".to_string(),
                    (
                        crate::kernel::ResourceBinder::Instance(InstanceId::from_variable(
                            Variable(2),
                        )),
                        "reference".to_string(),
                    ),
                );
                if form.id == "apply-induction" {
                    parser
                        .names
                        .insert(NameKind::InductionHypothesis, "ih".into());
                }
                parser.parse_proof_tactic()
            });
            let tactic = match parsed {
                Ok(tactic) => tactic,
                Err(error) => {
                    failures.push(format!("{}: `{written}` does not parse: {error}", form.id));
                    continue;
                }
            };
            let class = tactic.class();
            if label(class) != form.class {
                failures.push(format!(
                    "{}: registry says {}, `{written}` parses as {class:?}",
                    form.id, form.class
                ));
            }
            if let Ok(certificate) = ProofCertificate::from_proof_tactics(&[tactic]) {
                let step_class = certificate_step_class(&certificate.steps()[0]);
                if step_class != class {
                    failures.push(format!(
                        "{}: tactic class {class:?}, certificate step class {step_class:?}",
                        form.id
                    ));
                }
            } else if !matches!(class, TacticClass::Smart(_)) {
                failures.push(format!("{}: non-smart form has no certificate", form.id));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n"));
    }
}

#[cfg(test)]
mod loop_name_tests {
    use super::*;

    fn parse_loop(body: &str) -> Result<ClickFile, ClickError> {
        let source = format!(
            "predicate reflexive() {{ forall (introduced: int32) {{ introduced == introduced }} }} predicate alias() {{ reflexive() }} int32 lp(int32 n, int32* p) {{ ensures result == n; }} by {{ loop {{ {body} }} }}"
        );
        let mut layouts = ProgramLayouts::default();
        layouts.program_object_names.insert(
            "lp".to_string(),
            std::sync::Arc::new(["n", "p", "i"].map(str::to_string).into()),
        );
        Parser::with_program_layouts(&source, layouts, None)?.parse_file_items(&[])
    }

    #[test]
    fn loop_unknown_names_are_type_errors_before_proof_execution() {
        for (body, clause) in [
            ("invariant bogus <= n;", "invariant"),
            ("invariant bogus == bogus;", "invariant"),
            ("invariant program::bogus == n;", "invariant"),
            (
                "invariant (0..n).all(|bogus| { bogus == bogus }); invariant bogus == 0;",
                "invariant",
            ),
            ("decreases bogus;", "decreases"),
            ("views p[0..bogus];", "views"),
            ("views bogus[0..1];", "views"),
            ("owns p[0..bogus];", "owns"),
            ("owns bogus[0..1];", "owns"),
            (
                "invariant i <= n; maintain by { have bogus == i; }",
                "maintain",
            ),
            (
                "invariant i <= n; initialize by { have bogus == i; }",
                "initialize",
            ),
            ("if bogus == 0 { views p[0..1]; }", "if"),
            (
                "invariant i <= n; maintain by { if i == 0 { let { result: bogus } = step(); } else { step(); } have bogus == n; }",
                "maintain",
            ),
        ] {
            let error = parse_loop(body).unwrap_err();
            assert_eq!(error.kind(), ClickErrorKind::Type, "{body}: {error}");
            assert!(
                error
                    .message()
                    .contains(&format!("unknown name `bogus` in loop {clause} clause")),
                "{body}: {error}"
            );
        }
    }

    #[test]
    fn retired_loop_label_syntax_names_its_replacement() {
        let source = "int32 f() { ensures result == 0; } by { loop as scan { invariant 0 == 0; } }";
        let error = Parser::with_program_layouts(source, ProgramLayouts::default(), None)
            .unwrap()
            .parse_file_items(&[])
            .unwrap_err();
        assert!(
            error
                .message()
                .contains("write a named loop as `loop name { ... }`")
        );
    }

    #[test]
    fn retired_loop_phase_names_its_replacement() {
        let error = parse_loop("invariant i <= n; preserve by { step(); }").unwrap_err();
        assert!(
            error
                .message()
                .contains("the loop phase is now `maintain by ...`")
        );
    }

    #[test]
    fn loop_names_keep_program_locals_quantifiers_and_phase_binders() {
        parse_loop("decreases n - i; invariant forall (k: int32) { k == k }; invariant i <= n; views p[0..n]; maintain by { have forall (saved: int32) { saved == saved } by { intro() { have saved == saved; } } }").unwrap();
    }

    #[test]
    fn loop_range_binders_and_invariant_proof_binders_are_recognized() {
        parse_loop("invariant (0..n).all(|k| { k >= 0 }); invariant (0..n).fold(0, |acc, k| { acc + k }) >= 0; invariant forall (v: int32) { v == v }; maintain by { intro() { have v == v; } }").unwrap();
    }

    #[test]
    fn loop_phase_proofs_require_a_quantified_goal_to_recognize_its_binder() {
        let error = parse_loop(
            "invariant alias(); initialize by { reveal(alias()); intro() { have introduced == introduced; } }",
        )
        .unwrap_err();
        assert!(
            error
                .message()
                .contains("unknown name `introduced` in loop initialize clause"),
            "{error}"
        );
        parse_loop("invariant alias(); initialize by { reveal(alias()); have forall (introduced: int32) { introduced == introduced } by { intro() { have introduced == introduced; } } }").unwrap();
    }

    #[test]
    fn loop_proof_values_remain_visible_in_nested_blocks() {
        parse_loop("invariant i <= n; maintain by { let { result: saved } = step(); if i == 0 { have forall (k: int32) { saved == saved } by { intro() { have saved == saved; } } } else { have saved == n; } }").unwrap();
    }

    #[test]
    fn nested_loop_restores_the_enclosing_phase_name_context() {
        let error = parse_loop(
            "invariant i <= n; maintain by { loop { invariant i <= n; } have bogus == i; }",
        )
        .unwrap_err();
        assert!(
            error
                .message()
                .contains("unknown name `bogus` in loop maintain clause"),
            "{error}"
        );
    }
}

#[cfg(test)]
mod preserve_syntax_tests {
    use super::*;

    fn parser(source: &str) -> Parser {
        let mut parser = Parser::new(source).unwrap();
        parser.names.resource_bindings.insert(
            "r".into(),
            (
                crate::kernel::ResourceBinder::Instance(InstanceId::from_variable(Variable(123))),
                "Node".into(),
            ),
        );
        parser.resource_parameters.insert("R".into(), 0);
        parser
            .declared_resource_fields
            .insert("Node".into(), Vec::new());
        parser
    }

    #[test]
    fn whole_hidden_resource_calls_require_one_instance() {
        let fixture = crate::inputs::parse_mdtest(
            std::path::Path::new("nested_resource_selector_requires_one_instance.md"),
            include_str!("../../mdtests/nested_resource_selector_requires_one_instance.md"),
        )
        .unwrap();
        let source = fixture.click_source.unwrap();
        for subject in ["pair(p)", "at(function.entry, pair(p))"] {
            let source = source.replace(
                "have pair(p).first.v == old(pair(p).first.v);",
                &format!("have contains({subject}, statement(0).footprint);"),
            );
            let error = parse(&source).unwrap_err();
            assert!(
                error
                    .message()
                    .contains("resource selector `pair(p)` is ambiguous"),
                "{error}"
            );
        }
    }

    #[test]
    fn snapshot_resources_share_one_grammar_and_parentheses_only_group() {
        for subject in [
            "r",
            "R",
            "memory(*p)",
            "Node()",
            "separation::emp",
            "memory(*p) * r",
        ] {
            let resource = format!("at(saved.entry, {subject})");
            let expected = parser(&resource).parse_resource_subject().unwrap();
            for resource in [
                resource,
                format!("(at(saved.entry, {subject}))"),
                format!("at(saved.entry, ({subject}))"),
                format!("((at(saved.entry, (({subject})))))"),
            ] {
                assert_eq!(
                    parser(&resource).parse_resource_subject().unwrap(),
                    expected,
                    "{resource}"
                );
                let SyntaxProposition::Separate { right, .. } =
                    parser(&format!("separate(statement(0).footprint, {resource})"))
                        .parse_proposition()
                        .unwrap()
                else {
                    panic!("expected separation")
                };
                assert_eq!(right, expected, "{resource}");
                let actual = parser(&resource).parse_contract_expression().unwrap();
                if subject == "Node()" {
                    // Constructor calls are resolved after all declarations,
                    // including when nested under a snapshot.
                    assert!(matches!(actual, SyntaxTerm::At { .. }), "{resource}");
                } else {
                    assert_eq!(
                        actual,
                        SyntaxTerm::Resource(Box::new(expected.clone())),
                        "{resource}"
                    );
                }
            }
        }
        for value in [
            "at(saved.entry, x)",
            "at(saved.entry, f(x))",
            "at(saved.entry, r.field)",
        ] {
            assert!(
                matches!(
                    parser(value).parse_contract_expression().unwrap(),
                    SyntaxTerm::At { .. }
                ),
                "{value}"
            );
        }
    }
}

#[cfg(test)]
mod rewrite_syntax_tests {
    use super::*;

    #[test]
    fn rewrite_endpoints_round_trip_with_nested_arguments_and_states() {
        for source in [
            "rewrite(x, y);",
            "rewrite(y, x);",
            "rewrite(at(function.entry, x), old(y));",
            "rewrite(f(x, y), if x == y { 1 } else { 2 });",
        ] {
            let tactic = Parser::new(source).unwrap().parse_proof_tactic().unwrap();
            let printed =
                crate::surface::printing::format_proof_tactics(std::slice::from_ref(&tactic))
                    .unwrap();
            let reparsed = Parser::new(&printed)
                .unwrap()
                .parse_proof_clause_or_default()
                .unwrap();
            assert_eq!(
                reparsed,
                SourceProof::Script(vec![tactic]),
                "{source} -> {printed}"
            );
        }
    }

    #[test]
    fn rewrite_arguments_keep_specification_equality_arithmetic() {
        for (source, equality) in [
            ("rewrite(x + 1, y);", "x + 1 == y"),
            ("rewrite(x - y, 0u64);", "x - y == 0u64"),
            (
                "rewrite(to_integer(x), to_integer(y));",
                "to_integer(x) == to_integer(y)",
            ),
            (
                "rewrite((x + y) as uint64, 0u64);",
                "(x + y) as uint64 == 0u64",
            ),
        ] {
            let ProofTactic::Rewrite(actual) =
                Parser::new(source).unwrap().parse_proof_tactic().unwrap()
            else {
                panic!("expected rewrite");
            };
            let expected = Parser::new(equality).unwrap().parse_proposition().unwrap();
            assert_eq!(actual, expected, "{source}");
        }
    }

    #[test]
    fn rewrite_refuses_the_old_equality_argument_and_wrong_arity() {
        let error = Parser::new("rewrite(x == y);")
            .unwrap()
            .parse_proof_tactic()
            .unwrap_err();
        assert!(error.message().contains("write `rewrite(x, y)`"));
        for source in ["rewrite(x);", "rewrite();", "rewrite(x, y, z);"] {
            assert!(
                Parser::new(source).unwrap().parse_proof_tactic().is_err(),
                "{source}"
            );
        }
    }
}

#[cfg(test)]
mod qualified_native_pointer_cast_tests {
    use super::*;

    #[test]
    fn native_pointer_cast_qualifiers_survive_both_source_renderers() {
        for qualifiers in ["const", "volatile", "const volatile"] {
            for ty in ["int8", "uint8", "void", "float", "double"] {
                let source = format!("p as ({qualifiers} {ty} *)");
                let parse = |source: &str| {
                    Parser::new(source)
                        .unwrap()
                        .parse_contract_expression()
                        .unwrap_or_else(|error| panic!("{source}: {error}"))
                };
                let expression = parse(&source);
                let lowered = contract_expression_as_program_expression(&expression).unwrap();
                let ProgramExpression::Cast {
                    pointee_constant,
                    pointee_volatile,
                    ..
                } = &lowered
                else {
                    panic!("pointer cast")
                };
                assert_eq!(*pointee_constant, qualifiers.contains("const"));
                assert_eq!(*pointee_volatile, qualifiers.contains("volatile"));
                for rendered in [
                    diagnostics::describe_contract_expression(&expression),
                    diagnostics::describe_program_expression(&lowered),
                ] {
                    assert_eq!(
                        contract_expression_as_program_expression(&parse(&rendered)).unwrap(),
                        lowered,
                        "{source}: {rendered}"
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod lambda_certificate_parser_tests {}

#[cfg(test)]
mod local_binding_tests;

impl ProgramLayouts {
    fn register_static_binding(&mut self, binding: &crate::kernel::BindingName) {
        crate::instrumentation::record_deterministic_work(1);
        let Some(id) = binding.static_id() else {
            return;
        };
        let Some(metadata) = id.metadata() else {
            return;
        };
        let index = std::sync::Arc::make_mut(&mut self.local_bindings);
        if let Some(function) = id.function() {
            index
                .owners
                .entry(function.to_owned())
                .or_default()
                .insert(id.source().map(str::to_owned));
        } else {
            index.static_files.insert(id.source().map(str::to_owned));
        }
        index.statics.insert(
            id.clone(),
            SourceBindingInfo {
                ty: Some(metadata.program_type),
            },
        );
    }
    fn register_function_static_bindings(
        &mut self,
        function: &crate::languages::interface::ImportedFunction,
    ) {
        for object in function.static_locals().values() {
            self.register_static_binding(object.kernel_name());
        }
        for object in function.static_arrays().values() {
            self.register_static_binding(object.kernel_name());
        }
        for object in function.static_aggregates().values() {
            self.register_static_binding(object.kernel_name());
        }
        for object in function.static_aggregate_arrays().values() {
            self.register_static_binding(object.kernel_name());
        }
    }
    pub(in crate::surface) fn register_file_static_bindings(
        &mut self,
        unit: &syntax::CTranslationUnit,
    ) {
        for object in unit.globals.values() {
            self.register_static_binding(object.kernel_name());
        }
        for object in unit.global_arrays.values() {
            self.register_static_binding(object.kernel_name());
        }
        for object in unit.global_aggregates.values() {
            self.register_static_binding(object.kernel_name());
        }
        for object in unit.global_aggregate_arrays.values() {
            self.register_static_binding(object.kernel_name());
        }
    }
}

#[cfg(test)]
mod exact_syntax_tests {
    use super::*;

    /// `exact(place)` is a built-in form wherever an expression is read, and
    /// its printed spelling parses back to the same term.
    #[test]
    fn an_exact_read_parses_and_prints_back() {
        let parse = |source: &str| {
            let mut parser = Parser::new(source).unwrap();
            let layout = crate::languages::interface::RecordLayout::from_explicit_fields(
                vec![("key".into(), InterfaceType::Int32, 0, 4)],
                4,
                4,
            )
            .unwrap()
            .named("node");
            parser.struct_layouts.insert("node".into(), layout);
            parser.parse_contract_expression().unwrap()
        };
        for source in [
            "exact(p[0])",
            "exact(exact(p[i])[j])",
            "at(saved.entry, exact(p[0]))",
            "at(saved.entry, (exact(load<Pointer>(p)) as (struct node *)))",
        ] {
            let parsed = parse(source);
            let printed = crate::surface::diagnostics::describe_contract_expression(&parsed);
            assert_eq!(printed, source);
            let reparsed = parse(&printed);
            assert_eq!(reparsed, parsed, "{source}");
        }
        let SyntaxTerm::Exact(place) = Parser::new("exact(p[0])")
            .unwrap()
            .parse_contract_expression()
            .unwrap()
        else {
            panic!("`exact(...)` is its own form")
        };
        assert!(!matches!(place.as_ref(), SyntaxTerm::Exact(_)));
        // A proposition that starts with `exact(` is a comparison, not a
        // predicate call.
        assert!(matches!(
            Parser::new("exact(p[0]) == p[0]")
                .unwrap()
                .parse_proposition()
                .unwrap(),
            SyntaxProposition::Comparison { .. }
        ));
    }
}

#[cfg(test)]
mod layout_query_syntax_tests {
    use super::*;
    use crate::languages::interface::RecordLayout;

    #[test]
    fn a_rust_record_literal_may_be_empty_only_for_a_fieldless_layout() {
        let name = crate::languages::rust::names::qualified_name(["sample", "Item"]);
        let parse = |layout| {
            let mut parser = Parser::new("sample::Item {}").unwrap();
            parser.language = SourceLanguage::Rust;
            parser.struct_layouts.insert(name.clone(), layout);
            let expression = parser.parse_contract_expression()?;
            assert!(parser.peek().is_none());
            Ok::<_, ClickError>(expression)
        };
        let empty = RecordLayout::from_explicit_fields(vec![], 0, 1).unwrap();
        assert!(matches!(
            parse(empty).unwrap(),
            SyntaxTerm::AlgebraicConstructor { variant, arguments, .. }
                if variant == name && arguments.is_empty()
        ));
        let fields = vec![("id".into(), InterfaceType::UInt32, 0, 4)];
        let nonempty = RecordLayout::from_explicit_fields(fields, 4, 4).unwrap();
        let error = parse(nonempty).unwrap_err();
        assert!(error.message().contains("no field `id`"));
    }

    #[test]
    fn generic_member_offset_round_trips_through_the_selected_layout() {
        let name = "ExpansionNode<T>";
        let layout = RecordLayout::symbolic_for_test(
            name,
            vec![
                (
                    "value".into(),
                    InterfaceType::Parameter(crate::kernel::TypeParameterName::intern("T")),
                ),
                ("next".into(), InterfaceType::struct_type(name).ptr()),
            ],
            8,
        )
        .unwrap();
        let crate::kernel::LayoutOffset::Field(declaration, field) =
            layout.field("next").unwrap().offset()
        else {
            panic!("`next` follows a field of abstract size");
        };
        let parser = |source| {
            let mut parser = Parser::new(source).unwrap();
            parser.language = SourceLanguage::Cpp;
            parser.struct_layouts.insert(name.into(), layout.clone());
            parser
        };
        let source = "offsetof(ExpansionNode<T>, next)";
        let comparison_source = format!("{source} == 0u64");
        let mut comparison = parser(&comparison_source);
        let SyntaxProposition::Comparison { left, .. } = comparison.parse_proposition().unwrap()
        else {
            panic!("an offset starts a value comparison");
        };
        let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) = &left else {
            panic!("an offset is a retained program value");
        };
        assert_eq!(
            value
                .machine_word(crate::kernel::MachineIntegerType::UInt64)
                .and_then(crate::kernel::SymbolicLayoutName::of_operand),
            Some((declaration, Some(field)))
        );
        let printed = crate::surface::diagnostics::describe_contract_expression(&left);
        assert_eq!(printed, source);
        assert_eq!(parser(&printed).parse_contract_expression().unwrap(), left);
        let error = parser("offsetof(ExpansionNode<T>, missing)")
            .parse_contract_expression()
            .unwrap_err();
        assert!(
            error.message().contains("has no field `missing`"),
            "{error}"
        );
    }
}

/// A contract condition the types decide: one that compares numbers alone,
/// `4 != 0` as `sizeof(u32) != 0` reads at an instance, or that compares
/// with 0 the size of a symbolic layout its fields make positive,
/// `sizeof(Node<T>) != 0` of a node with a pointer field
/// (`SymbolicLayoutName::size_is_positive`). `None` for any other.
fn closed_contract_condition(condition: &SyntaxProposition) -> Option<bool> {
    let SyntaxProposition::Comparison {
        left,
        operator,
        right,
    } = condition
    else {
        return None;
    };
    let number = |term: &SyntaxTerm| -> Option<i128> {
        match term {
            SyntaxTerm::IntegerLiteral(text) => text.parse().ok(),
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(bits)) => {
                bits.int32_word()?.word32_constant().map(i128::from)
            }
            _ => None,
        }
    };
    let positive_size = |term: &SyntaxTerm| match term {
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => value
            .machine_word(crate::kernel::MachineIntegerType::UInt64)
            .and_then(crate::kernel::SymbolicLayoutName::of_operand)
            .is_some_and(|(layout, field)| field.is_none() && layout.size_is_positive()),
        _ => false,
    };
    let (left, right) = match (number(left), number(right)) {
        (Some(left), Some(right)) => (left, right),
        // A positive size against 0 compares as 1 does.
        (None, Some(0)) if positive_size(left) => (1, 0),
        (Some(0), None) if positive_size(right) => (0, 1),
        _ => return None,
    };
    Some(match operator {
        ComparisonOperator::Equal => left == right,
        ComparisonOperator::NotEqual => left != right,
        ComparisonOperator::LessThan => left < right,
        ComparisonOperator::LessEqual => left <= right,
        ComparisonOperator::GreaterThan => left > right,
        ComparisonOperator::GreaterEqual => left >= right,
        ComparisonOperator::In => return None,
    })
}
