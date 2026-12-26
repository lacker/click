//! Generic resources in standalone Click and C, Rust and C++ sidecars. Each
//! frontend resolves its own arguments. All share the instance worklist.
//!
//! A generic resource, `resource cell<T: Copy>(c: *mut cells::Cell<T>) {
//! ... }`, describes memory for every eligible `T`. Each use names its type
//! arguments, `cell<T>(cell)` in a generic function's contract and
//! `cell<i32>(cell)` in its instance at `i32`, and each distinct list is a
//! resource of its own, `cell` with the arguments encoded in its name, whose
//! parameters and body are the generic one's at those types. Writing it out
//! gives each instance its struct layouts, as a generic function's instances
//! have theirs: `cells::Cell<i32>` is laid out as its fields are. An abstract
//! argument stays abstract in its instance, which binds it.
//!
//! Standalone Click and C can also specialize named callback contracts.
//! Only concrete scalar applications generate signatures. Calls through
//! the resulting pointer still need the ordinary contract evidence.
//!
//! Every other token is kept, with its position.

mod composition;

use super::rust_trait_objects::{Spanned, error_at, is_ident, matching};
use super::*;

/// A generic resource or named callback contract.
struct Block {
    family: String,
    /// The index of its first token, `abstract` when it is abstract.
    start: usize,
    /// The index of the declared family name.
    name_at: usize,
    /// End of the C parameter list, for a callback contract.
    signature_end: Option<usize>,
    /// The index after its body.
    end: usize,
    /// End of the type parameter list.
    close: usize,
    /// Its type parameters' names.
    names: Vec<String>,
    /// Include unbounded parameters so an outer scope cannot supply evidence.
    bounds: BTreeMap<String, Option<Requirement>>,
    /// Logical bounds select checked methods, independently of ownership.
    traits: TypeBounds,
    /// Click and C use Click's type syntax. Imported Rust and C++
    /// instances follow their source language's spelling rules.
    click_syntax: bool,
}

/// Copyable values in the supported source profiles need no cleanup.
/// Neither requirement changes a resource's permissions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Requirement {
    Copy,
    TrivialDrop,
}

impl Block {
    fn kind(&self) -> &'static str {
        if self.signature_end.is_some() {
            "callback contract"
        } else {
            "resource"
        }
    }

    fn record_uses(
        &self,
        position: &SourcePosition,
        arguments: &[String],
        owner: Option<&Block>,
        requirements: &mut bounds::ResourceBounds,
        concrete: impl Fn(usize) -> Result<ClickType, ClickError>,
    ) -> Result<(), ClickError> {
        if self.traits.is_empty() {
            return Ok(());
        }
        for (index, (parameter, argument)) in self.names.iter().zip(arguments).enumerate() {
            if !self.traits.contains_key(parameter) {
                continue;
            }
            let binder = owner.filter(|b| b.bounds.contains_key(argument));
            let mut ty = if binder.is_some() {
                ClickType::Parameter(argument.clone())
            } else {
                concrete(index)?
            };
            generics::normalize_argument(&mut ty);
            requirements.uses.push(bounds::ResourceUse {
                family: self.family.clone(),
                kind: self.kind(),
                site: bounds::InstanceSite(Some(position.clone())),
                parameter: parameter.clone(),
                argument: ty,
                owner: owner.map(|b| b.family.clone()),
            });
        }
        Ok(())
    }

    fn check_arguments(
        &self,
        name: &str,
        arguments: &[String],
        owner: Option<&Block>,
        evidence: impl Fn(usize, &str) -> Option<Requirement>,
        position: &SourcePosition,
    ) -> Result<(), ClickError> {
        for (index, (parameter, argument)) in self.names.iter().zip(arguments).enumerate() {
            crate::instrumentation::record_deterministic_work(1);
            let Some(required) = self.bounds[parameter] else {
                continue;
            };
            let available = owner
                .and_then(|block| block.bounds.get(argument).copied())
                .unwrap_or_else(|| evidence(index, argument));
            if available != Some(required) && available != Some(Requirement::Copy) {
                return Err(error_at(
                    position,
                    format!(
                        "{} `{name}` requires `{argument}: {required:?}` for parameter `{parameter}`",
                        self.kind()
                    ),
                ));
            }
        }
        Ok(())
    }
}

/// The generated definition and its uses share the resource's source name.
fn instance_name(resource: &str, arguments: &[String], is_object: bool) -> String {
    if let Some(name) = super::cpp_class_objects::object_resource_instance(resource, arguments) {
        return name;
    }
    if is_object {
        // Rust trait-object handles use the family computed by object_family.
        let mut family = resource.to_owned();
        for argument in arguments {
            crate::languages::rust::names::push_type_argument(
                &mut family,
                &argument.replace(' ', "_"),
            );
        }
        return family;
    }
    let arguments = arguments
        .iter()
        .map(|argument| crate::languages::rust::names::display_rust_names(argument))
        .collect::<Vec<_>>();
    format!("{resource}<{}>", arguments.join(", "))
}

/// Whether a Rust type argument is concrete, not an abstract type: a scalar,
/// or a crate type named by its path, `boxed::Cell`.
fn rust_concrete(argument: &str) -> bool {
    // Resource parameters use the same types as the function signature.
    // The importer instantiates crate traits at only a subset of these.
    super::rust_syntax::rust_scalar_type(argument).is_some() || argument.contains("::")
}

/// Whether a C++ type argument is a scalar, `int`, `unsigned long` or Click's
/// `int32`, not an abstract type.
fn cpp_concrete(argument: &str) -> bool {
    matches!(
        argument,
        "bool" | "Bool" | "char" | "float" | "double" | "int128" | "uint128"
    ) || cpp_integer(argument).is_some()
}

/// The name Clang prints for an integer type argument, however it is spelled:
/// an instance's own clauses and records, `Node<int>`, use that name, and one
/// type names one instance of a resource.
fn cpp_integer(argument: &str) -> Option<&'static str> {
    Some(match argument {
        "int8" | "int8_t" => "signed char",
        "int16" | "int16_t" => "short",
        "int32" | "int32_t" => "int",
        "int64" | "int64_t" | "ssize_t" => "long",
        "uint8" | "uint8_t" => "unsigned char",
        "uint16" | "uint16_t" => "unsigned short",
        "uint32" | "uint32_t" => "unsigned int",
        "uint64" | "uint64_t" | "size_t" | "uintptr_t" => "unsigned long",
        words => {
            let count = words.split_whitespace().count();
            let (integer, parsed) =
                crate::languages::c::integer_specifiers::parse(words.split_whitespace(), None)
                    .ok()
                    .flatten()?;
            if parsed != count {
                return None;
            }
            match integer {
                InterfaceType::Int8 => "signed char",
                InterfaceType::Int16 => "short",
                InterfaceType::Int32 => "int",
                InterfaceType::Int64(LongRank::Long) => "long",
                InterfaceType::Int64(LongRank::LongLong) => "long long",
                InterfaceType::UInt8 => "unsigned char",
                InterfaceType::UInt16 => "unsigned short",
                InterfaceType::UInt32 => "unsigned int",
                InterfaceType::UInt64(LongRank::Long) => "unsigned long",
                InterfaceType::UInt64(LongRank::LongLong) => "unsigned long long",
                _ => return None,
            }
        }
    })
}

/// Rust's importer scopes keys before expansion. Keep its evidence
/// separate from C++ scalar spellings and the ordinary Click type parser.
pub(super) enum Frontend<'a> {
    Click(&'a mut Parser),
    Rust(&'a BTreeSet<String>),
    Cpp,
}

type Uses = BTreeMap<usize, (String, Vec<String>, usize)>;

fn click_builtin(name: &str) -> bool {
    is_c_type_keyword(name) || matches!(name, "Integer" | "Resource" | "Prop")
}

impl Parser {
    pub(super) fn expand_click_resources(&mut self) -> Result<(), ClickError> {
        let (tokens, positions, _, requirements) = expand_generic_resources(
            self.tokens.clone(),
            self.positions.clone(),
            BTreeSet::new(),
            Frontend::Click(self),
            &BTreeMap::new(),
        )?;
        self.resource_bounds = requirements;
        self.matching_parentheses = validate_parenthesis_nesting(&tokens, &positions)?;
        self.tokens = tokens;
        self.positions = positions;
        self.position = 0;
        Ok(())
    }

    fn resource_datatype_arity(&self, name: &str) -> Option<usize> {
        self.variant_parameters
            .get(name)
            .map(|params| params.len())
            .or_else(|| {
                self.algebraic_variant_fields
                    .range((name.to_owned(), String::new())..)
                    .next()
                    .filter(|((found, _), _)| found == name)
                    .map(|_| 0)
            })
            .or_else(|| names::implicit_datatype_arity(name))
            .or_else(|| crate::surface::tuples::arity(name))
    }

    /// Resolve applications with the ordinary Click type parser, so aliases
    /// share one identity and nested arguments retain their datatype.
    fn click_resource_uses(
        &mut self,
        blocks: &BTreeMap<String, Block>,
        starts: &BTreeMap<usize, (&String, &Block)>,
        requirements: &mut bounds::ResourceBounds,
    ) -> Result<Uses, ClickError> {
        let mut uses = Uses::new();
        let mut index = 0;
        while index + 1 < self.tokens.len() {
            crate::instrumentation::record_deterministic_work(1);
            let at = index;
            index += 1;
            if self.tokens[index] != Token::LessThan {
                continue;
            }
            let Token::Ident(name) = &self.tokens[at] else {
                continue;
            };
            let Some(block) = blocks.get(name) else {
                continue;
            };
            if at == block.name_at {
                continue;
            }
            // The same name can denote a datatype in a field or a
            // constructor. A call selects the family, as does a named
            // callback transition written by hand or by expansion.
            let step = block.signature_end.is_some()
                && at >= 2
                && self.tokens[at - 1] == Token::LParen
                && matches!(&self.tokens[at-2], Token::Ident(word) if word == "step");
            self.position = at;
            if !step && self.call_open().is_none() {
                continue;
            }
            let name = name.clone();
            let owner = starts
                .range(..=at)
                .next_back()
                .map(|(_, (_, block))| *block)
                .filter(|block| at < block.end);
            self.position = index;
            let mut arguments = self.parse_type_arguments(false)?;
            if !step && self.peek() != Some(&Token::LParen) {
                return Err(self.error("expected a resource application after type arguments"));
            }
            if block.signature_end.is_some()
                && arguments
                    .iter()
                    .any(|ty| !matches!(ty, ClickType::Program(t) if t.is_c_arithmetic()))
            {
                return Err(self.error(format!(
                    "callback contract `{name}` needs concrete scalar arguments"
                )));
            }
            for argument in &mut arguments {
                let mut pending = vec![argument];
                while let Some(ty) = pending.pop() {
                    if let ClickType::Algebraic(app) = ty {
                        let arity = if owner.is_some_and(|b| b.bounds.contains_key(&app.name)) {
                            // Nested bound checks must see the enclosing formal,
                            // even when a datatype has the same spelling.
                            app.rigid = true;
                            0
                        } else {
                            self.resource_datatype_arity(&app.name).ok_or_else(|| {
                                self.error(format!(
                                    "unknown type `{}` in resource `{name}`",
                                    app.name
                                ))
                            })?
                        };
                        if arity != app.arguments.len() {
                            return Err(self.error(format!(
                                "type `{}` expects {arity} arguments in resource `{name}`",
                                app.name
                            )));
                        }
                        pending.extend(&mut app.arguments);
                    }
                }
            }
            let types = arguments
                .iter()
                .map(crate::surface::validation::describe_click_type)
                .collect::<Vec<_>>();
            block.check_arguments(
                &name,
                &types,
                owner,
                |i, _| match &arguments[i] {
                    ClickType::Program(ty)
                        if ty.is_c_arithmetic()
                            || matches!(ty, InterfaceType::Int128 | InterfaceType::UInt128)
                            || ty.is_object_pointer() =>
                    {
                        Some(Requirement::Copy)
                    }
                    ClickType::Integer => Some(Requirement::Copy),
                    // Pure models have no program destructor. This says
                    // nothing about permissions associated with a model.
                    ClickType::Algebraic(_) => Some(Requirement::TrivialDrop),
                    _ => None,
                },
                &self.positions[at],
            )?;
            block.record_uses(&self.positions[at], &types, owner, requirements, |i| {
                Ok(arguments[i].clone())
            })?;
            index = self.position;
            uses.insert(at, (name, types, index));
        }
        Ok(uses)
    }
}

/// Writes out each generic resource at its own type parameters and at each
/// type argument list a use names, in place of its block, and renames each
/// use, `cell<i32>(...)`, to the instance it names. `written`, the indices
/// of the written function instances' tokens, is returned at their new
/// indices.
#[allow(clippy::type_complexity)]
pub(super) fn expand_generic_resources(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    written: BTreeSet<usize>,
    mut frontend: Frontend<'_>,
    object_instances: &BTreeMap<String, BTreeSet<Vec<String>>>,
) -> Result<
    (
        Vec<Token>,
        Vec<SourcePosition>,
        BTreeSet<usize>,
        bounds::ResourceBounds,
    ),
    ClickError,
> {
    let mut requirements = bounds::ResourceBounds::default();
    let concrete: fn(&str) -> bool = match frontend {
        Frontend::Click(_) => click_builtin,
        Frontend::Rust(_) => rust_concrete,
        Frontend::Cpp => cpp_concrete,
    };
    let rust = matches!(frontend, Frontend::Rust(_));
    let click = match &frontend {
        Frontend::Click(parser) => Some(&**parser),
        _ => None,
    };
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut blocks = BTreeMap::<String, Block>::new();
    let mut depth = 0i32;
    for index in 0..source.len() {
        if depth == 0
            && (is_ident(source.get(index), "resource")
                || (click.is_some() && is_ident(source.get(index), "contract")))
            && let Some((name, mut block)) = block_at(&source, index, concrete, rust)?
            && {
                // An abstract resource's instances are abstract too.
                if block.signature_end.is_none()
                    && index > 0
                    && is_ident(source.get(index - 1), "abstract")
                {
                    block.start = index - 1;
                }
                block.click_syntax = click.is_some();
                blocks.insert(name.clone(), block).is_some()
            }
        {
            return Err(error_at(
                &source[index].1,
                format!("duplicate generic {} `{name}`", blocks[&name].kind()),
            ));
        }
        match source[index].0 {
            Token::LBrace | Token::LParen | Token::LBracket => depth += 1,
            Token::RBrace | Token::RParen | Token::RBracket => depth -= 1,
            _ => {}
        }
    }
    if blocks.is_empty() && object_instances.is_empty() {
        let (tokens, positions) = source.into_iter().unzip();
        return Ok((tokens, positions, written, requirements));
    }
    // Each generic resource is written at its own parameters, which checks
    // its body once for every type, and at each list a use names.
    // A datatype in scope can have the spelling of a resource's binder.
    // Give just those abstract slots fresh names so a concrete application
    // can never select the abstract instance.
    let occupied = click.as_ref().map(|_| {
        source
            .iter()
            .filter_map(|(token, _)| match token {
                Token::Ident(word) => Some(word.as_str()),
                _ => None,
            })
            .collect::<BTreeSet<_>>()
    });
    let mut fresh = 0;
    let mut free = BTreeSet::new();
    let mut instances = blocks
        .iter()
        .map(|(name, block)| {
            if !block.traits.is_empty() {
                requirements
                    .scopes
                    .insert(name.clone(), block.traits.clone());
            }
            // A C ABI needs concrete types. Check each selected signature
            // and body as an ordinary named contract, never an abstract ABI.
            if block.signature_end.is_some() {
                return (name.clone(), BTreeSet::new());
            }
            let mut own = block.names.clone();
            if let (Some(parser), Some(occupied)) = (&click, &occupied) {
                for arg in &mut own {
                    if parser.resource_datatype_arity(arg).is_some() {
                        loop {
                            fresh += 1;
                            let candidate = format!("__click_type_{fresh}");
                            if parser.resource_datatype_arity(&candidate).is_none()
                                && !occupied.contains(candidate.as_str())
                            {
                                *arg = candidate;
                                break;
                            }
                        }
                    }
                    free.insert(arg.clone());
                }
            }
            let mut arguments = BTreeSet::from([own]);
            arguments.extend(object_instances.get(name).into_iter().flatten().cloned());
            (name.clone(), arguments)
        })
        .collect::<BTreeMap<_, _>>();
    let starts = blocks
        .iter()
        .map(|(name, block)| (block.start, (name, block)))
        .collect::<BTreeMap<_, _>>();
    let mut typed = if let Frontend::Click(ref mut parser) = frontend {
        Some(parser.click_resource_uses(&blocks, &starts, &mut requirements)?)
    } else {
        None
    };
    let mut uses = Uses::new();
    for index in 0..source.len() {
        crate::instrumentation::record_deterministic_work(1);
        let application = match &mut typed {
            Some(uses) => uses.remove(&index),
            None => use_at(&source, index, &blocks, object_instances, rust),
        };
        let Some((name, arguments, after)) = application else {
            continue;
        };
        let arity = blocks
            .get(&name)
            .map(|block| block.names.len())
            .or_else(|| object_instances.get(&name)?.first().map(Vec::len))
            .expect("a use names a generic resource");
        if arity != arguments.len() {
            return Err(error_at(
                &source[index].1,
                format!(
                    "the generic {} `{name}` takes {arity} type arguments",
                    blocks.get(&name).map_or("resource", Block::kind)
                ),
            ));
        }
        let containing = starts
            .range(..=index)
            .next_back()
            .filter(|(_, (_, block))| index < block.end);
        if typed.is_none()
            && let Some(block) = blocks.get(&name)
        {
            block.check_arguments(
                &name,
                &arguments,
                containing.map(|(_, (_, owner))| *owner),
                |_, argument| {
                    let copy = match &frontend {
                        Frontend::Rust(keys) => {
                            super::rust_syntax::rust_scalar_type(argument).is_some()
                                || (containing.is_none() && keys.contains(argument))
                        }
                        Frontend::Cpp => cpp_concrete(argument),
                        Frontend::Click(_) => unreachable!("already checked typed uses"),
                    };
                    copy.then_some(Requirement::Copy)
                },
                &source[index].1,
            )?;
            block.record_uses(
                &source[index].1,
                &arguments,
                containing.map(|(_, (_, owner))| *owner),
                &mut requirements,
                |i| {
                    let arg = &arguments[i];
                    let ty = if rust {
                        super::rust_syntax::rust_scalar_type(arg)
                    } else {
                        match arg.as_str() {
                            "bool" | "Bool" => Some(InterfaceType::Bool),
                            "float" => Some(InterfaceType::Float32),
                            "double" => Some(InterfaceType::Float64),
                            "int128" => Some(InterfaceType::Int128),
                            "uint128" => Some(InterfaceType::UInt128),
                            _ => crate::languages::c::integer_specifiers::parse(
                                arg.split_whitespace(),
                                None,
                            )
                            .ok()
                            .flatten()
                            .filter(|(_, n)| *n == arg.split_whitespace().count())
                            .map(|(ty, _)| ty),
                        }
                    };
                    ty.map(ClickType::Program).ok_or_else(|| {
                        error_at(
                            &source[index].1,
                            format!("resource `{name}` lacks bound evidence for `{arg}`"),
                        )
                    })
                },
            )?;
        }
        if containing.is_none()
            && let Some(local) = instances.get_mut(&name)
        {
            local.insert(arguments.clone());
        }
        uses.insert(index, (name, arguments, after));
    }
    // A body's use of a generic resource is at the instance's arguments,
    // so each instance written may need another, until none is new.
    let name_instance = |name: &str, arguments: &[String]| {
        if typed.is_some() {
            format!("{name}<{}>", arguments.join(", "))
        } else {
            instance_name(name, arguments, object_instances.contains_key(name))
        }
    };
    let templates = composition::templates(&source, &blocks, &uses)?;
    let mut resolved = BTreeMap::new();
    let mut pending = instances
        .iter()
        .flat_map(|(name, lists)| lists.iter().map(move |list| (name.clone(), list.clone())))
        .collect::<Vec<_>>();
    while let Some((name, arguments)) = pending.pop() {
        let block = &blocks[&name];
        let mut body = BTreeMap::new();
        for (at, (used, _, after)) in uses.range(block.start..block.end) {
            let used_arguments = templates[at]
                .iter()
                .map(|arg| arg.apply(&arguments, rust, &source[*at].1))
                .collect::<Result<Vec<_>, _>>()?;
            body.insert(*at, (name_instance(used, &used_arguments), *after));
            if let Some(local) = instances.get_mut(used)
                && local.insert(used_arguments.clone())
            {
                pending.push((used.clone(), used_arguments));
            }
        }
        resolved
            .entry(name)
            .or_insert_with(BTreeMap::new)
            .insert(arguments, body);
    }
    let mut output = Vec::with_capacity(source.len());
    let mut moved = BTreeSet::new();
    let mut index = 0;
    while index < source.len() {
        if written.contains(&index) {
            moved.insert(output.len());
        }
        crate::instrumentation::record_deterministic_work(1);
        if let Some(&(name, block)) = starts.get(&index) {
            if block.signature_end.is_some() && instances[name].is_empty() {
                return Err(error_at(
                    &source[index].1,
                    format!("callback contract `{name}` needs a concrete application"),
                ));
            }
            for arguments in &instances[name] {
                // Forward under the actual binder spelling, including
                // fresh names and reordered or repeated parameters.
                if !block.traits.is_empty() {
                    let mut scope = TypeBounds::new();
                    for (param, arg) in block.names.iter().zip(arguments) {
                        if let Some(required) = block.traits.get(param)
                            && (if typed.is_some() {
                                free.contains(arg)
                            } else {
                                !concrete(arg)
                            })
                        {
                            scope
                                .entry(arg.clone())
                                .or_default()
                                .extend(required.iter().cloned());
                        }
                    }
                    if !scope.is_empty() {
                        requirements
                            .scopes
                            .insert(name_instance(name, arguments), scope);
                    }
                }
                output.extend(instance(
                    &source,
                    block,
                    name,
                    arguments,
                    &resolved[name][arguments],
                    &|word| {
                        if typed.is_some() {
                            !free.contains(word)
                        } else {
                            concrete(word)
                        }
                    },
                    &name_instance,
                )?);
            }
            index = block.end;
            continue;
        }
        if let Some((name, arguments, after)) = uses.get(&index) {
            output.push((
                Token::Ident(name_instance(name, arguments)),
                source[index].1.clone(),
            ));
            index = *after;
            continue;
        }
        output.push(source[index].clone());
        index += 1;
    }
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, moved, requirements))
}

/// The generic `resource` block at `start`, with its name, when it has a
/// type parameter list of abstract types, `<T>` or `<T: Copy>`.
fn block_at(
    source: &[Spanned],
    start: usize,
    concrete: fn(&str) -> bool,
    rust: bool,
) -> Result<Option<(String, Block)>, ClickError> {
    let callback = is_ident(source.get(start), "contract");
    if callback && !matches!(source.get(start + 1), Some((Token::Ident(_), _))) {
        return Ok(None);
    }
    let name_at = start + 1 + usize::from(callback);
    let Some((Token::Ident(name), _)) = source.get(name_at) else {
        return Ok(None);
    };
    let open = name_at + 1;
    if source.get(open).map(|(token, _)| token) != Some(&Token::LessThan) {
        return Ok(None);
    }
    let position = &source[start].1;
    let close = matching(source, open)
        .ok_or_else(|| error_at(position, "unterminated resource type parameters"))?;
    let mut names = Vec::new();
    let mut bounds = BTreeMap::new();
    let mut traits = TypeBounds::new();
    let mut at = open + 1;
    let invalid = || {
        error_at(
            position,
            "expected distinct resource type parameters such as `<T>`, `<T: Copy>` or `<T: TrivialDrop>`",
        )
    };
    loop {
        let Token::Ident(parameter) = &source[at].0 else {
            return Err(invalid());
        };
        if concrete(parameter) {
            return Err(invalid());
        }
        at += 1;
        let mut bound = None;
        if source[at].0 == Token::Colon {
            at += 1;
            let mut seen = BTreeSet::new();
            loop {
                let Token::Ident(word) = &source[at].0 else {
                    return Err(invalid());
                };
                if !seen.insert(word) {
                    return Err(invalid());
                }
                match word.as_str() {
                    "Copy" => bound = Some(Requirement::Copy),
                    "TrivialDrop" => {
                        bound.get_or_insert(Requirement::TrivialDrop);
                    }
                    // Preserve the existing Rust annotation. Clone alone
                    // supplies neither permission, as on a function head.
                    "Clone" if rust => {}
                    "Clone" => return Err(invalid()),
                    _ => {
                        traits
                            .entry(parameter.clone())
                            .or_default()
                            .insert(word.clone());
                    }
                }
                at += 1;
                if source[at].0 != Token::Plus {
                    break;
                }
                at += 1;
            }
        }
        if bounds.insert(parameter.clone(), bound).is_some() {
            return Err(invalid());
        }
        names.push(parameter.clone());
        if at == close {
            break;
        }
        if source[at].0 != Token::Comma {
            return Err(invalid());
        }
        at += 1;
    }
    if source.get(close + 1).map(|(token, _)| token) != Some(&Token::LParen) {
        return Err(error_at(
            position,
            "expected `(` after a resource's type parameters",
        ));
    }
    let unterminated = || error_at(position, "unterminated `resource` block");
    let parameters_end = matching(source, close + 1).ok_or_else(unterminated)?;
    let end = match source.get(parameters_end + 1).map(|(token, _)| token) {
        Some(Token::LBrace) => matching(source, parameters_end + 1).ok_or_else(unterminated)? + 1,
        Some(Token::Semicolon)
            if !callback && start > 0 && is_ident(source.get(start - 1), "abstract") =>
        {
            parameters_end + 2
        }
        _ => return Err(error_at(position, "expected a generic resource's body")),
    };
    Ok(Some((
        name.clone(),
        Block {
            family: name.clone(),
            start,
            name_at,
            signature_end: callback.then_some(parameters_end),
            end,
            close,
            names,
            bounds,
            traits,
            click_syntax: false,
        },
    )))
}

/// The names of the type parameters between `<` at `open` and `>` at
/// `close`, when each is abstract: a name bound by `Copy` and `Clone` only.
pub(super) fn abstract_parameters(
    source: &[Spanned],
    open: usize,
    close: usize,
    concrete: fn(&str) -> bool,
) -> Option<Vec<String>> {
    let mut names = Vec::new();
    let mut at = open + 1;
    while at < close {
        let Some((Token::Ident(name), _)) = source.get(at) else {
            return None;
        };
        if concrete(name) {
            return None;
        }
        names.push(name.clone());
        at += 1;
        if source[at].0 == Token::Colon {
            at += 1;
            while at < close && source[at].0 != Token::Comma {
                if !is_ident(source.get(at), "Copy")
                    && !is_ident(source.get(at), "Clone")
                    && source[at].0 != Token::Plus
                {
                    return None;
                }
                at += 1;
            }
        }
        if at < close && source[at].0 == Token::Comma {
            at += 1;
        }
    }
    Some(names)
}

/// A use of a generic resource at `index`, `cell<i32>(`, with the resource,
/// its type arguments and the index after its `>`. An argument may be a path,
/// `boxed::Cell`, when `paths`: a language whose concrete arguments include
/// its types' paths. C++ has none, and each integer argument takes its Clang
/// name (`cpp_integer`).
fn use_at(
    source: &[Spanned],
    index: usize,
    blocks: &BTreeMap<String, Block>,
    object_instances: &BTreeMap<String, BTreeSet<Vec<String>>>,
    paths: bool,
) -> Option<(String, Vec<String>, usize)> {
    let (Token::Ident(name), _) = source.get(index)? else {
        return None;
    };
    if let Some(block) = blocks.get(name) {
        if index == block.name_at {
            return None;
        }
    } else if !object_instances.contains_key(name) {
        return None;
    }
    if source.get(index + 1)?.0 != Token::LessThan {
        return None;
    }
    if paths && !object_instances.contains_key(name) {
        // Parse the same nested types (and paired closing brackets) as
        // type-resource uses. Retain their source spelling for substitution.
        let mut at = index + 2;
        let mut pending = 0;
        let mut arguments = Vec::new();
        loop {
            let ty = super::rust_type_resources::type_at(source, &mut at, &mut pending)?;
            arguments.push(crate::languages::rust::names::contract_type_argument(&ty).into_owned());
            if pending > 0 {
                break;
            }
            at += 1;
            match source.get(at - 1)?.0 {
                Token::Comma => {}
                Token::GreaterThan => break,
                _ => return None,
            }
        }
        return (source.get(at)?.0 == Token::LParen).then(|| (name.clone(), arguments, at));
    }
    let close = matching(source, index + 1)?;
    if source.get(close + 1)?.0 != Token::LParen {
        return None;
    }
    // Each argument is its words, `unsigned int` in C++, or a path,
    // `boxed::Cell`, whose segments `::` joins.
    let mut arguments = Vec::new();
    let mut argument = String::new();
    let mut joined = false;
    for (token, _) in &source[index + 2..close] {
        match token {
            Token::Ident(word) => {
                if !argument.is_empty() && !joined {
                    argument.push(' ');
                }
                argument.push_str(word);
                joined = false;
            }
            Token::ColonColon if paths && !argument.is_empty() && !joined => {
                argument.push_str("::");
                joined = true;
            }
            Token::Comma if !argument.is_empty() && !joined => {
                arguments.push(std::mem::take(&mut argument))
            }
            _ => return None,
        }
    }
    if argument.is_empty() || joined {
        return None;
    }
    arguments.push(argument);
    if !paths {
        for argument in &mut arguments {
            if let Some(integer) = cpp_integer(argument) {
                *argument = integer.to_string();
            }
        }
    }
    Some((name.clone(), arguments, close + 1))
}

/// A value name in a resource is independent of its type binder.
/// Substitute annotations and explicit type arguments, preserving fields,
/// term variables and constructor patterns.
fn click_type_position(source: &[Spanned], at: usize) -> bool {
    match source[at - 1].0 {
        Token::Colon | Token::Arrow => true,
        Token::LessThan | Token::Comma => matches!(
            source.get(at + 1).map(|s| &s.0),
            Some(Token::Comma | Token::GreaterThan | Token::ShiftRight | Token::Star)
        ),
        Token::LParen if at >= 2 => {
            is_ident(source.get(at - 2), "sizeof") || is_ident(source.get(at - 2), "alignof")
        }
        _ => is_ident(source.get(at - 1), "as"),
    }
}

/// The generic resource `block`, `name`, written out at `arguments`: its
/// parameters and body with each type parameter read as its argument, and
/// its abstract arguments bound. The instance name occupies a single token.
fn instance(
    source: &[Spanned],
    block: &Block,
    name: &str,
    arguments: &[String],
    uses: &BTreeMap<usize, (String, usize)>,
    concrete: &impl Fn(&str) -> bool,
    name_instance: &impl Fn(&str, &[String]) -> String,
) -> Result<Vec<Spanned>, ClickError> {
    let position = source[block.start].1.clone();
    let substitution = block
        .names
        .iter()
        .zip(arguments)
        .collect::<BTreeMap<_, _>>();
    let substituted = |word: &String| -> String {
        substitution
            .get(word)
            .map_or(word, |argument| argument)
            .clone()
    };
    let mut tokens = source[block.start..block.name_at].to_vec();
    if block.signature_end.is_some()
        && let Token::Ident(result) = &mut tokens[1].0
    {
        *result = substituted(result);
    }
    tokens.push((
        Token::Ident(name_instance(name, arguments)),
        position.clone(),
    ));
    let mut abstract_arguments = BTreeSet::new();
    let mut replacements = BTreeMap::new();
    for (parameter, argument) in &substitution {
        let (spelling, _) = tokenizer::tokenize(argument, None)
            .map_err(|_| error_at(&position, format!("invalid type argument `{argument}`")))?;
        // In Option<Box<T>> the only free parameter is T. Neither a
        // constructor nor any segment of a crate path is a parameter.
        if argument.contains(['<', '(']) {
            for at in 0..spelling.len() {
                if let Some(word) = composition::leaf(&spelling, at)
                    && !concrete(word)
                {
                    abstract_arguments.insert(word.clone());
                }
            }
        } else if !concrete(argument) {
            abstract_arguments.insert((*argument).clone());
        }
        replacements.insert(*parameter, spelling);
    }
    if !abstract_arguments.is_empty() {
        tokens.push((Token::LessThan, position.clone()));
        for (at, argument) in abstract_arguments.into_iter().enumerate() {
            if at > 0 {
                tokens.push((Token::Comma, position.clone()));
            }
            tokens.push((Token::Ident(argument), position.clone()));
        }
        tokens.push((Token::GreaterThan, position));
    }
    let mut index = block.close + 1;
    while index < block.end {
        // A use of a generic resource in the body is at the substituted
        // arguments.
        if let Some((child, after)) = uses.get(&index) {
            tokens.push((Token::Ident(child.clone()), source[index].1.clone()));
            index = *after;
            continue;
        }
        match &source[index] {
            (Token::Ident(word), position)
                if replacements.contains_key(word)
                    && (!block.click_syntax
                        || click_type_position(source, index)
                        || (block.signature_end.is_some_and(|end| index < end)
                            && matches!(source[index - 1].0, Token::LParen | Token::Comma))) =>
            {
                tokens.extend(
                    replacements[word]
                        .iter()
                        .cloned()
                        .map(|token| (token, position.clone())),
                );
            }
            spanned => tokens.push(spanned.clone()),
        }
        index += 1;
    }
    Ok(tokens)
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/generic_resources/tests.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_arguments_of_a_nested_loan_are_not_type_parameters() {
        let source = "abstract resource loan<V, T>(p: *mut T, v: V); \
                      owns loan<Vec<u64>, u64>(p, v);";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (tokens, _, _, _) = expand_generic_resources(
            tokens,
            positions,
            BTreeSet::new(),
            Frontend::Rust(&BTreeSet::new()),
            &BTreeMap::new(),
        )
        .unwrap();
        assert!(tokens.windows(3).any(|window| matches!(window,
            [Token::Ident(keyword), Token::Ident(instance), Token::LParen]
                if keyword == "resource" && instance == "loan<Vec<usize>, u64>"
        )));
    }

    #[test]
    fn resource_bounds_check_each_forwarding_edge_before_specialization() {
        let source = "abstract resource leaf<A: TrivialDrop, B: Copy>();
                      resource parent<T: Copy, U: TrivialDrop>() { owns leaf<U, T>(); }
                      contract void Use() { owns parent<int32, Option<Integer>>(); }";
        parse(source).unwrap();
        for (from, to, expected) in [
            ("leaf<U, T>", "leaf<T, U>", "U: Copy"),
            ("U: TrivialDrop", "U", "U: TrivialDrop"),
            ("T: Copy", "T: TrivialDrop", "T: Copy"),
            (
                "int32, Option<Integer>",
                "Option<Integer>, int32",
                "Option<Integer>: Copy",
            ),
        ] {
            let error = parse(&source.replace(from, to)).unwrap_err();
            assert!(error.message().contains(expected), "{error}");
        }
    }

    #[test]
    fn imported_resource_bounds_use_the_source_language_and_the_enclosing_binder() {
        let keys = BTreeSet::from(["T".to_owned()]);
        let check = |source: &str, frontend| {
            let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
            expand_generic_resources(
                tokens,
                positions,
                BTreeSet::new(),
                frontend,
                &BTreeMap::new(),
            )
            .map(|_| ())
        };
        for (bound, ty) in [("Copy", "T"), ("TrivialDrop", "u32"), ("TrivialDrop", "T")] {
            let source = format!("abstract resource cap<X: {bound}>(); owns cap<{ty}>();");
            check(&source, Frontend::Rust(&keys)).unwrap();
            let error = check(&source, Frontend::Cpp).unwrap_err();
            assert!(
                error.message().contains(&format!("{ty}: {bound}")),
                "{error}"
            );
        }
        for (source, expected) in [
            (
                "abstract resource cap<X: Copy>(); resource outer<T>() { owns cap<T>(); }",
                "T: Copy",
            ),
            (
                "abstract resource cap<X: Copy>(); resource outer<T: Clone>() { owns cap<T>(); }",
                "T: Copy",
            ),
            (
                "abstract resource cap<X: TrivialDrop>(); owns cap<Option<Box<u32>>>();",
                "TrivialDrop",
            ),
            (
                "abstract resource cap<X: Copy>(); owns cap<crate::Owner>();",
                "Copy",
            ),
        ] {
            let error = check(source, Frontend::Rust(&keys)).unwrap_err();
            assert!(error.message().contains(expected), "{error}");
        }
    }

    #[test]
    fn one_cpp_integer_type_names_one_instance() {
        let source = "resource cells<T: TrivialDrop>(p: T*) {} \
                      owns cells<int>(p); owns cells<int32>(p); owns cells<int32_t>(p); \
                      owns cells<unsigned>(p); owns cells<uint32>(p); owns cells<double>(p);";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (tokens, _, _, _) = expand_generic_resources(
            tokens,
            positions,
            BTreeSet::new(),
            Frontend::Cpp,
            &BTreeMap::new(),
        )
        .unwrap();
        // Each instance's own definition names it once more.
        for (name, occurrences) in [
            ("cells<T>", 1),
            ("cells<int>", 4),
            ("cells<unsigned int>", 3),
            ("cells<double>", 2),
        ] {
            let token = Token::Ident(name.into());
            let found = tokens.iter().filter(|other| **other == token).count();
            assert_eq!(found, occurrences, "{name}");
        }
    }

    #[test]
    fn generic_resource_names_use_the_written_type_arguments() {
        let source = "resource nodes<T>(p: *mut T) {} \
                      resource nodes_A1_T(p: i32) {} \
                      owns nodes<T>(p); owns nodes<i32>(p);";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (tokens, _, _, _) = expand_generic_resources(
            tokens,
            positions,
            BTreeSet::new(),
            Frontend::Rust(&BTreeSet::new()),
            &BTreeMap::new(),
        )
        .unwrap();
        for (name, occurrences) in [("nodes<T>", 2), ("nodes<i32>", 2), ("nodes_A1_T", 1)] {
            let token = Token::Ident(name.into());
            assert_eq!(
                tokens
                    .iter()
                    .filter(|candidate| **candidate == token)
                    .count(),
                occurrences,
                "{name}"
            );
        }

        assert_eq!(
            instance_name("nodes", &["unsigned long".into(), "int".into()], false),
            "nodes<unsigned long, int>"
        );
        let trait_family = "__rust_q_I6_shapes_I5_Shape_I6_object";
        assert_eq!(
            instance_name(trait_family, &["T".into()], true),
            format!("{trait_family}_A1_T")
        );
    }

    #[test]
    fn click_resource_parameters_do_not_capture_values_or_datatypes() {
        let source = "spec enum T { One, Two }
            resource cell<T>(T: T*) { owns *T; }
            resource Option<A>() { field model: Option<A>; }
            contract void Use(int32* p) { owns cell<int32>(p); owns x: Option<T>(); }";
        let file = parse(source).unwrap();
        let slot = file
            .resource_definitions()
            .iter()
            .find(|d| d.name() == "Option<T>")
            .unwrap();
        let ClickType::Algebraic(model) = slot.fields()[0].click_type() else {
            panic!()
        };
        assert!(matches!(&model.arguments[..], [ClickType::Algebraic(ty)] if ty.name == "T"));
    }

    #[test]
    fn click_resource_arguments_are_checked_even_for_a_phantom_type() {
        for (source, reason) in [
            ("abstract resource cap<T, T>();", "distinct"),
            ("abstract resource cap<T: Clone>();", "TrivialDrop"),
            (
                "abstract resource cap<T>(); contract void C() { owns cap<T>(); }",
                "unknown type `T`",
            ),
            (
                "abstract resource cap<T>(); contract void C() { owns cap<Integer, Integer>(); }",
                "takes 1 type",
            ),
            (
                "abstract resource cap<T>(); contract void C() { owns cap<Option<Integer, Integer>>(); }",
                "expects 1",
            ),
            (
                "resource cap<T>(p: T*) { owns *p; } contract void C(uint32* q) { owns cap<int32>(q); }",
                "expects int32*",
            ),
        ] {
            let error = parse(source).expect_err(source);
            assert!(error.message().contains(reason), "{source}: {error}");
        }
    }

    #[test]
    fn click_option_payload_is_typed_and_transferred_once() {
        let example = include_str!("../../../mdtests/generic_option_resource.click");
        for (original, mutation, expected) in [
            (
                "requires s.model == Option<Option<Integer>>::Some(Option<Integer>::None);",
                "requires s.model == Option<Option<Integer>>::None;",
                "payload<Option<Integer>>()",
            ),
            (
                "consumes s: slot<Option<Integer>>();",
                "consumes s: slot<Option<Integer>>(); produces payload<Option<Integer>>();",
                "payload<Option<Integer>>()",
            ),
            (
                "consumes payload<Option<Integer>>();",
                "consumes payload<Integer>();",
                "payload<Integer>()",
            ),
        ] {
            let source = example.replace(original, mutation);
            assert_ne!(source, example);
            let error =
                crate::surface::verify_c_sources(&source, &[]).expect_err("invalid transfer");
            let report = error.report();
            assert!(
                report.contains("missing resource") && report.contains(expected),
                "{report}"
            );
        }
    }
}
