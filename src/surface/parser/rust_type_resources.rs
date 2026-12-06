//! The type resources a Rust sidecar names, written into its tokens after
//! its derived authority.
//!
//! A type resource is the resource a value of a type holds, found from the
//! type alone, the same way at every type:
//!
//! - a type the library declares, such as `type Box<T> { owns allocation(self,
//!   sizeof(T)); owns *self; owns T(*self); }`, holds that declaration's
//!   clauses at its arguments, whatever they are: `Box<u32>`,
//!   `Box<Box<u32>>` or `Box<Wrap<T>>`;
//! - a type parameter not bound by `Copy` holds its abstract resource,
//!   `T(v)`; a scalar, or a struct with no parameter-typed field, owns
//!   nothing;
//! - a generic struct holds what its parameter-typed fields' values hold,
//!   `Wrap<T>(w)` being `T(w.value)`;
//! - an option of a box, stored as the box's address or null, holds the
//!   box's resource when it is `Some`.
//!
//! A sidecar names a type resource as that type applied to a value,
//! `unfold(Option<Box<box_fields::Cell>>(self.slot))`, and each declared
//! instance it names is defined once from the library's clauses. Holding a
//! struct field that holds a box, `owns self.slot;`, holds the box's
//! resource too, with the clause's own access.
//!
//! Every other token is kept, with its position.

use super::rust_reference_authority::{inherent_impl_at, path_type_name};
use super::rust_trait_objects::{Spanned, is_ident, matching};
use super::*;
use crate::languages::interface::RecordLayout;

/// The type resource of a box of the struct `record`, or of an option of
/// one: its resource name.
fn resource_name(record: &str, optional: bool) -> String {
    use crate::languages::rust::names::push_type_argument;

    let mut boxed = String::from("Box");
    push_type_argument(&mut boxed, record);
    if optional {
        let mut option = String::from("Option");
        push_type_argument(&mut option, &boxed);
        option
    } else {
        boxed
    }
}

/// The sidecar's type parameters.
struct TypeParameters {
    /// Every name a function or `impl` head declares as a type parameter.
    declared: BTreeSet<String>,
    /// Those its functions bound by `Copy`, whose values own nothing.
    copy: BTreeSet<String>,
}

/// The type parameters the sidecar's function and `impl` heads declare, and
/// those bound by `Copy`. Click names a type parameter by its name alone, so
/// a name is `Copy` in every function or in none. A written library
/// instance's head, `extern fn Box::new<T>`, declares its parameters but
/// bounds nothing and is not read for `Copy`.
fn type_parameters(source: &[Spanned]) -> Result<TypeParameters, ClickError> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let mut copy = BTreeMap::<String, SourcePosition>::new();
    let mut owning = BTreeMap::<String, SourcePosition>::new();
    let mut declared = BTreeSet::<String>::new();
    for index in 0..source.len() {
        let external = index > 0 && is_ident(source.get(index - 1), "extern");
        let open = if is_ident(source.get(index), "fn") {
            // `fn path::name<...>(`: the list after the path.
            let mut at = index + 1;
            while matches!(token(at), Some(Token::Ident(_) | Token::ColonColon)) {
                at += 1;
            }
            at
        } else if is_ident(source.get(index), "impl") {
            index + 1
        } else {
            continue;
        };
        if token(open) != Some(&Token::LessThan) {
            continue;
        }
        let Some(close) = matching(source, open) else {
            continue;
        };
        let mut at = open + 1;
        while at < close {
            let Some((Token::Ident(name), position)) = source.get(at) else {
                at += 1;
                continue;
            };
            // A written instance's head names its concrete arguments, `u32`
            // or a box's instance name `Box_A3_u32`: types, not parameters.
            if concrete_type_name(name) {
                at += 1;
                while at < close && token(at) != Some(&Token::Comma) {
                    at += 1;
                }
                if token(at) == Some(&Token::Comma) {
                    at += 1;
                }
                continue;
            }
            declared.insert(name.clone());
            let mut bounded_copy = false;
            at += 1;
            if token(at) == Some(&Token::Colon) {
                at += 1;
                while at < close && token(at) != Some(&Token::Comma) {
                    bounded_copy |= is_ident(source.get(at), "Copy");
                    at += 1;
                }
            }
            if external {
                // Read for its declared names only.
            } else if bounded_copy {
                copy.insert(name.clone(), position.clone());
            } else {
                owning.insert(name.clone(), position.clone());
            }
            if token(at) == Some(&Token::Comma) {
                at += 1;
            }
        }
    }
    if let Some((name, position)) = owning.iter().find(|(name, _)| copy.contains_key(*name)) {
        return Err(super::rust_trait_objects::error_at(
            position,
            format!(
                "type parameter `{name}` is `Copy` in one function and not in another; Click \
                 names a type parameter by its name, so give the two different names"
            ),
        ));
    }
    Ok(TypeParameters {
        declared,
        copy: copy.into_keys().collect(),
    })
}

/// Whether `name` names a type, not a type parameter: a Rust scalar, a
/// crate path, or an instance written with its type arguments, the box's
/// `Box_A3_u32`.
fn concrete_type_name(name: &str) -> bool {
    super::rust_syntax::rust_scalar_type(name).is_some()
        || name.starts_with("__rust_q")
        || !split_type(name).1.is_empty()
}

/// A type's importer name as its base and its type arguments: `Box_A3_u32`
/// is `Box` at `[u32]`, a crate struct's instance
/// `__rust_q_I14_owned_generics_I4_Wrap_A1_T` its path at `[T]`. A name
/// without arguments is itself, with none.
fn split_type(name: &str) -> (String, Vec<String>) {
    if name.starts_with("__rust_q") {
        return crate::languages::rust::names::split_type_arguments(name);
    }
    // The first `_A` whose arguments decode to the end of the name.
    let mut search = 0;
    while let Some(found) = name[search..].find("_A") {
        let at = search + found;
        if at > 0
            && let Some(arguments) =
                crate::languages::rust::names::instance_type_arguments(name, &name[..at])
        {
            return (name[..at].to_string(), arguments);
        }
        search = at + 2;
    }
    (name.to_string(), Vec::new())
}

/// The type spelled at `*at`, `T`, `u32`, `m::Cell`, `Box<u32>` or
/// `m::Wrap<Box<T>>`, as the importer names it, `m::Wrap<Box<T>>` as its
/// path with each argument's name appended (`push_type_argument`). A `>>`
/// closes two argument lists: `pending` counts those it closed beyond the
/// innermost one.
fn type_at(source: &[Spanned], at: &mut usize, pending: &mut usize) -> Option<String> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    let start = *at;
    if !matches!(token(*at), Some(Token::Ident(_))) {
        return None;
    }
    *at += 1;
    while token(*at) == Some(&Token::ColonColon) && matches!(token(*at + 1), Some(Token::Ident(_)))
    {
        *at += 2;
    }
    let path = source[start..*at]
        .iter()
        .map(|(token, _)| token.clone())
        .collect::<Vec<_>>();
    let mut name = path_type_name(&path)?;
    if token(*at) == Some(&Token::LessThan) {
        *at += 1;
        loop {
            crate::instrumentation::record_deterministic_work(1);
            let argument = type_at(source, at, pending)?;
            crate::languages::rust::names::push_type_argument(&mut name, &argument);
            // An inner `>>` closed this list too.
            if *pending > 0 {
                *pending -= 1;
                break;
            }
            match token(*at)? {
                Token::Comma => *at += 1,
                Token::GreaterThan => {
                    *at += 1;
                    break;
                }
                Token::ShiftRight => {
                    *at += 1;
                    *pending += 1;
                    break;
                }
                _ => return None,
            }
        }
    }
    Some(name)
}

/// What a value of a type owns (`design/abstract-types.md`, section 3).
#[derive(Clone, Debug, Eq, PartialEq)]
enum Owned {
    /// Nothing: a scalar, a `Copy` type parameter, or a crate struct.
    Nothing,
    /// A type parameter's abstract type resource, `T(v)`.
    Abstract(String),
    /// A type the library declares a type resource for, `type Box<T>`: that
    /// resource at the type's arguments, named as the type is.
    Declared(String),
    /// An option of a box, stored as the box's address or null: the box's
    /// resource when it is not null.
    OptionBox(String),
    /// An instance of a generic crate struct: what each field's value owns,
    /// `Wrap<T>(w)` being `T(w.value)`.
    Fields(Vec<(String, Owned)>),
}

/// The types a sidecar names, and what their values own.
struct Types<'a> {
    struct_layouts: &'a BTreeMap<String, RecordLayout>,
    generics: GenericLayouts<'a>,
    parameters: TypeParameters,
    /// The resources the sidecar declares, which a type's name never
    /// shadows.
    declared: BTreeSet<String>,
}

impl Types<'_> {
    /// What a value of the type named `name` owns; `None` for a name that
    /// is not a type.
    fn owned(&self, name: &str) -> Option<Owned> {
        crate::instrumentation::record_deterministic_work(1);
        if self.declared.contains(name) {
            return None;
        }
        if super::rust_syntax::rust_scalar_type(name).is_some() {
            return Some(Owned::Nothing);
        }
        if self.parameters.declared.contains(name) {
            return Some(if self.parameters.copy.contains(name) {
                Owned::Nothing
            } else {
                Owned::Abstract(name.to_string())
            });
        }
        let (base, arguments) = split_type(name);
        if !arguments.is_empty() {
            if super::rust_reference_authority::declares_type_resource(&base) {
                return Some(Owned::Declared(name.to_string()));
            }
            if base == "Option"
                && let [boxed] = arguments.as_slice()
                && super::rust_reference_authority::declares_type_resource(&split_type(boxed).0)
            {
                return Some(Owned::OptionBox(name.to_string()));
            }
            if let Some((own, generic)) = self.generics.get(&base)
                && own.len() == arguments.len()
            {
                // A struct holding a box, a list's node, owns what its box
                // owns in turn, a recursive resource that is not derived
                // yet: its sidecar states it.
                if generic
                    .fields()
                    .values()
                    .any(|field| field.boxed().is_some() || field.interface_type().is_pointer())
                {
                    return Some(Owned::Nothing);
                }
                let mut fields = Vec::new();
                for (field, layout) in generic.fields_in_order() {
                    let InterfaceType::Parameter(parameter) = layout.interface_type() else {
                        continue;
                    };
                    let index = own.iter().position(|name| name == parameter.term_name())?;
                    let owned = self.owned(&arguments[index])?;
                    if owned != Owned::Nothing {
                        fields.push((field.to_string(), owned));
                    }
                }
                return Some(if fields.is_empty() {
                    Owned::Nothing
                } else {
                    Owned::Fields(fields)
                });
            }
        }
        self.struct_layouts
            .contains_key(name)
            .then_some(Owned::Nothing)
    }

    /// The type parameters `name` is written at, `T` of `Box<Wrap<T>>`, in
    /// order.
    fn parameters_of(&self, name: &str, found: &mut Vec<String>) {
        if self.parameters.declared.contains(name) {
            if !found.iter().any(|known| known == name) {
                found.push(name.to_string());
            }
            return;
        }
        for argument in split_type(name).1 {
            self.parameters_of(&argument, found);
        }
    }
}

/// A clause or a term that names what a value of a type owns, `consumes
/// Box<u32>(b);` or `unfold(Box<u32>(b))`, written as the resources that
/// type's value holds.
struct Writer<'a> {
    types: Types<'a>,
    /// The resource instances named, each defined once, and those still to
    /// define.
    defined: BTreeSet<String>,
    pending: Vec<(String, Owned)>,
    /// The type parameters whose abstract type resource, `T(v)`, is named.
    abstract_owners: BTreeSet<String>,
}

impl Writer<'_> {
    /// The resource that names what `owned` owns, `Box_A3_u32` or `T`, noted
    /// to be defined; `None` for one no single resource names.
    fn resource(&mut self, owned: &Owned) -> Option<String> {
        match owned {
            Owned::Abstract(parameter) => {
                self.abstract_owners.insert(parameter.clone());
                Some(parameter.clone())
            }
            Owned::Declared(name) | Owned::OptionBox(name) => {
                if self.defined.insert(name.clone()) {
                    self.pending.push((name.clone(), owned.clone()));
                }
                Some(name.clone())
            }
            Owned::Nothing | Owned::Fields(_) => None,
        }
    }

    /// The type application at `index`, `TYPE(`, if it is one whose value
    /// owns something a resource names: what it owns and the index of its
    /// `(`. The head of a declaration, `fn f<T>(`, and a call of a name that
    /// is no type are none.
    fn application(&self, source: &[Spanned], index: usize) -> Option<(Owned, usize)> {
        if index > 0 && matches!(&source[index - 1].0, Token::Dot | Token::ColonColon)
            || index > 0
                && ["fn", "resource", "impl", "type", "struct"]
                    .iter()
                    .any(|keyword| is_ident(source.get(index - 1), keyword))
        {
            return None;
        }
        if !matches!(source[index].0, Token::Ident(_)) {
            return None;
        }
        let mut at = index;
        let mut pending = 0usize;
        let name = type_at(source, &mut at, &mut pending)?;
        if pending != 0 || source.get(at).map(|(token, _)| token) != Some(&Token::LParen) {
            return None;
        }
        Some((self.types.owned(&name)?, at))
    }

    /// Writes `source` to `output`: each clause naming what a type's value
    /// owns as the resources it holds, and each other type application as
    /// the resource that names it. `written` marks the indices of written
    /// function instances' tokens, whose new indices go to `moved`.
    fn write(
        &mut self,
        source: &[Spanned],
        written: &BTreeSet<usize>,
        output: &mut Vec<Spanned>,
        moved: &mut BTreeSet<usize>,
    ) -> Result<(), ClickError> {
        // The receiver of the inherent `impl` block the cursor is in, until
        // its closing brace.
        let mut receiver: Option<(String, usize)> = None;
        let mut index = 0;
        while index < source.len() {
            crate::instrumentation::record_deterministic_work(1);
            if receiver.as_ref().is_some_and(|(_, close)| index > *close) {
                receiver = None;
            }
            if inherent_impl_at(source, index)
                && let Some(open) = (index..source.len()).find(|&at| source[at].0 == Token::LBrace)
                && let Some(close) = matching(source, open)
            {
                // Finding the block's braces reads its header and its body
                // once.
                crate::instrumentation::record_deterministic_work(close - index);
                let path = source[index + 1..open]
                    .iter()
                    .map(|(token, _)| token.clone())
                    .collect::<Vec<_>>();
                receiver = path_type_name(&path).map(|name| (name, close));
            }
            if let Some((some, variant)) = option_box_variant(source, index) {
                if !some {
                    output.push((Token::Number(0), source[index].1.clone()));
                }
                // `Some`'s parenthesized payload is kept.
                index = variant + 1;
                continue;
            }
            if let Some((access, field, record, optional, semicolon)) = owned_box_field(
                source,
                index,
                receiver
                    .as_ref()
                    .and_then(|(name, _)| self.types.struct_layouts.get(name)),
                self.types.struct_layouts,
            ) {
                for (at, token) in source.iter().enumerate().take(semicolon + 1).skip(index) {
                    if written.contains(&at) {
                        moved.insert(output.len());
                    }
                    output.push(token.clone());
                }
                let name = resource_name(&record, optional);
                let owned = if optional {
                    Owned::OptionBox(name)
                } else {
                    Owned::Declared(name)
                };
                let resource = self.resource(&owned).expect("a box's resource");
                let position = source[index].1.clone();
                // The type resource is the value's, so a place owned across
                // the call gives up its entry value's and gets its exit
                // value's.
                let accesses = if access == "owns" {
                    vec!["consumes".to_string(), "produces".to_string()]
                } else {
                    vec![access]
                };
                for access in accesses {
                    for token in [
                        Token::Ident(access.clone()),
                        Token::Ident(resource.clone()),
                        Token::LParen,
                        Token::Ident("self".into()),
                        Token::Dot,
                        Token::Ident(field.clone()),
                        Token::RParen,
                        Token::Semicolon,
                    ] {
                        output.push((token, position.clone()));
                    }
                }
                index = semicolon + 1;
                continue;
            }
            let access = match &source[index].0 {
                Token::Ident(word)
                    if matches!(word.as_str(), "owns" | "views" | "consumes" | "produces") =>
                {
                    Some(word.clone())
                }
                _ => None,
            };
            // A clause, `consumes Wrap<T>(w);`: the resources of what the
            // value owns, each with the clause's access; nothing for a value
            // that owns nothing.
            if let Some(access) = &access
                && let Some((owned, open)) = self.application(source, index + 1)
                && matches!(owned, Owned::Nothing | Owned::Fields(_))
                && let Some(close) = matching(source, open)
                && source.get(close + 1).map(|(token, _)| token) == Some(&Token::Semicolon)
            {
                self.validate(source, index + 1, &owned)?;
                // A value a box holds, `*result`, is read through the box as
                // Rust writes it, `result.value`.
                let value = &source[open + 1..close];
                let value = match value {
                    [(Token::Star, _), pointer @ ..] if matches!(owned, Owned::Fields(_)) => {
                        pointer
                    }
                    _ => value,
                };
                let position = source[index].1.clone();
                let start = output.len();
                let mut leaves = Vec::new();
                leaves_of(&owned, &mut Vec::new(), &mut leaves);
                for (fields, leaf) in leaves {
                    let Some(resource) = self.resource(&leaf) else {
                        continue;
                    };
                    output.push((Token::Ident(access.clone()), position.clone()));
                    output.push((Token::Ident(resource), position.clone()));
                    output.push((Token::LParen, position.clone()));
                    for _ in 0..fields.len() {
                        output.push((Token::LParen, position.clone()));
                    }
                    output.extend(value.iter().cloned());
                    for field in fields {
                        output.push((Token::RParen, position.clone()));
                        output.push((Token::Dot, position.clone()));
                        output.push((Token::Ident(field), position.clone()));
                    }
                    output.push((Token::RParen, position.clone()));
                    output.push((Token::Semicolon, position.clone()));
                }
                if written.contains(&index) {
                    moved.extend(start..output.len());
                }
                index = close + 2;
                continue;
            }
            // A term, `unfold(Box<u32>(b))`: the resource that names it.
            if let Some((owned, open)) = self.application(source, index)
                && matches!(
                    owned,
                    Owned::Abstract(_) | Owned::Declared(_) | Owned::OptionBox(_)
                )
            {
                self.validate(source, index, &owned)?;
                let resource = self.resource(&owned).expect("a resource names it");
                if written.contains(&index) {
                    moved.insert(output.len());
                }
                output.push((Token::Ident(resource), source[index].1.clone()));
                index = open;
                continue;
            }
            if written.contains(&index) {
                moved.insert(output.len());
            }
            output.push(source[index].clone());
            index += 1;
        }
        Ok(())
    }

    /// A declared type's arguments are each a type: `Box<Integer>(b)` is a
    /// type error where it is written.
    fn validate(&self, source: &[Spanned], index: usize, owned: &Owned) -> Result<(), ClickError> {
        let (Owned::Declared(name) | Owned::OptionBox(name)) = owned else {
            return Ok(());
        };
        let mut arguments = split_type(name).1;
        if matches!(owned, Owned::OptionBox(_)) {
            arguments = arguments
                .first()
                .map(|boxed| split_type(boxed).1)
                .unwrap_or_default();
        }
        for argument in arguments {
            if self.types.owned(&argument).is_some() {
                continue;
            }
            let written = crate::languages::rust::names::display_rust_names(&argument);
            return Err(ClickError::new(format!(
                "{}: `{written}` is not a type a box can hold here: a box holds a struct of the \
                 crate, a Rust scalar such as u32, another box, or a type parameter a function \
                 of this file declares",
                source[index].1
            ))
            .with_kind(ClickErrorKind::Type));
        }
        Ok(())
    }

    /// The definition of the resource instance `name`: the library's
    /// clauses for its type at its arguments, each written as the resources
    /// its value owns.
    fn define(
        &mut self,
        name: &str,
        owned: &Owned,
        position: &SourcePosition,
        output: &mut Vec<Spanned>,
    ) -> Result<(), ClickError> {
        let text = |text: String| -> Result<Vec<Token>, ClickError> {
            Ok(tokenizer::tokenize(&text, None)?.0)
        };
        let (base, arguments) = split_type(name);
        let spelled = |argument: &str| {
            crate::languages::rust::names::display_rust_names(argument).into_owned()
        };
        let mut parameters = Vec::new();
        self.types.parameters_of(name, &mut parameters);
        let mut definition = vec![Token::Ident("resource".into()), Token::Ident(name.into())];
        if !parameters.is_empty() {
            definition.extend(text(format!("<{}>", parameters.join(", ")))?);
        }
        let Some(first) = arguments.first() else {
            return Err(ClickError::new(format!("`{name}` names no type argument")));
        };
        // A value of the type is its address, `*mut T`: the box's `self`.
        let pointee = match owned {
            Owned::OptionBox(_) => split_type(first).1.first().cloned().unwrap_or_default(),
            _ => first.clone(),
        };
        definition.extend(text(format!("(p: *mut {}) {{", spelled(&pointee)))?);
        let mut body = Vec::new();
        match owned {
            Owned::OptionBox(_) => {
                let boxed = self
                    .types
                    .owned(first)
                    .and_then(|boxed| self.resource(&boxed))
                    .ok_or_else(|| ClickError::new(format!("`{name}` holds no box")))?;
                body.extend(text(format!("if p != 0 {{ owns {boxed}(p); }}"))?);
            }
            _ => {
                let arguments = arguments
                    .iter()
                    .map(|argument| text(spelled(argument)))
                    .collect::<Result<Vec<_>, _>>()?;
                let clauses = super::rust_reference_authority::type_resource_clauses(
                    &base,
                    &arguments,
                    &[Token::Ident("p".into())],
                )
                .ok_or_else(|| {
                    ClickError::new(format!("the Click library declares no `type {base}`"))
                })?;
                for mut clause in clauses {
                    if clause.last() != Some(&Token::RBrace) {
                        clause.push(Token::Semicolon);
                    }
                    body.extend(clause);
                }
            }
        }
        definition.extend(body.into_iter().collect::<Vec<_>>());
        definition.push(Token::RBrace);
        let source = definition
            .into_iter()
            .map(|token| (token, position.clone()))
            .collect::<Vec<_>>();
        let mut moved = BTreeSet::new();
        self.write(&source, &BTreeSet::new(), output, &mut moved)
    }
}

/// Each resource `owned` holds, with the fields of the value it is reached
/// through, `T` through `value` for `Wrap<T>`.
fn leaves_of(owned: &Owned, fields: &mut Vec<String>, leaves: &mut Vec<(Vec<String>, Owned)>) {
    match owned {
        Owned::Nothing => {}
        Owned::Fields(owned_fields) => {
            for (field, owned) in owned_fields {
                fields.push(field.clone());
                leaves_of(owned, fields, leaves);
                fields.pop();
            }
        }
        leaf => leaves.push((fields.clone(), leaf.clone())),
    }
}

/// The generic crate structs' own layouts, by path: each one's type
/// parameters and its layout at them, for a struct one of whose fields is a
/// value of a type parameter, `Wrap<T>`'s `value`.
type GenericLayouts<'a> = BTreeMap<String, (Vec<String>, &'a RecordLayout)>;

fn generic_layouts(struct_layouts: &BTreeMap<String, RecordLayout>) -> GenericLayouts<'_> {
    struct_layouts
        .iter()
        .filter(|(_, layout)| {
            layout
                .fields()
                .values()
                .any(|field| matches!(field.interface_type(), InterfaceType::Parameter(_)))
        })
        .map(|(name, layout)| {
            let (path, own) = crate::languages::rust::names::split_type_arguments(name);
            (path, (own, layout))
        })
        .collect()
}

/// `Option<Box<R>>::None` or `Option<Box<R>>::Some` at the cursor: whether
/// it is `Some`, and the index of the variant's name. An option of a box is
/// the box's address, or null, so `None` is `0` and `Some(b)` is `(b)`.
fn option_box_variant(source: &[Spanned], index: usize) -> Option<(bool, usize)> {
    let token = |at: usize| source.get(at).map(|(token, _)| token);
    if !(is_ident(source.get(index), "Option")
        && token(index + 1) == Some(&Token::LessThan)
        && is_ident(source.get(index + 2), "Box")
        && token(index + 3) == Some(&Token::LessThan))
    {
        return None;
    }
    // The boxed type may have arguments of its own, `Node<T>`: read to the
    // `>` that closes `Option`.
    let mut at = index + 4;
    let mut depth = 2usize;
    while depth > 0 {
        match token(at)? {
            Token::LessThan => depth += 1,
            Token::GreaterThan => depth -= 1,
            Token::ShiftRight => depth = depth.checked_sub(2)?,
            Token::Ident(_) | Token::ColonColon | Token::Comma => {}
            _ => return None,
        }
        at += 1;
    }
    if token(at) != Some(&Token::ColonColon) {
        return None;
    }
    let some = match token(at + 1) {
        Some(Token::Ident(variant)) if variant == "None" => false,
        Some(Token::Ident(variant)) if variant == "Some" => {
            if token(at + 2) != Some(&Token::LParen) {
                return None;
            }
            true
        }
        _ => return None,
    };
    Some((some, at + 1))
}

/// Whether the struct `record` holds no box of its own: its box's type
/// resource is then its allocation and its bytes. A struct that holds a box,
/// a list's node, needs its own type resource, which is not derived yet.
fn flat_record(record: &str, struct_layouts: &BTreeMap<String, RecordLayout>) -> bool {
    struct_layouts.get(record).is_some_and(|layout| {
        layout
            .fields()
            .values()
            .all(|field| field.boxed().is_none())
    })
}

/// `access self.field;` at the cursor, where the receiver's field holds a
/// box or an option of one: the access, the field, the box's struct and
/// whether it is an option, and the index of the `;`.
fn owned_box_field(
    source: &[Spanned],
    index: usize,
    receiver: Option<&RecordLayout>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
) -> Option<(String, String, String, bool, usize)> {
    let Some((Token::Ident(access), _)) = source.get(index) else {
        return None;
    };
    if !matches!(access.as_str(), "owns" | "views" | "consumes" | "produces") {
        return None;
    }
    let (
        Some((Token::Ident(base), _)),
        Some((Token::Dot, _)),
        Some((Token::Ident(field), _)),
        Some((Token::Semicolon, _)),
    ) = (
        source.get(index + 1),
        source.get(index + 2),
        source.get(index + 3),
        source.get(index + 4),
    )
    else {
        return None;
    };
    if base != "self" {
        return None;
    }
    let boxed = receiver?.field(field)?.boxed()?;
    if !flat_record(&boxed.record, struct_layouts) {
        return None;
    }
    Some((
        access.clone(),
        field.clone(),
        boxed.record.clone(),
        boxed.optional,
        index + 4,
    ))
}

/// Writes each type resource a Rust sidecar names out of the types it names:
/// what a value of each type owns (`Writer`), and a definition of each
/// declared type's resource instance named, from the library's `type`
/// declaration at its arguments. A struct field holding a box gains its
/// box's resource, and an option of a box's `None` is `0`.
pub(super) fn write_type_resources(
    tokens: Vec<Token>,
    positions: Vec<SourcePosition>,
    written: BTreeSet<usize>,
    struct_layouts: &BTreeMap<String, RecordLayout>,
) -> Result<(Vec<Token>, Vec<SourcePosition>, BTreeSet<usize>), ClickError> {
    let source: Vec<Spanned> = tokens.into_iter().zip(positions).collect();
    let mut output: Vec<Spanned> = Vec::with_capacity(source.len());
    let mut moved = BTreeSet::new();
    let declared = source
        .windows(2)
        .filter_map(|pair| match pair {
            [(Token::Ident(keyword), _), (Token::Ident(name), _)] if keyword == "resource" => {
                Some(name.clone())
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    let mut writer = Writer {
        types: Types {
            struct_layouts,
            generics: generic_layouts(struct_layouts),
            parameters: type_parameters(&source)?,
            declared,
        },
        defined: BTreeSet::new(),
        pending: Vec::new(),
        abstract_owners: BTreeSet::new(),
    };
    writer.write(&source, &written, &mut output, &mut moved)?;
    let Some(position) = output.last().map(|(_, position)| position.clone()) else {
        return Ok((Vec::new(), Vec::new(), moved));
    };
    // Each resource instance named is defined, and each one a definition
    // names in turn, a box of a box's inner box.
    while let Some((name, owned)) = writer.pending.pop() {
        writer.define(&name, &owned, &position, &mut output)?;
    }
    // A type parameter's abstract type resource: what a value of it owns,
    // opaque in generic code, which only contracts move.
    for parameter in writer.abstract_owners.difference(&writer.types.declared) {
        output.extend(
            tokenizer::tokenize(
                &format!("abstract resource {parameter}<{parameter}>(v: {parameter});"),
                None,
            )?
            .0
            .into_iter()
            .map(|token| (token, position.clone())),
        );
    }
    let (tokens, positions) = output.into_iter().unzip();
    Ok((tokens, positions, moved))
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/parser/rust_type_resources/tests.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn written(source: &str) -> Result<Vec<Token>, ClickError> {
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        write_type_resources(tokens, positions, BTreeSet::new(), &BTreeMap::new())
            .map(|(tokens, _, _)| tokens)
    }

    // A box holds a struct of the crate, a scalar, another box, or a type
    // parameter some function declares. Any other name, such as Click's
    // `Integer`, is a type error where the box is written, not a type
    // parameter for lowering to refuse.
    #[test]
    fn a_box_of_a_name_no_function_declares_is_a_type_error() {
        let declared = "fn f<T>(b: Box<T>) -> T { consumes Box<T>(b); }\n";
        assert!(written(declared).is_ok());
        let error = written(&format!(
            "{declared}fn g(b: Box<u64>) -> u64 {{\n    consumes Box<Integer>(b);\n}}\n"
        ))
        .unwrap_err();
        assert_eq!(error.kind(), ClickErrorKind::Type, "{error:?}");
        let message = error.to_string();
        assert!(
            message.contains("line 3")
                && message.contains("`Integer` is not a type a box can hold"),
            "{message}"
        );
    }
}
