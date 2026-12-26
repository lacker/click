//! Pure bounds are selected by declaration and normalized logical type.
//! The module linker has already given each visible name a unique owner.
use super::*;
use crate::kernel::AlgebraicValueType;

mod laws;
pub(super) use laws::{check_proofs, validate_laws};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Bound {
    pub parameter: String,
    pub parents: TypeBound,
    pub functions: BTreeSet<String>,
    pub laws: BTreeSet<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Instance {
    pub ty: ClickType,
    pub functions: BTreeMap<String, String>,
    pub laws: BTreeMap<String, String>,
    /// The last local proof obligation in declaration order.
    pub sealed_after: Option<usize>,
    pub at: InstanceSite,
}

// A conflict names both declaration sites. Expanding a proof above an
// instance can move it without changing any binding or proof dependency.
// Retained replay also compares debug forms when renumbering fresh binders.
#[derive(Clone, Default)]
pub(super) struct InstanceSite(pub Option<SourcePosition>);

impl PartialEq for InstanceSite {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}
impl Eq for InstanceSite {}

impl std::fmt::Debug for InstanceSite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("InstanceSite")
    }
}

/// Resource uses are parsed before all local and imported instances are
/// visible. Keep typed arguments until the ordinary bound checks run.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct ResourceBounds {
    pub scopes: BTreeMap<String, TypeBounds>,
    pub uses: Vec<ResourceUse>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ResourceUse {
    pub kind: &'static str,
    pub site: InstanceSite,
    pub family: String,
    pub parameter: String,
    pub argument: ClickType,
    pub owner: Option<String>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Catalog {
    pub resources: ResourceBounds,
    /// The immutable prelude is shared across linked modules.
    standard: Option<std::sync::Arc<Catalog>>,
    proof_order: BTreeMap<String, usize>,
    pub declarations: BTreeMap<String, Bound>,
    pub instances: BTreeMap<String, BTreeMap<AlgebraicValueType, Instance>>,
}

/// A malformed bound or instance declaration is a type error in the source.
fn declaration_error(message: impl Into<String>) -> ClickError {
    ClickError::new(message).with_kind(ClickErrorKind::Type)
}

pub(super) fn builtin(name: &str) -> bool {
    matches!(name, "Packable" | "uintn" | "intn")
}

// These two operations have no Click body or user binding. A native
// format supplies its width directly, including before its laws are proved.
fn native_width(owner: &str, slot: &str) -> bool {
    matches!(owner, "intn" | "uintn") && slot == "bits"
}

impl Catalog {
    pub fn with_resources(resources: ResourceBounds) -> Self {
        Self {
            resources,
            ..Self::default()
        }
    }

    #[cfg(test)]
    pub(super) fn attach_standard_for_test(&mut self, standard: std::sync::Arc<Catalog>) {
        self.standard = Some(standard);
    }

    pub fn is_empty(&self) -> bool {
        self.standard.is_none()
            && self.declarations.is_empty()
            && self.instances.is_empty()
            && self.resources.scopes.is_empty()
    }

    pub fn resource_scope(&self, name: &str) -> &TypeBounds {
        self.resources.scopes.get(name).unwrap_or(&NO_TYPE_BOUNDS)
    }

    pub fn declaration(&self, name: &str) -> Option<&Bound> {
        self.declarations
            .get(name)
            .or_else(|| self.standard.as_ref()?.declarations.get(name))
    }

    pub fn declare(&mut self, name: String, bound: Bound) -> Result<(), ClickError> {
        if self.declarations.insert(name.clone(), bound).is_some() {
            return Err(declaration_error(format!(
                "duplicate bound declaration `{name}`"
            )));
        }
        Ok(())
    }

    pub fn insert(&mut self, name: String, mut instance: Instance) -> Result<(), ClickError> {
        generics::normalize_argument(&mut instance.ty);
        let key = lowering::click_type_to_algebraic_value_type(&instance.ty)
            .map_err(declaration_error)?;
        instrumentation::record_deterministic_work(1);
        let table = self.instances.entry(name.clone()).or_default();
        match table.entry(key) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(instance);
                Ok(())
            }
            std::collections::btree_map::Entry::Occupied(previous) => {
                let locations = match (&previous.get().at.0, &instance.at.0) {
                    (Some(first), Some(second)) => format!(" at {first} and {second}"),
                    _ => String::new(),
                };
                Err(declaration_error(format!(
                    "conflicting instances of `{name}<{}>`{locations}",
                    validation::describe_click_type(&instance.ty)
                )))
            }
        }
    }

    pub fn import(&mut self, source: &Self) -> Result<(), ClickError> {
        if self.standard.is_none() {
            self.standard = source.standard.clone();
        }
        for (name, bound) in &source.declarations {
            self.declare(name.clone(), bound.clone())?;
        }
        // Imported uses have already been checked in their own module.
        self.resources
            .scopes
            .extend(source.resources.scopes.clone());
        let offset = self.proof_order.len();
        self.proof_order.extend(
            source
                .proof_order
                .iter()
                .map(|(name, rank)| (name.clone(), rank + offset)),
        );
        for (name, table) in &source.instances {
            for instance in table.values() {
                let mut instance = instance.clone();
                instance.sealed_after = instance.sealed_after.map(|rank| rank + offset);
                self.insert(name.clone(), instance)?;
            }
        }
        Ok(())
    }

    pub fn instance(&self, name: &str, ty: &ClickType) -> Result<&Instance, String> {
        instrumentation::record_deterministic_work(1);
        let key = lowering::click_type_to_algebraic_value_type(ty)?;
        self.instances
            .get(name)
            .and_then(|table| table.get(&key))
            .or_else(|| self.standard.as_ref()?.instances.get(name)?.get(&key))
            .ok_or_else(|| {
                format!(
                    "type `{}` has no instance of `{name}`",
                    validation::describe_click_type(ty)
                )
            })
    }
}

/// Resolve parents once at the declaration. A call forwards the selected
/// slot directly, regardless of the number of other bounds on its caller.
pub(super) fn resolve(
    file: &mut ClickFile,
    imports: Option<&ClickFile>,
    library: Option<&std::sync::Arc<Catalog>>,
) -> Result<(), ClickError> {
    if let Some(library) = library {
        for name in file.bounds.declarations.keys() {
            if library.declarations.contains_key(name) {
                return Err(ClickError::new(format!(
                    "cannot redeclare prelude bound `{name}`"
                )));
            }
        }
        std::sync::Arc::make_mut(&mut file.bounds).standard = Some(library.clone());
    }
    laws::prepare(file);
    let mut resources = std::mem::take(&mut std::sync::Arc::make_mut(&mut file.bounds).resources);
    let visible = |name: &str| {
        file.bounds
            .declaration(name)
            .or_else(|| imports?.bounds.declarations.get(name))
            .ok_or_else(|| declaration_error(format!("unknown bound `{name}`")))
    };
    for (name, declaration) in &file.bounds.declarations {
        for parent in &declaration.parents {
            if !builtin(parent) && !visible(parent)?.parents.is_empty() {
                return Err(declaration_error(format!(
                    "bound `{name}` cannot extend `{parent}`: cyclic or nested parents"
                )));
            }
        }
    }
    for required in file
        .click_function_definitions
        .iter_mut()
        .map(|f| &mut f.type_bounds)
        .chain(
            file.predicate_definitions
                .iter_mut()
                .map(|p| &mut p.type_bounds),
        )
        .chain(
            file.theorem_definitions
                .iter_mut()
                .map(|t| &mut t.type_bounds),
        )
        .chain(resources.scopes.values_mut())
        .flat_map(|bounds| bounds.values_mut())
    {
        let mut parents = TypeBound::new();
        for name in required.iter() {
            if !builtin(name) {
                parents.extend(visible(name)?.parents.iter().cloned());
            }
        }
        required.extend(parents);
        // A user bound may itself extend a native family. Expand that
        // family's fixed guarantees here, once on the declaration.
        if required.contains("uintn") || required.contains("intn") {
            required.insert("Packable".to_owned());
            if file.bounds.declaration("IntRange").is_some() {
                required.insert("IntRange".to_owned());
            }
        }
    }
    std::sync::Arc::make_mut(&mut file.bounds).resources = resources;
    Ok(())
}

pub(super) fn check_parents(
    file: &ClickFile,
    local: &ClickFile,
    datatypes: &crate::kernel::DatatypeDeclarations,
) -> Result<(), ClickError> {
    for usage in &local.bounds.resources.uses {
        let required = &local.bounds.resource_scope(&usage.family)[&usage.parameter];
        let allowed = usage
            .owner
            .as_deref()
            .map_or(&NO_TYPE_BOUNDS, |name| local.bounds.resource_scope(name));
        generics::check_requirements(required, &usage.argument, datatypes, &file.bounds, allowed)
            .map_err(|error| {
            let site = usage
                .site
                .0
                .as_ref()
                .map(|pos| format!("{pos}: "))
                .unwrap_or_default();
            declaration_error(format!("{site}{} `{}`: {error}", usage.kind, usage.family))
        })?;
    }
    if local.bounds.instances.is_empty() {
        return Ok(());
    }
    let owned_types = local
        .algebraic_type_definitions
        .iter()
        .map(|ty| ty.name())
        .collect::<BTreeSet<_>>();
    for (name, table) in &local.bounds.instances {
        let declaration = file
            .bounds
            .declaration(name)
            .ok_or_else(|| declaration_error(format!("unknown bound `{name}`")))?;
        for instance in table.values() {
            let ty = &instance.ty;
            if !local.bounds.declarations.contains_key(name)
                && !matches!(ty, ClickType::Algebraic(app) if owned_types.contains(app.name.as_str()))
            {
                return Err(declaration_error(format!(
                    "an instance of `{name}` must be declared by the owner of the bound or the type"
                )));
            }
            generics::check_requirements(
                &declaration.parents,
                ty,
                datatypes,
                &file.bounds,
                &NO_TYPE_BOUNDS,
            )
            .map_err(declaration_error)?;
        }
    }
    Ok(())
}

// Dispatch the operation before building the kernel call. The lexical
// signature and the chosen definition have already been checked together.
// A rigid argument keeps the qualified, opaque generic operation.
pub(super) fn select_function(
    env: &ClickFunctionEnvironment,
    member: &ClickFunctionDefinition,
    substitution: &generics::TypeSubstitution,
) -> Result<ClickFunctionDefinition, String> {
    if let Some((owner, slot)) = member.name().split_once("::")
        && let Some(bound) = env.bounds.declaration(owner)
        && bound.functions.contains(slot)
    {
        let ty = substitution
            .get(&bound.parameter)
            .ok_or_else(|| format!("missing type argument for `{owner}::{slot}`"))?;
        if !native_width(owner, slot) && generics::forwarded_parameter(ty).is_none() {
            let instance = env.bounds.instance(owner, ty)?;
            let name = instance
                .functions
                .get(slot)
                .ok_or_else(|| format!("missing operation `{owner}::{slot}`"))?;
            if name == "to_integer" {
                return generics::instantiate_function(member, substitution);
            }
            return env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown operation `{name}`"));
        }
    }
    generics::instantiate_function(member, substitution)
}

pub(super) fn validate_functions(
    file: &ClickFile,
    local: &ClickFile,
    definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
    independent: &BTreeSet<String>,
) -> Result<(), ClickError> {
    for (name, table) in &local.bounds.instances {
        let class = file.bounds.declaration(name).expect("checked bound");
        for instance in table.values() {
            let ty = &instance.ty;
            let args = generics::TypeSubstitution::from([(class.parameter.clone(), ty.clone())]);
            for slot in instance.functions.keys() {
                if !class.functions.contains(slot) {
                    return Err(ClickError::new(format!(
                        "unknown operation `{name}::{slot}`"
                    )));
                }
            }
            for slot in &class.functions {
                let qualified = format!("{name}::{slot}");
                if native_width(name, slot) {
                    if instance.functions.contains_key(slot) {
                        return Err(ClickError::new(format!(
                            "cannot override native operation `{qualified}`"
                        )));
                    }
                    continue;
                }
                let actual = instance.functions.get(slot).ok_or_else(|| {
                    ClickError::new(format!(
                        "missing operation `{qualified}` for `{}`",
                        validation::describe_click_type(ty)
                    ))
                })?;
                if actual == "to_integer"
                    && name == "IntRange"
                    && slot == "value"
                    && matches!(ty,ClickType::Program(p) if integer_conversions::machine_integer_source_type(*p))
                {
                    continue;
                }
                let implementation = definitions.get(actual.as_str()).ok_or_else(|| {
                    ClickError::new(format!(
                        "unknown implementation `{actual}` for `{qualified}`"
                    ))
                })?;
                let expected =
                    generics::instantiate_function(definitions[qualified.as_str()], &args)
                        .map_err(ClickError::new)?;
                let simple = |f: &ClickFunctionDefinition| {
                    let mut types = f
                        .parameters()
                        .iter()
                        .map(|p| p.click_type().clone())
                        .chain([f.return_type().clone()])
                        .collect::<Vec<_>>();
                    types.iter_mut().for_each(generics::normalize_argument);
                    types
                };
                if implementation.body().is_none()
                    || !implementation.type_parameters().is_empty()
                    || simple(implementation) != simple(&expected)
                {
                    return Err(ClickError::new(format!(
                        "`{actual}` must define the signature of `{qualified}` at `{}`",
                        validation::describe_click_type(ty)
                    )));
                }
                if !independent.contains(actual) {
                    return Err(ClickError::new(format!(
                        "`{qualified}` must be independent of memory, but `{actual}` can read it"
                    )));
                }
            }
        }
    }
    Ok(())
}

// A checked operation cannot acquire recursion by selecting an implementation.
// Include imported helpers reachable from each operation. Ordinary recursive
// functions continue to use the existing decreasing-argument check.
pub(super) fn check_implementation_cycles(
    catalog: &Catalog,
    definitions: &BTreeMap<&str, &ClickFunctionDefinition>,
) -> Result<(), ClickError> {
    let mut slots = BTreeMap::<&str, usize>::new();
    let mut names = Vec::new();
    let mut edges = Vec::<Vec<usize>>::new();
    let mut operations = BTreeSet::new();
    fn slot<'a>(
        name: &'a str,
        slots: &mut BTreeMap<&'a str, usize>,
        names: &mut Vec<&'a str>,
        edges: &mut Vec<Vec<usize>>,
    ) -> usize {
        *slots.entry(name).or_insert_with(|| {
            let index = names.len();
            names.push(name);
            edges.push(Vec::new());
            index
        })
    }
    for (owner, instances) in &catalog.instances {
        for instance in instances.values() {
            for (member, implementation) in &instance.functions {
                if implementation == "to_integer" && owner == "IntRange" && member == "value" {
                    continue;
                }
                let key = format!("{owner}::{member}");
                let source = definitions[key.as_str()].name();
                let from = slot(source, &mut slots, &mut names, &mut edges);
                let to = slot(implementation, &mut slots, &mut names, &mut edges);
                edges[from].push(to);
                operations.insert(from);
            }
        }
    }
    let mut index = 0;
    while index < names.len() {
        if let Some(body) = definitions[names[index]].body() {
            let mut calls = BTreeSet::new();
            validation::collect_click_function_calls(body, &mut calls);
            for call in calls {
                if let Some(callee) = definitions.get(call.as_str()) {
                    let to = slot(callee.name(), &mut slots, &mut names, &mut edges);
                    edges[index].push(to);
                }
            }
        }
        index += 1;
    }
    instrumentation::record_deterministic_work(
        edges.len() + edges.iter().map(Vec::len).sum::<usize>(),
    );
    for component in crate::kernel::strongly_connected_components(&edges) {
        if component.len() > 1 && component.iter().any(|id| operations.contains(id)) {
            let mut cycle = component
                .into_iter()
                .map(|id| names[id])
                .collect::<Vec<_>>();
            cycle.sort();
            return Err(ClickError::new(format!(
                "circular operation definitions: {}",
                cycle.join(", ")
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
mod scaling_tests {
    include!("../scaling_tests/surface/bounds.rs");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn project(declarations: &str, entry: &str) -> Result<ClickFile, ClickError> {
        let project = ClickProject::new(
            "client.click",
            [
                ClickModuleSource::new("bounds.click", declarations, []),
                ClickModuleSource::new(
                    "client.click",
                    format!("import \"bounds.click\";\n{entry}"),
                    ["bounds.click".to_owned()],
                ),
            ],
        );
        modules::resolve_click_project(&project, &[])
    }

    #[test]
    fn resource_checks_use_the_linked_catalog_and_their_own_binder() {
        let declarations = "bound Label<T> { function id(x: T) -> T; }
            function signed(x: int32) -> int32 { x }
            instance Label<int32> { function id = signed; }";
        let entry = "resource cell<K: Label>(x: K) { fact Label::id<K>(x) == x; }
            contract void Use(int32 x) { owns cell<int32>(x); }";
        project(declarations, entry).unwrap();
        for (source, expected) in [
            (entry.replace("int32", "uint32"), "no instance of `Label`"),
            (entry.replace("K: Label", "K"), "K: Label"),
            (
                entry.replace("K: Label", "K: Unknown"),
                "unknown bound `Unknown`",
            ),
        ] {
            let error = project(declarations, &source).unwrap_err();
            assert!(error.message().contains(expected), "{error}");
        }
    }

    #[test]
    fn nested_resource_bounds_use_the_enclosing_parameter() {
        let entry = "spec enum T { One, Two }
            abstract resource leaf<A: Packable>();
            resource wrapper<T: Packable>() { owns leaf<Option<T>>(); }";
        project("", entry).unwrap();
        let error = project("", &entry.replace("T: Packable", "T")).unwrap_err();
        assert!(error.message().contains("T: Packable"), "{error}");
    }

    #[test]
    fn replay_ignores_a_moved_instance_but_keeps_its_type() {
        let source = "bound Marker<T> {}\n\
            theorem identity(x: Integer) { ensures x == x; }\n\
            instance Marker<uint8> {}";
        let (session, _) = ProgramVerificationSession::new(source, &[]).unwrap();
        let expanded = source.replace("x == x;", "x == x by {\n close();\n }");
        let column = expanded.lines().nth(1).unwrap().find("ensures").unwrap() + 1;
        session.verify_at(&expanded, 2, column).unwrap();
        let changed = expanded.replace("Marker<uint8>", "Marker<uint16>");
        let error = session.verify_at(&changed, 2, column).unwrap_err();
        assert!(
            error.message().contains("outside the selected proof unit"),
            "{error}"
        );
    }

    #[test]
    fn imported_binder_accepts_an_instance_owned_by_the_client_type() {
        project(
            "bound Tag<T> {} function marked<T: Tag>(x: T) -> T { x }",
            "spec enum Local { A, B } instance Tag<Local> {}
             function client(x: Local) -> Local { marked(x) }",
        )
        .unwrap();
        let error = project(
            "bound Tag<T> {} spec enum Foreign { A, B }",
            "instance Tag<Foreign> {}",
        )
        .unwrap_err();
        assert!(
            error.message().contains("owner of the bound or the type"),
            "{error}"
        );
    }

    #[test]
    fn imported_operation_is_selected_in_the_client() {
        project(
            "bound Label<T> { function read(x: T) -> Integer; }",
            "spec enum Local { A, B } function zero(x: Local) -> Integer { 0 }
             instance Label<Local> { function read = zero; }
             function client(x: Local) -> Integer { Label::read(x) }",
        )
        .unwrap();
    }

    #[test]
    fn client_qualifies_a_member_of_an_imported_bound() {
        project(
            "bound Label<T> { function read(x: T) -> Integer; }",
            "spec enum Local { Unmarked, Marked }
             function local_label(x: Local) -> Integer { 3 }
             instance Label<Local> { function read = local_label; }
             function f(x: Local) -> Integer { Label::read(x) }
             function g<T: Label>(x: T) -> Integer { Label::read<T>(x) }",
        )
        .unwrap();
    }

    #[test]
    fn every_binding_is_checked_even_if_nobody_calls_it() {
        let prefix = "bound Label<T> { function read(x: T) -> Integer; }
                     function ok(x: int32) -> Integer { 0 }
                     function wrong(x: int32) -> int32 { x }
                     function generic<T>(x: T) -> T { x }";
        for (body, message) in [
            ("", "missing operation"),
            ("function read = absent;", "unknown implementation"),
            ("function read = wrong;", "must define the signature"),
            ("function read = generic;", "must define the signature"),
            ("function write = ok;", "unknown operation"),
            (
                "function read = ok; function read = ok;",
                "duplicate binding",
            ),
        ] {
            let src = format!("{prefix} instance Label<int32> {{ {body} }}");
            let error = parser::parse(&src).unwrap_err();
            assert!(error.message().contains(message), "{src}: {error}");
        }
        for (src, message) in [
            (
                "bound B<T> { function f(x: T) -> T; function f(y: T) -> T; }",
                "duplicate operation",
            ),
            ("bound B<T> { function f(x: T) -> T { x } }", "signature"),
        ] {
            let error = parser::parse(src).unwrap_err();
            assert!(error.message().contains(message), "{src}: {error}");
        }
    }

    #[test]
    fn law_declarations_add_no_global_theorems() {
        let source = "bound Void<T> { law impossible() { ensures 0 == 1; } }";
        let file = parser::parse(source).unwrap();
        let law = &file.theorem_definitions()[0];
        assert!(law.is_bound_law());
        assert!(!law.is_axiom() && !law.is_interface_export());
        assert!(!file.theorem_is_selected(law));
        assert!(
            verification::verify_click_theorems(source)
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn incomplete_or_malformed_law_tables_are_rejected() {
        for (source, expected) in [
            (
                "bound B<T> { law f() { ensures 0 == 0; } } instance B<int32> {}",
                "missing proof of law",
            ),
            (
                "bound B<T> { law f() { ensures 0 == 0; } } instance B<int32> { law f = absent; }",
                "unknown theorem",
            ),
            (
                "bound B<T> {} instance B<int32> { law bad = absent; }",
                "unknown law",
            ),
            (
                "bound B<T> { law f() { ensures 0 == 0; } law f() { ensures 0 == 0; } }",
                "duplicate member",
            ),
            (
                "bound B<T> { function f() -> Integer; law f() { ensures 0 == 0; } }",
                "duplicate member",
            ),
            (
                "bound B<T> { law f() { ensures 0 == 0 by { close(); } } }",
                "without a proof",
            ),
            (
                "bound B<T> { law f(x: T) { ensures x == x; } } instance B<int32> { law f = one; law f = two; }",
                "duplicate binding",
            ),
        ] {
            let error = parser::parse(source).unwrap_err();
            assert!(error.message().contains(expected), "{source}: {error}");
        }
    }

    #[test]
    fn imported_laws_are_proved_in_the_type_owners_module() {
        project(
            "bound Tag<T> { function id(x:T) -> T; law same(x:T) { ensures id(x) == x; } }",
            "spec enum Local { A, B } function same(x:Local) -> Local { x }
             theorem proof(x:Local) { ensures same(x) == x by { reveal(same(x)); close(); } }
             instance Tag<Local> { function id = same; law same = proof; }",
        )
        .unwrap();
    }

    #[test]
    fn malformed_bounds_are_refused_before_any_calls() {
        for (source, expected) in [
            ("bound B<T> extends B<T> {}", "cyclic"),
            (
                "bound B<T> extends C<T> {} bound C<T> extends B<T> {}",
                "cyclic",
            ),
            ("bound B<T> extends C<T>, C<T> {}", "duplicate parent"),
            ("bound B<T> extends Missing<T> {}", "unknown bound"),
            (
                "theorem f<T: Missing>() { ensures 0 == 0; }",
                "unknown bound",
            ),
            ("bound B<T> {} instance B<Missing> {}", "unknown"),
            ("bound uintn<T> {}", "built-in"),
            ("instance Packable<uint32> {}", "built-in"),
            (
                "function f<T: Packable + Packable>(x: T) -> T { x }",
                "duplicate bound",
            ),
        ] {
            let error = parser::parse(source).unwrap_err();
            assert!(error.message().contains(expected), "{source}: {error}");
        }
    }
}
