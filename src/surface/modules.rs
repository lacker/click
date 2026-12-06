use super::*;

const MAX_IMPORT_CHAIN: usize = 256;

/// Resolves and validates a graph of already-loaded canonical modules.
///
/// Filesystem policy belongs to the CLI loader. This layer consumes immutable
/// module identities and sources, parses every reachable module once, checks
/// each module against only its own import closure, and returns the entry's
/// declaration environment with imported proof bodies left unselected.
pub fn resolve_click_project(
    project: &ClickProject,
    c_sources: &[(&str, &str)],
) -> Result<ClickFile, ClickError> {
    let entry_source = project
        .entry_source()
        .ok_or_else(|| ClickError::new(format!("missing entry module `{}`", project.entry())))?;
    let source_context = verification::ProgramSourceContext::bundle(c_sources);
    let layouts = verification::parse_c_layouts_for_target(
        entry_source,
        &source_context,
        super::selected_project_c_target(project)?,
    )?;
    resolve_click_project_with_layouts(project, "", layouts)
}

pub(in crate::surface) fn resolve_click_project_with_layouts(
    project: &ClickProject,
    library_contracts: &str,
    mut layouts: parser::ProgramLayouts,
) -> Result<ClickFile, ClickError> {
    let library_contracts = layouts.take_interface_catalog(library_contracts);
    let modules = project
        .modules()
        .iter()
        .map(|module| (module.identity().to_string(), module))
        .collect::<BTreeMap<_, _>>();
    if modules.len() != project.modules().len() {
        return Err(ClickError::new("duplicate canonical Click module identity"));
    }
    let mut states = BTreeMap::<String, VisitState>::new();
    let mut stack = Vec::new();
    let mut order = Vec::new();
    visit_module(
        project.entry(),
        &modules,
        &mut states,
        &mut stack,
        &mut order,
    )?;

    let reachable = order.iter().cloned().collect::<BTreeSet<_>>();
    if reachable.len() != modules.len() {
        let unrelated = modules
            .keys()
            .filter(|identity| !reachable.contains(*identity))
            .take(8)
            .cloned()
            .collect::<Vec<_>>();
        return Err(ClickError::new(format!(
            "module input contains unreachable file(s): {}",
            unrelated.join(", ")
        )));
    }

    let mut locals = BTreeMap::<String, ClickFile>::new();
    let mut model_modules = BTreeMap::<String, parser::ObjectModels>::new();
    let mut entry_combined = None;
    for identity in &order {
        let module = modules[identity];
        let imported_ids = transitive_imports(identity, &modules)?;
        let imported_algebraic_types = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| file.algebraic_type_definitions().iter().cloned())
            .collect::<Vec<_>>();
        let imported_integer_functions = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| file.click_function_definitions())
            .filter(|function| *function.return_type() == ClickType::Integer)
            .map(|function| function.name().to_string())
            .collect::<BTreeSet<_>>();
        let imported_proposition_functions = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| file.click_function_definitions())
            .filter(|function| *function.return_type() == ClickType::Proposition)
            .map(|function| function.name().to_string())
            .collect::<BTreeSet<_>>();
        let imported_pointer_functions = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| file.click_function_definitions())
            .filter(|function| match function.return_type() {
                ClickType::Program(interface_type) => {
                    interface_type.is_pointer()
                        || matches!(interface_type, InterfaceType::ParameterPointer(_))
                }
                ClickType::CObjectPointer { .. } => true,
                _ => false,
            })
            .map(|function| function.name().to_string())
            .collect::<BTreeSet<_>>();
        // An argument for an imported `Integer` parameter is read at an
        // Integer position, as one for a local parameter is.
        let integer_positions = |parameters: &[FunctionParameter]| {
            let positions = parameters
                .iter()
                .enumerate()
                .filter(|(_, parameter)| *parameter.click_type() == ClickType::Integer)
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            (!positions.is_empty()).then_some(positions)
        };
        let imported_integer_parameters = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| {
                file.click_function_definitions()
                    .iter()
                    .map(|function| (function.name(), function.parameters()))
                    .chain(
                        file.theorem_definitions()
                            .iter()
                            .map(|theorem| (theorem.name(), theorem.parameters())),
                    )
            })
            .filter_map(|(name, parameters)| {
                integer_positions(parameters).map(|positions| (name.to_string(), positions))
            })
            .collect::<BTreeMap<_, _>>();
        let imported_callees = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| {
                file.function_blocks()
                    .iter()
                    .map(parser::ImportedCallee::Function)
                    .chain(
                        file.binding_contracts
                            .written
                            .iter()
                            .map(|(contract, block)| {
                                parser::ImportedCallee::ReferenceBinding(contract, block)
                            }),
                    )
                    .chain(
                        file.tactic_definitions()
                            .iter()
                            .map(parser::ImportedCallee::Tactic),
                    )
                    .chain(
                        file.contract_definitions()
                            .iter()
                            .map(parser::ImportedCallee::Contract),
                    )
            })
            .collect::<Vec<_>>();
        let imported_resources = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| file.resource_definitions().iter())
            .collect::<Vec<_>>();
        let imported_declarations = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(module_declarations)
            .collect::<Vec<_>>();
        let imported_c_library_values = imported_ids
            .iter()
            .filter_map(|imported| locals.get(imported))
            .flat_map(|file| file.c_library_values.iter())
            .map(|(name, declaration)| (name.clone(), declaration.clone()))
            .collect();
        let catalog = library_contracts
            .as_deref()
            .filter(|_| identity == project.entry());
        let mut imported_models = parser::ObjectModels::default();
        for models in imported_ids.iter().filter_map(|id| model_modules.get(id)) {
            imported_models.import(models);
        }
        let (mut local, models) = parser::parse_file_items_for_module(
            module.source(),
            identity,
            module.line_offset(),
            &imported_algebraic_types,
            &imported_callees,
            &imported_resources,
            &imported_declarations,
            &imported_integer_functions,
            &imported_proposition_functions,
            &imported_pointer_functions,
            &imported_integer_parameters,
            imported_c_library_values,
            layouts.clone(),
            catalog,
            &imported_models,
        )?;
        if local.imports().len() != module.imports().len() {
            return Err(ClickError::new(format!(
                "module `{identity}` resolved {} imports but its source declares {}",
                module.imports().len(),
                local.imports().len()
            )));
        }
        assign_local_owners(&mut local, identity)?;
        locals.insert(identity.clone(), local);
        model_modules.insert(identity.clone(), models);

        // Validate now, before an importer can contribute names. This is the
        // capture boundary: a module can use its own declarations, its import
        // closure, and the standard library, but never an importer-only name.
        let closure_ids = transitive_imports(identity, &modules)?;
        let mut combined = merge_modules(&closure_ids, identity, &locals)?;
        combined = validation::expand_declared_resource_clauses_for_project(combined).map_err(
            |error| {
                error
                    .with_kind(ClickErrorKind::Type)
                    .located_by_ambient_declaration()
            },
        )?;
        crate::surface::clear_ambient_proof_source();
        validation::validate_click_definitions(&combined).map_err(|error| {
            error
                .with_kind(ClickErrorKind::Type)
                .with_context(format!("while checking module `{identity}`"))
                .located_by_ambient_declaration()
        })?;
        crate::surface::clear_ambient_proof_source();
        lowering::check_resource_field_schemas(&mut combined).map_err(|error| {
            error
                .with_kind(ClickErrorKind::Type)
                .located_by_ambient_declaration()
        })?;
        if identity == project.entry() {
            entry_combined = Some(combined);
        }
    }

    // Every module is reachable from the entry, so the entry's import
    // closure is every other module and its checked merge above is the
    // project's. Expansion, validation, and field schemas never read the
    // target or runtime the profile overrides, so it is not checked again.
    let mut combined = entry_combined.expect("the entry module is resolved");
    if let Some(profile) = project.c_profile() {
        if let Some(target) = profile.target {
            combined.c_target = Some(target);
        }
        if let Some(runtime) = profile.runtime {
            combined.thread_runtime = runtime;
        }
    }
    reject_theorem_justification_cycles(&combined)?;
    Ok(combined)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum VisitState {
    Visiting,
    Complete,
}

/// The top-level declarations of a parsed user module, which a module
/// importing it binds as its own ([`names::SymbolTable::import_declarations`]).
fn module_declarations(
    file: &ClickFile,
) -> impl Iterator<Item = (names::DeclarationKind, String)> + '_ {
    use names::DeclarationKind;
    let named = |kind: DeclarationKind| move |name: &str| (kind, name.to_string());
    file.theorem_definitions()
        .iter()
        .map(|theorem| theorem.name())
        .map(named(DeclarationKind::Theorem))
        .chain(
            file.click_function_definitions()
                .iter()
                .map(|function| function.name())
                .map(named(DeclarationKind::Function)),
        )
        .chain(
            file.predicate_definitions()
                .iter()
                .map(|predicate| predicate.name())
                .map(named(DeclarationKind::Predicate)),
        )
        .chain(
            file.resource_definitions()
                .iter()
                .map(|resource| resource.name())
                .map(named(DeclarationKind::Resource)),
        )
        .chain(
            file.algebraic_type_definitions()
                .iter()
                .map(|enumeration| enumeration.name())
                .map(named(DeclarationKind::Enum)),
        )
        .chain(
            file.tactic_definitions()
                .iter()
                .map(|tactic| tactic.name())
                .map(named(DeclarationKind::Tactic)),
        )
        .chain(
            file.contract_definitions()
                .iter()
                .map(|contract| contract.name())
                .map(named(DeclarationKind::Contract)),
        )
}

fn visit_module(
    identity: &str,
    modules: &BTreeMap<String, &ClickModuleSource>,
    states: &mut BTreeMap<String, VisitState>,
    stack: &mut Vec<String>,
    order: &mut Vec<String>,
) -> Result<(), ClickError> {
    match states.get(identity) {
        Some(VisitState::Complete) => return Ok(()),
        Some(VisitState::Visiting) => {
            let start = stack.iter().position(|item| item == identity).unwrap_or(0);
            let mut cycle = stack[start..].to_vec();
            cycle.push(identity.to_string());
            return Err(ClickError::new(format!(
                "Click import cycle: {}",
                bounded_chain(&cycle)
            )));
        }
        None => {}
    }
    if stack.len() >= MAX_IMPORT_CHAIN {
        return Err(ClickError::new(format!(
            "Click import chain exceeds {MAX_IMPORT_CHAIN} modules: {}",
            bounded_chain(stack)
        )));
    }
    let module = modules
        .get(identity)
        .ok_or_else(|| ClickError::new(format!("missing loaded Click module `{identity}`")))?;
    states.insert(identity.to_string(), VisitState::Visiting);
    stack.push(identity.to_string());
    let mut imports = module.imports().to_vec();
    imports.sort();
    imports.dedup();
    for imported in imports {
        visit_module(&imported, modules, states, stack, order)?;
    }
    stack.pop();
    states.insert(identity.to_string(), VisitState::Complete);
    order.push(identity.to_string());
    Ok(())
}

fn bounded_chain(chain: &[String]) -> String {
    const SHOWN: usize = 12;
    if chain.len() <= SHOWN {
        return chain.join(" -> ");
    }
    format!(
        "{} -> ... {} more",
        chain[..SHOWN].join(" -> "),
        chain.len() - SHOWN
    )
}

fn transitive_imports(
    identity: &str,
    modules: &BTreeMap<String, &ClickModuleSource>,
) -> Result<Vec<String>, ClickError> {
    let mut seen = BTreeSet::new();
    let mut pending = modules
        .get(identity)
        .ok_or_else(|| ClickError::new(format!("missing loaded Click module `{identity}`")))?
        .imports()
        .to_vec();
    while let Some(next) = pending.pop() {
        if !seen.insert(next.clone()) {
            continue;
        }
        let module = modules
            .get(&next)
            .ok_or_else(|| ClickError::new(format!("missing loaded Click module `{next}`")))?;
        pending.extend(module.imports().iter().cloned());
    }
    Ok(seen.into_iter().collect())
}

fn local_identities(file: &ClickFile) -> Vec<DeclarationIdentity> {
    file.algebraic_type_definitions()
        .iter()
        .map(|definition| DeclarationIdentity::AlgebraicType(definition.name().to_string()))
        .chain(
            file.predicate_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Predicate(definition.name().to_string())),
        )
        .chain(
            file.click_function_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Function(definition.name().to_string())),
        )
        .chain(
            file.resource_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Resource(definition.name().to_string())),
        )
        .chain(
            file.theorem_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Theorem(definition.name().to_string())),
        )
        .chain(
            file.contract_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Contract(definition.name().to_string())),
        )
        .chain(file.function_blocks().iter().map(|definition| {
            DeclarationIdentity::ProgramFunction(definition.signature().name().to_string())
        }))
        .chain(
            file.c_library_values
                .keys()
                .cloned()
                .map(DeclarationIdentity::CLibraryValue),
        )
        .chain(
            file.tactic_definitions()
                .iter()
                .map(|definition| DeclarationIdentity::Tactic(definition.name().to_string())),
        )
        .collect()
}

fn assign_local_owners(file: &mut ClickFile, identity: &str) -> Result<(), ClickError> {
    for declaration in local_identities(file) {
        if file
            .declaration_owners
            .insert(declaration.clone(), identity.to_string())
            .is_some()
        {
            return Err(ClickError::new(format!(
                "duplicate declaration of {declaration} in module `{identity}`"
            )));
        }
    }
    file.entry_module = Some(identity.to_string());
    Ok(())
}

fn merge_modules(
    imported: &[String],
    entry: &str,
    locals: &BTreeMap<String, ClickFile>,
) -> Result<ClickFile, ClickError> {
    let mut identities = imported.to_vec();
    identities.sort();
    identities.dedup();
    identities.retain(|identity| identity != entry);
    identities.push(entry.to_string());
    let mut merged = ClickFile {
        struct_sizes: locals
            .get(entry)
            .map(|file| file.struct_sizes.clone())
            .unwrap_or_default(),
        program_function_names: locals
            .get(entry)
            .map(|file| file.program_function_names.clone())
            .unwrap_or_default(),
        imports: Vec::new(),
        library_imports: Vec::new(),
        verifying_sources: Vec::new(),
        c_library_values: BTreeMap::new(),
        c_target: None,
        thread_runtime: Default::default(),
        algebraic_type_definitions: Vec::new(),
        predicate_definitions: Vec::new(),
        click_function_definitions: Vec::new(),
        resource_definitions: Vec::new(),
        theorem_definitions: Vec::new(),
        contract_definitions: Vec::new(),
        function_blocks: Vec::new(),
        cpp_virtual_interfaces: BTreeMap::new(),
        override_contracts: BTreeMap::new(),
        binding_contracts: ReferenceBindingContracts {
            conversions: locals
                .get(entry)
                .map(|file| file.binding_contracts.conversions.clone())
                .unwrap_or_default(),
            rust_conversions: locals
                .get(entry)
                .map(|file| file.binding_contracts.rust_conversions.clone())
                .unwrap_or_default(),
            written: BTreeMap::new(),
        },
        tactic_definitions: Vec::new(),
        termination_proof: locals
            .get(entry)
            .and_then(|file| file.termination_proof.clone()),
        termination_span: locals
            .get(entry)
            .and_then(|file| file.termination_span.clone()),
        declaration_owners: BTreeMap::new(),
        entry_module: Some(entry.to_string()),
        source_spans: locals
            .get(entry)
            .map(|file| file.source_spans.clone())
            .unwrap_or_default(),
    };
    for identity in identities {
        let local = locals
            .get(&identity)
            .ok_or_else(|| ClickError::new(format!("module `{identity}` was not parsed")))?;
        for (declaration, owner) in &local.declaration_owners {
            if let Some(previous) = merged
                .declaration_owners
                .insert(declaration.clone(), owner.clone())
                && previous != *owner
            {
                return Err(ClickError::new(format!(
                    "conflicting declarations of {declaration} in modules `{previous}` and `{owner}`"
                )));
            }
        }
        std::sync::Arc::make_mut(&mut merged.program_function_names).extend(
            local
                .program_function_names
                .iter()
                .map(|(name, target)| (name.clone(), target.clone())),
        );
        // One project selects exactly one C implementation target: its
        // sources are preprocessed once, and its proofs carry one target in
        // their artifact identity. A module may restate the project's target
        // but never contradict it.
        if let Some(declared) = local.c_target {
            if let Some(previous) = merged.c_target
                && previous != declared
            {
                return Err(ClickError::new(format!(
                    "module `{identity}` selects C target `{}`, but another module of this project selects `{}`",
                    declared.name(),
                    previous.name()
                )));
            }
            merged.c_target = Some(declared);
        }
        if local.thread_runtime != Default::default() {
            if merged.thread_runtime != Default::default()
                && merged.thread_runtime != local.thread_runtime
            {
                return Err(ClickError::new(format!(
                    "module `{identity}` selects a conflicting C thread runtime"
                )));
            }
            merged.thread_runtime = local.thread_runtime;
        }
        // Library imports reach importers like every other import: a module
        // sees the library modules of its whole import closure.
        for library in &local.library_imports {
            if !merged.library_imports.contains(library) {
                merged.library_imports.push(library.clone());
            }
        }
        if identity == entry {
            merged.imports = local.imports.clone();
            merged.verifying_sources = local.verifying_sources.clone();
        }
        merged.c_library_values.extend(
            local
                .c_library_values
                .iter()
                .map(|(name, value)| (name.clone(), value.clone())),
        );
        merged
            .contract_definitions
            .extend(local.contract_definitions.iter().cloned());
        merged
            .function_blocks
            .extend(local.function_blocks.iter().cloned());
        for (contract, block) in &local.binding_contracts.written {
            if merged
                .binding_contracts
                .written
                .insert(contract.clone(), block.clone())
                .is_some()
            {
                return Err(ClickError::new(format!(
                    "conflicting contracts for {contract}"
                )));
            }
        }
        for (implementation, contract) in &local.override_contracts {
            if merged
                .override_contracts
                .insert(implementation.clone(), contract.clone())
                .is_some()
            {
                return Err(ClickError::new(format!(
                    "conflicting implementation interfaces for `{}`",
                    crate::languages::display_source_names(&implementation.0),
                )));
            }
        }
        for (method, interface) in &local.cpp_virtual_interfaces {
            if merged
                .cpp_virtual_interfaces
                .insert(method.clone(), interface.clone())
                .is_some()
            {
                return Err(ClickError::new(format!(
                    "conflicting virtual interfaces for `{}`",
                    crate::languages::display_source_names(method),
                )));
            }
        }
        merged
            .tactic_definitions
            .extend(local.tactic_definitions.iter().cloned());
        merged
            .algebraic_type_definitions
            .extend(local.algebraic_type_definitions.iter().cloned());
        merged
            .predicate_definitions
            .extend(local.predicate_definitions.iter().cloned());
        merged
            .click_function_definitions
            .extend(local.click_function_definitions.iter().cloned());
        merged
            .resource_definitions
            .extend(local.resource_definitions.iter().cloned());
        merged.theorem_definitions.extend(
            local
                .theorem_definitions
                .iter()
                .map(clone_theorem_definition_iteratively),
        );
    }
    Ok(merged)
}

pub(in crate::surface) fn reject_theorem_justification_cycles(
    file: &ClickFile,
) -> Result<(), ClickError> {
    let known = file
        .theorem_definitions()
        .iter()
        .map(|theorem| theorem.name().to_string())
        .collect::<BTreeSet<_>>();
    let mut graph = BTreeMap::<String, BTreeSet<String>>::new();
    for theorem in file.theorem_definitions() {
        let mut dependencies = BTreeSet::new();
        for ensure in theorem.ensures() {
            verification::collect_applied_theorems_from_proof(&ensure.proof, &mut dependencies);
        }
        dependencies.retain(|dependency| known.contains(dependency));
        graph.insert(theorem.name().to_string(), dependencies);
    }
    let mut permanent = BTreeSet::new();
    let mut visiting = Vec::new();
    for theorem in graph.keys() {
        visit_theorem(theorem, &graph, &mut permanent, &mut visiting)?;
    }
    Ok(())
}

fn visit_theorem(
    theorem: &str,
    graph: &BTreeMap<String, BTreeSet<String>>,
    permanent: &mut BTreeSet<String>,
    visiting: &mut Vec<String>,
) -> Result<(), ClickError> {
    if permanent.contains(theorem) {
        return Ok(());
    }
    if let Some(start) = visiting.iter().position(|name| name == theorem) {
        let mut cycle = visiting[start..].to_vec();
        cycle.push(theorem.to_string());
        return Err(ClickError::new(format!(
            "circular theorem justification: {}",
            bounded_chain(&cycle)
        ))
        .with_proof_refusal(crate::surface::ProofRefusal::Contract));
    }
    visiting.push(theorem.to_string());
    for dependency in graph.get(theorem).into_iter().flatten() {
        visit_theorem(dependency, graph, permanent, visiting)?;
    }
    visiting.pop();
    permanent.insert(theorem.to_string());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn three_file_project(entry_source: &str) -> ClickProject {
        ClickProject::new(
            "proofs/entry.click",
            [
                ClickModuleSource::new(
                    "models/list.click",
                    r#"
spec enum SmallList { Nil, Cons(int32, SmallList), }
function list_head(xs: SmallList) -> int32 {
    match xs { SmallList::Nil => 0, SmallList::Cons(head, tail) => head, }
}
predicate list_empty(xs: SmallList) { xs == SmallList::Nil }
abstract resource list_token(key: int32);
theorem imported_false(x: int32) {
    ensures x == x + 1 by { close(); }
}
"#,
                    [],
                ),
                ClickModuleSource::new(
                    "models/tree.click",
                    r#"
import "list.click";
spec enum SmallTree { Empty, Node(SmallList), }
function tree_head(tree: SmallTree) -> int32 {
    match tree { SmallTree::Empty => 0, SmallTree::Node(xs) => list_head(xs), }
}
predicate tree_empty(tree: SmallTree) { tree == SmallTree::Empty }
abstract resource tree_token(key: int32);
"#,
                    ["models/list.click".to_string()],
                ),
                ClickModuleSource::new(
                    "proofs/entry.click",
                    entry_source,
                    ["models/tree.click".to_string()],
                ),
            ],
        )
    }

    /// The entry module's checked merge is the project's, so resolution
    /// validates each module once and not the whole project again; every
    /// validation re-checks the standard library.
    #[test]
    fn resolution_validates_each_module_once() {
        let single = ClickProject::new(
            "proofs/entry.click",
            [ClickModuleSource::new(
                "proofs/entry.click",
                "predicate positive(x: int32) { x > 0 }\n",
                [],
            )],
        );
        for (project, modules) in [
            (single, 1),
            (three_file_project("import \"../models/tree.click\";\n"), 3),
        ] {
            let before = crate::surface::validation::definition_validations();
            resolve_click_project(&project, &[]).expect("the project resolves");
            assert_eq!(
                crate::surface::validation::definition_validations() - before,
                modules
            );
        }
    }

    #[test]
    fn imported_resource_binders_are_scoped_to_their_declaration() {
        let library = r#"resource Leaf(p: int32*) {
    field value: int32;
    owns p[0..1];
    fact *p == value;
}
resource Other(p: int32*) {
    field value: int32;
    owns p[0..1];
    fact *p == value;
}
resource Container(p: int32*) {
    field value: int32;
    owns leaf: Leaf(p);
    fact leaf.value == value;
}
spec enum Choice { First(int32), Second(int32), }
resource Noise(p: int32*) {
    field choice: Choice;
    match choice {
        Choice::First(value) => {
            owns a: Other(p);
            fact a.value == value;
        },
        Choice::Second(value) => {
            owns b: Other(p);
            fact b.value == value;
        },
    }
}
"#;
        let entry = r#"verifying "entry.c";
import "library.click";
void f(int32* p) {
    consumes box: Container(p);
    produces leaf: Leaf(p);
    ensures leaf.value == old(box.value);
} by {
    let { leaf: inner } = unfold(box);
    unfold(inner);
    step_until(function.exit);
    let leaf = fold(Leaf(p), { value: old(box.value) });
    close();
}
"#;
        let project = |entry: &str| {
            ClickProject::new(
                "entry.click",
                [
                    ClickModuleSource::new("library.click", library, []),
                    ClickModuleSource::new("entry.click", entry, ["library.click".to_string()]),
                ],
            )
        };
        let c_sources = [("entry.c", "void f(int *p) {}")];
        verify_c_project(&project(entry), &c_sources)
            .expect("an imported matched child's ID must not change a caller's child family");
        let wrong_family = entry
            .replace("produces leaf: Leaf(p)", "produces inner: Other(p)")
            .replace("ensures leaf.value", "ensures inner.value");
        let error = resolve_click_project(&project(&wrong_family), &c_sources)
            .expect_err("a wrong child family within the caller must still be rejected");
        assert!(
            error
                .message()
                .contains("but slot `leaf` of `Container` owns `Leaf`"),
            "{error}"
        );
    }

    /// A project preprocesses its C once and records one target in every
    /// proof artifact, so its modules must agree on the selected target. An
    /// imported module may restate the entry module's selection.
    #[test]
    fn project_modules_must_agree_on_the_selected_c_target() {
        let agreeing = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "target \"x86_64-unknown-linux-gnu\";\npredicate positive(x: int32) { x > 0 }\n",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\";\ntarget \"x86_64-unknown-linux-gnu\";\n",
                    ["library.click".to_string()],
                ),
            ],
        );
        assert_eq!(
            super::super::selected_project_c_target(&agreeing).expect("agreeing targets"),
            crate::languages::c::target::CTarget::X86_64LinuxUserspace
        );
        let file = resolve_click_project(&agreeing, &[]).expect("agreeing module graph resolves");
        assert_eq!(
            file.selected_c_target(),
            crate::languages::c::target::CTarget::X86_64LinuxUserspace
        );

        let conflicting = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "target \"x86_64-unknown-linux-gnu\";\npredicate positive(x: int32) { x > 0 }\n",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\";\ntarget \"x86_64-unknown-linux-gnu\";\nmode \"kernel\";\n",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = super::super::selected_project_c_target(&conflicting)
            .expect_err("conflicting module targets");
        assert!(error.message().contains("selects C target"), "{error}");
        let error =
            resolve_click_project(&conflicting, &[]).expect_err("conflicting module targets");
        assert!(error.message().contains("selects C target"), "{error}");
    }

    #[test]
    fn transitive_imports_supply_interfaces_without_running_imported_proofs() {
        let project = three_file_project(
            r#"
import "../models/tree.click";
theorem local_conditional(x: int32) {
    ensures x == x + 1 by { apply(imported_false(x)); close(); }
}
"#,
        );
        let file = resolve_click_project(&project, &[]).expect("module graph should resolve");
        assert!(
            file.algebraic_type_definitions()
                .iter()
                .any(|definition| definition.name() == "SmallList")
        );
        super::proof::PROVED_THEOREMS.with(|proved| proved.borrow_mut().clear());
        verify_c_project(&project, &[])
            .expect("the local theorem should assume the imported theorem statement");
        super::proof::PROVED_THEOREMS.with(|proved| {
            assert_eq!(proved.borrow().as_slice(), ["local_conditional"]);
        });

        let library = ClickProject::new("models/list.click", [project.modules()[0].clone()]);
        let error = verify_c_project(&library, &[])
            .expect_err("selecting the imported theorem's own failing proof must fail");
        assert!(error.message().contains("models/list.click"), "{error}");
    }

    #[test]
    fn library_imports_reach_importers_and_are_not_file_imports() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "model.click",
                    "import click::c::string;\nimport click::bytes;\n",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import click::bytes;\nimport \"model.click\";\n",
                    ["model.click".to_string()],
                ),
            ],
        );
        let file = resolve_click_project(&project, &[]).expect("library imports resolve");
        assert_eq!(file.imports().len(), 1);
        assert_eq!(
            file.library_imports(),
            ["library/c/string.interface.click", "library/bytes.click"]
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn imported_theorem_statement_can_certify_a_selected_c_contract() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem false_step(x: int32) { ensures x == x + 1 by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"
import "library.click";
verifying "test.c";
int32 identity(int32 x) {
    ensures result == x + 1 by {
        step_until(function.exit);
        apply(false_step(result));
        close();
    }
}
"#,
                    ["library.click".to_string()],
                ),
            ],
        );
        let c = "int identity(int x) { return x; }";
        verify_c_project(&project, &[("test.c", c)])
            .expect("the selected C proof may assume the imported theorem statement");
        let library = ClickProject::new("library.click", [project.modules()[0].clone()]);
        verify_c_project(&library, &[])
            .expect_err("selecting the theorem itself must check and reject its proof");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn imported_c_contract_and_tactic_are_assumed_until_their_module_is_selected() {
        let library = ClickModuleSource::new(
            "library.click",
            r#"
verifying "test.c";
int32 helper(int32 x) { ensures result == x + 1 by { step_until(function.exit); close(); } }
tactic impossible(x: int32) { ensures x == x + 1; } by { close(); }
"#,
            [],
        );
        let entry_source = r#"
import "library.click";
verifying "test.c";
int32 caller(int32 x) {
    ensures result == x + 1 by { step_until(function.exit); close(); }
}
void user() { ensures 0 == 1; } by { impossible(0); step_until(function.exit); have false by close(); close(); }
"#;
        let entry =
            ClickModuleSource::new("entry.click", entry_source, ["library.click".to_string()]);
        let c = [(
            "test.c",
            "int helper(int x) { return x; } int caller(int x) { return helper(x); } void user() {}",
        )];
        let project = ClickProject::new("entry.click", [library.clone(), entry]);
        assert_eq!(
            project_selected_proof_names(&project, &ProgramInputs::Bundle(c.to_vec())).unwrap(),
            ["function:caller", "function:user"]
        );
        let verified = verify_c_project(&project, &c).expect("imported interfaces are knowns");
        let selection = verified[0].selection.as_ref().unwrap();
        assert_eq!(
            selection.selected_proofs,
            ["function:caller", "function:user"]
        );
        assert_eq!(selection.assumed_functions, ["helper", "impossible"]);
        let inputs = ProgramInputs::Bundle(c.to_vec());
        let sites = expansion::project_smart_tactic_source_sites(&project, &inputs).unwrap();
        let owners = crate::surface::claim_owners(Some(&project), entry_source, &inputs).unwrap();
        assert!(
            sites
                .iter()
                .all(|site| ["caller", "user"].contains(&owners[&site.claim_label].as_str())),
            "{sites:?}"
        );
        let position = expansion::project_tactic_source_position(
            &project,
            &inputs,
            &crate::surface::claim_in_project(&project, &inputs, "ensures result == x + 1"),
            1,
        )
        .unwrap();
        let expanded = expansion::expand_project_tactic_source_at(
            &project,
            &inputs,
            position.line,
            position.column,
        )
        .unwrap();
        verify_c_project(&project.with_entry_source(expanded), &c)
            .expect("expanded caller still assumes the imported interfaces");
        let selected = ClickProject::new("library.click", [library]);
        verify_c_project(&selected, &c).expect_err("selecting the library checks its false proofs");
        let position = expansion::project_tactic_source_position(
            &selected,
            &inputs,
            &crate::surface::claim_in_project(&selected, &inputs, "ensures x == x + 1; } ‸by {"),
            0,
        )
        .unwrap();
        verify_project_at(&selected, &inputs, position.line, position.column)
            .expect_err("selecting the tactic itself checks its false proof");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn explicit_function_selection_respects_imported_proof_ownership() {
        let library = ClickModuleSource::new(
            "library.click",
            r#"
verifying "test.c";
int32 helper(int32 x) { ensures result == x; }
tactic keep(x: int32) { ensures x == x; } by { have x == x by close(); }
"#,
            [],
        );
        let project = ClickProject::new(
            "entry.click",
            [
                library.clone(),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; verifying \"test.c\";",
                    ["library.click".to_string()],
                ),
            ],
        );
        let inputs = ProgramInputs::Bundle(vec![("test.c", "int helper(int x) { return x; }")]);
        for name in ["helper", "keep"] {
            let error = verify_project_functions(&project, &inputs, [name.to_string()])
                .expect_err("an importer must not select a library's proof body");
            assert!(
                error.message().contains("imported from `library.click`"),
                "{error}"
            );
        }
        let library = ClickProject::new("library.click", [library]);
        verify_project_functions(
            &library,
            &inputs,
            ["helper".to_string(), "keep".to_string()],
        )
        .expect("the declaring module owns both proofs");
    }

    #[test]
    fn imported_c_contract_must_match_implementation_signature() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "verifying \"test.c\"; int32 helper(int32 x) { ensures result == x; }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; verifying \"test.c\"; int32 caller() { ensures result == 0; }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = verify_c_project(
            &project,
            &[(
                "test.c",
                "int helper(void) { return 0; } int caller(void) { return helper(); }",
            )],
        )
        .expect_err("an assumed contract still needs the correct signature");
        assert!(error.message().contains("signature mismatch"), "{error}");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn artifacts_bind_imported_inputs_and_retain_the_selection_boundary() {
        let entry = ClickModuleSource::new(
            "entry.click",
            r#"
import "library.click";
verifying "test.c";
int32 identity(int32 x) { ensures result == x; }
"#,
            ["library.click".to_string()],
        );
        let library = ClickModuleSource::new(
            "library.click",
            "theorem library_fact(x: int32) { ensures x == x by close(); }",
            [],
        );
        let c = [("test.c", "int identity(int x) { return x; }")];
        let first = ClickProject::new("entry.click", [entry.clone(), library.clone()]);
        let reordered = ClickProject::new("entry.click", [library.clone(), entry.clone()]);
        assert_eq!(
            project_selected_proof_names(&first, &ProgramInputs::Bundle(c.to_vec())).unwrap(),
            ["function:identity"]
        );
        let first_artifact = verify_c_project(&first, &c).unwrap().remove(0);
        let reordered_artifact = verify_c_project(&reordered, &c).unwrap().remove(0);
        assert_eq!(
            first_artifact.artifact_identity,
            reordered_artifact.artifact_identity
        );
        let selection = first_artifact.selection.expect("selection metadata");
        assert_eq!(selection.entry_module.as_deref(), Some("entry.click"));
        assert_eq!(selection.selected_proofs, ["function:identity"]);
        assert_eq!(selection.assumed_theorems, ["library_fact"]);

        let changed = ClickProject::new(
            "entry.click",
            [
                entry,
                ClickModuleSource::new(
                    "library.click",
                    "// changed imported input\ntheorem library_fact(x: int32) { ensures x == x by close(); }",
                    [],
                ),
            ],
        );
        let changed_artifact = verify_c_project(&changed, &c).unwrap().remove(0);
        assert_ne!(
            reordered_artifact.artifact_identity,
            changed_artifact.artifact_identity
        );
    }

    #[test]
    fn location_inventory_expansion_and_session_keep_imported_proofs_unselected() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem imported_bad() { ensures 0 == 1 by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\";\ntheorem local_ok() { ensures 0 == 0; }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let sites = expansion::project_smart_tactic_source_sites(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
        )
        .unwrap();
        assert_eq!(sites.len(), 1);
        assert_eq!(sites[0].claim_label, "entry.click:2:22");
        let position = expansion::project_tactic_source_position(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            &sites[0].claim_label,
            sites[0].source_index,
        )
        .unwrap();
        let expanded = expansion::expand_project_tactic_source_at(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            position.line,
            position.column,
        )
        .unwrap();
        let rewritten = project.with_entry_source(expanded.clone());
        assert_eq!(
            rewritten.modules()[0].source(),
            "theorem imported_bad() { ensures 0 == 1 by close(); }"
        );
        let rewritten_position = expansion::project_tactic_source_position(
            &rewritten,
            &ProgramInputs::Bundle(Vec::new()),
            &crate::surface::claim_in_project(
                &rewritten,
                &ProgramInputs::Bundle(Vec::new()),
                "close();",
            ),
            0,
        )
        .unwrap();
        verify_project_at(
            &rewritten,
            &ProgramInputs::Bundle(Vec::new()),
            rewritten_position.line,
            rewritten_position.column,
        )
        .expect("the expanded local theorem should verify without the imported proof");
        let (session, _) = ProgramVerificationSession::new_project(&project, &[]).unwrap();
        session
            .verify_at_project(
                &expanded,
                rewritten_position.line,
                rewritten_position.column,
            )
            .expect("an audit-style retained session should preserve the import boundary");
    }

    #[test]
    fn location_selection_does_not_execute_a_failing_local_sibling() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem imported_bad() { ensures 0 == 1 by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    r#"
import "library.click";
theorem selected_ok() { ensures 0 == 0; }
theorem sibling_bad() { ensures 0 == 1 by close(); }
"#,
                    ["library.click".to_string()],
                ),
            ],
        );
        let position = expansion::project_tactic_source_position(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            &crate::surface::claim_in_project(
                &project,
                &ProgramInputs::Bundle(Vec::new()),
                "ensures 0 == 0",
            ),
            0,
        )
        .unwrap();
        super::proof::PROVED_THEOREMS.with(|proved| proved.borrow_mut().clear());
        verify_project_at(
            &project,
            &ProgramInputs::Bundle(Vec::new()),
            position.line,
            position.column,
        )
        .expect("the selected proof should assume declarations without running siblings");
        super::proof::PROVED_THEOREMS.with(|proved| {
            assert_eq!(proved.borrow().as_slice(), ["selected_ok"]);
        });
        verify_c_project(&project, &[])
            .expect_err("file selection must still execute and reject the local sibling proof");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.6s in the parallel gate"]
    fn prepared_c_inputs_use_the_same_module_selection_and_expansion_path() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "theorem imported_ok(x: int32) { ensures x == x by close(); }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; verifying \"test.c\"; int32 identity(int32 x) { ensures result == x; }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let imports = [
            crate::languages::c::compiler_import::PreparedCImport::for_test(
                "test.c",
                "int identity(int x) { return x; }",
            ),
        ];
        verify_c_prepared_project(&project, &imports).unwrap();
        let sites = expansion::project_smart_tactic_source_sites(
            &project,
            &ProgramInputs::Prepared(&imports),
        )
        .unwrap();
        assert_eq!(sites.len(), 1);
        let position = expansion::project_tactic_source_position(
            &project,
            &ProgramInputs::Prepared(&imports),
            &sites[0].claim_label,
            sites[0].source_index,
        )
        .unwrap();
        let expanded = expansion::expand_project_tactic_source_at(
            &project,
            &ProgramInputs::Prepared(&imports),
            position.line,
            position.column,
        )
        .unwrap();
        let rewritten = project.with_entry_source(expanded);
        let rewritten_position = expansion::project_tactic_source_position(
            &rewritten,
            &ProgramInputs::Prepared(&imports),
            &crate::surface::claim_in_project(
                &rewritten,
                &ProgramInputs::Prepared(&imports),
                "ensures",
            ),
            0,
        )
        .unwrap();
        verify_project_at(
            &rewritten,
            &ProgramInputs::Prepared(&imports),
            rewritten_position.line,
            rewritten_position.column,
        )
        .unwrap();
    }

    #[test]
    fn module_cannot_capture_an_importer_only_name() {
        let project = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "function bad(x: int32) -> int32 { importer_only(x) }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; function importer_only(x: int32) -> int32 { x }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&project, &[])
            .expect_err("an importer declaration must not satisfy a library reference");
        assert!(
            error.message().contains("importer_only"),
            "{}",
            error.message()
        );
    }

    #[test]
    fn interface_contracts_report_the_same_assumptions_as_legacy_contracts() {
        let contract = "int32 external_identity(int32 x) { requires x >= 0; ensures result == x; }";
        let caller = r#"verifying "caller.c";
int32 caller(int32 x) { requires x >= 0; ensures result == x; }
"#;
        let interface = ClickProject::new(
            "caller.click",
            [
                ClickModuleSource::new("identity.interface.click", contract, []),
                ClickModuleSource::new(
                    "caller.click",
                    format!("import \"identity.interface.click\";\n{caller}"),
                    ["identity.interface.click".to_string()],
                ),
            ],
        );
        let legacy = ClickProject::new(
            "caller.click",
            [ClickModuleSource::new(
                "caller.click",
                format!("{caller}\nextern {contract}"),
                [],
            )],
        );
        let sources = [(
            "caller.c",
            "int caller(int x) { return external_identity(x); }",
        )];
        let inputs = ProgramInputs::Bundle(sources.to_vec());
        let (before, verified) = verify_project_with_summary(&legacy, &inputs).unwrap();
        verified.unwrap();
        let (after, verified) = verify_project_with_summary(&interface, &inputs).unwrap();
        verified.unwrap();
        assert_eq!(after.assumptions, before.assumptions);
        let [assumption] = after.assumptions["caller"].as_slice() else {
            panic!("expected the interface contract to be reported");
        };
        assert_eq!(assumption.name, "external_identity");
        assert_eq!(assumption.family, ModelFamily::Extern);
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn c_interface_constants_link_as_stable_values() {
        let interface = r#"FILE *const stdout;
const int32 library_status;
FILE* library_output() { ensures result == stdout; }
"#;
        let native = r#"typedef struct stream { int count; } FILE;
extern FILE *const stdout;
extern const int library_status;
extern FILE *library_output(void);
FILE *output(void) { FILE *copy = stdout; return copy; }
int status(void) { return library_status; }
FILE *via_library(void) { return library_output(); }
"#;
        let sidecar = r#"verifying "caller.c";
FILE* output() { ensures result == stdout; }
int32 status() { ensures result == library_status; }
FILE* via_library() { ensures result == stdout; }
"#;
        let verify = |interface: &str, native: &str, sidecar: &str| {
            let project = ClickProject::new(
                "caller.click",
                [
                    ClickModuleSource::new("values.interface.click", interface, []),
                    ClickModuleSource::new(
                        "caller.click",
                        format!("import \"values.interface.click\";\n{sidecar}"),
                        ["values.interface.click".to_string()],
                    ),
                ],
            );
            let inputs = ProgramInputs::Bundle(vec![("caller.c", native)]);
            let (summary, result) = verify_project_with_summary(&project, &inputs)?;
            result?;
            Ok::<_, ClickError>(summary)
        };
        let summary = verify(interface, native, sidecar).unwrap_or_else(|error| panic!("{error}"));
        assert!(summary.assumptions["output"].iter().any(|assumption| {
            assumption.name == "stdout" && assumption.family == ModelFamily::CLibrary
        }));
        let nonnull = sidecar.replace("result == stdout", "result != 0");
        assert!(verify(interface, native, &nonnull).is_err());
        let mutable = native.replace("FILE *const stdout", "FILE *stdout");
        let error = verify(interface, &mutable, sidecar).expect_err("mutable C object");
        assert!(
            error
                .message()
                .contains("does not match the const declaration"),
            "{error}"
        );
        let error = verify("", native, sidecar).expect_err("missing library declaration");
        assert!(error.message().contains("but has no definition"), "{error}");
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn standalone_theorems_share_linked_library_values_with_c() {
        let interface = r#"FILE *const default_stream;
theorem default_nonnull() {
    ensures default_stream != 0;
}
"#;
        let caller = r#"import "values.interface.click";
verifying "caller.c";

theorem linked_stream_is_nonnull() {
    ensures default_stream != 0 by {
        apply(default_nonnull());
        close();
    }
}

theorem a_parameter_can_shadow_a_library_value(default_stream: int32) {
    requires default_stream == 0;
    ensures default_stream == 0 by { close(); }
}

FILE* output() {
    ensures result != 0;
} by {
    step_until(function.exit);
    apply(default_nonnull());
    close();
}
"#;
        let native = r#"typedef struct stream { int count; } FILE;
extern FILE *const default_stream;
FILE *output(void) { return default_stream; }
"#;
        let project = ClickProject::new(
            "caller.click",
            [
                ClickModuleSource::new("values.interface.click", interface, []),
                ClickModuleSource::new(
                    "caller.click",
                    caller,
                    ["values.interface.click".to_string()],
                ),
            ],
        );
        let sources = ProgramInputs::Bundle(vec![("caller.c", native)]);
        let (summary, verified) = verify_project_with_summary(&project, &sources).unwrap();
        verified.unwrap_or_else(|error| panic!("{error}"));
        assert!(
            summary
                .interface_theorem_assumptions
                .contains("default_nonnull")
        );
        assert!(summary.assumptions["output"].iter().any(|assumption| {
            assumption.name == "default_stream" && assumption.family == ModelFamily::CLibrary
        }));

        let mutable = native.replace("FILE *const default_stream", "FILE *default_stream");
        let error = verify_project_with_summary(
            &project,
            &ProgramInputs::Bundle(vec![("caller.c", &mutable)]),
        )
        .expect_err("an interface theorem cannot assume a mutable object is stable");
        assert!(
            error
                .message()
                .contains("requires a matching linked const declaration"),
            "{error}"
        );
    }

    #[test]
    #[cfg(not(feature = "fast-gate"))]
    #[ignore = "nightly: 0.5s in the parallel gate"]
    fn proofless_interface_theorems_are_assumptions_for_consumers() {
        let export = r#"theorem library_value(n: int32) {
    requires n > 0;
    ensures n != 41;
}"#;
        let caller = r#"import "values.interface.click";
theorem caller(n: int32) {
    requires n > 0;
    ensures n != 41 by {
        apply(library_value(n));
        close();
    }
}"#;
        let project = |source: &str| {
            ClickProject::new(
                "caller.click",
                [
                    ClickModuleSource::new("values.interface.click", export, []),
                    ClickModuleSource::new(
                        "caller.click",
                        source,
                        ["values.interface.click".to_string()],
                    ),
                ],
            )
        };
        let inputs = ProgramInputs::Bundle(vec![]);
        let (summary, result) = verify_project_with_summary(&project(caller), &inputs).unwrap();
        result.unwrap();
        assert_eq!(
            summary.interface_theorem_assumptions,
            BTreeSet::from(["library_value".into()])
        );
        assert_eq!(summary.selected_proof_count, 1);

        let no_premise = caller.replace("    requires n > 0;\n", "");
        let (_, result) = verify_project_with_summary(&project(&no_premise), &inputs).unwrap();
        assert!(
            result.is_err(),
            "an assumed interface theorem still requires its premises"
        );

        let verify_declaration = |identity: &str, source: &str| {
            verify_project_with_summary(
                &ClickProject::new(identity, [ClickModuleSource::new(identity, source, [])]),
                &inputs,
            )
            .unwrap()
        };
        let (summary, result) = verify_declaration("values.interface.click", export);
        result.unwrap();
        assert_eq!(summary.selected_proof_count, 0);

        let (summary, result) = verify_declaration("values.click", export);
        assert!(result.is_err(), "an ordinary theorem must be proved");
        assert!(summary.interface_theorem_assumptions.is_empty());
        let with_proof = export.replace("ensures n != 41;", "ensures n != 41 by { close(); }");
        let (summary, result) = verify_declaration("values.interface.click", &with_proof);
        assert!(result.is_err(), "proofs written in interfaces are checked");
        assert!(summary.interface_theorem_assumptions.is_empty());
    }

    #[test]
    fn an_interface_cannot_select_program_bodies_or_prove_its_contracts() {
        for (source, expected) in [
            ("verifying \"body.c\";", "interface file cannot select"),
            (
                "int32 f() { ensures result == 1; } by { close(); }",
                "external function contracts cannot carry proof",
            ),
        ] {
            let project = ClickProject::new(
                "entry.interface.click",
                [ClickModuleSource::new("entry.interface.click", source, [])],
            );
            let error = resolve_click_project(&project, &[("body.c", "int f(void) { return 1; }")])
                .unwrap_err();
            assert!(error.message().contains(expected), "{error}");
        }
    }

    #[test]
    fn imported_verifying_keeps_entry_sources_and_collisions_are_rejected() {
        let verifying = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new("library.click", "verifying \"library.c\";", []),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; theorem ok() { ensures 0 == 0 by close(); }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let file = resolve_click_project(&verifying, &[]).expect("imported sources stay local");
        assert!(file.verifying_sources().is_empty());

        let collision = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new("left.click", "function same(x: int32) -> int32 { x }", []),
                ClickModuleSource::new("right.click", "function same(x: int32) -> int32 { x }", []),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"left.click\"; import \"right.click\";",
                    ["left.click".to_string(), "right.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&collision, &[])
            .expect_err("unqualified imported names must not be ambiguous");
        assert!(error.message().contains("left.click"), "{error}");
        assert!(error.message().contains("right.click"), "{error}");

        let local_collision = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "library.click",
                    "function same(x: int32) -> int32 { x }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"library.click\"; function same(x: int32) -> int32 { x }",
                    ["library.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&local_collision, &[])
            .expect_err("a local declaration cannot shadow an imported declaration");
        assert!(error.message().contains("library.click"), "{error}");
        assert!(error.message().contains("entry.click"), "{error}");

        let builtin_collision = ClickProject::new(
            "entry.click",
            [ClickModuleSource::new(
                "entry.click",
                "function to_int32(x: int32) -> int32 { x }",
                [],
            )],
        );
        let error = resolve_click_project(&builtin_collision, &[])
            .expect_err("a declaration cannot shadow a built-in conversion");
        assert!(error.message().contains("built-in"), "{error}");
    }

    #[test]
    fn diamond_deduplicates_shared_declarations_and_import_order() {
        let modules = [
            ClickModuleSource::new("shared.click", "spec enum Shared { One, }", []),
            ClickModuleSource::new(
                "left.click",
                "import \"shared.click\"; function left(x: Shared) -> Shared { x }",
                ["shared.click".to_string()],
            ),
            ClickModuleSource::new(
                "right.click",
                "import \"shared.click\"; function right(x: Shared) -> Shared { x }",
                ["shared.click".to_string()],
            ),
            ClickModuleSource::new(
                "entry.click",
                "import \"right.click\"; import \"left.click\"; theorem ok() { ensures 0 == 0 by close(); }",
                ["right.click".to_string(), "left.click".to_string()],
            ),
        ];
        let first = ClickProject::new("entry.click", modules.clone());
        let mut reversed = modules;
        reversed[3] = ClickModuleSource::new(
            "entry.click",
            "import \"left.click\"; import \"right.click\"; theorem ok() { ensures 0 == 0 by close(); }",
            ["left.click".to_string(), "right.click".to_string()],
        );
        let second = ClickProject::new("entry.click", reversed);
        let first_file = resolve_click_project(&first, &[]).expect("first diamond");
        let second_file = resolve_click_project(&second, &[]).expect("reordered diamond");
        assert_eq!(
            first_file
                .algebraic_type_definitions()
                .iter()
                .filter(|definition| definition.name() == "Shared")
                .count(),
            1
        );
        assert_eq!(
            first_file.click_function_definitions(),
            second_file.click_function_definitions()
        );
    }

    #[test]
    fn import_and_theorem_cycles_are_rejected_before_selection() {
        let import_cycle = ClickProject::new(
            "a.click",
            [
                ClickModuleSource::new(
                    "a.click",
                    "import \"b.click\"; theorem a() { ensures 0 == 0 by close(); }",
                    ["b.click".to_string()],
                ),
                ClickModuleSource::new(
                    "b.click",
                    "import \"a.click\"; theorem b() { ensures 0 == 0 by close(); }",
                    ["a.click".to_string()],
                ),
            ],
        );
        assert!(
            resolve_click_project(&import_cycle, &[])
                .unwrap_err()
                .message()
                .contains("import cycle")
        );

        let theorem_cycle = ClickProject::new(
            "cycle.click",
            [ClickModuleSource::new(
                "cycle.click",
                r#"
theorem a() { ensures 0 == 0 by { apply(b()); close(); } }
theorem b() { ensures 0 == 0 by { apply(a()); close(); } }
"#,
                [],
            )],
        );
        assert!(
            resolve_click_project(&theorem_cycle, &[])
                .unwrap_err()
                .message()
                .contains("circular theorem justification")
        );

        let self_cycle = ClickProject::new(
            "self.click",
            [ClickModuleSource::new(
                "self.click",
                "theorem self_cycle() { ensures 0 == 0 by { apply(self_cycle()); close(); } }",
                [],
            )],
        );
        assert!(
            resolve_click_project(&self_cycle, &[])
                .unwrap_err()
                .message()
                .contains("self_cycle -> self_cycle")
        );

        let invalid_recursion = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "bad.click",
                    "function recurse(x: int32) -> int32 { recurse(x) }",
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"bad.click\"; theorem selected() { ensures 0 == 0 by close(); }",
                    ["bad.click".to_string()],
                ),
            ],
        );
        let error = resolve_click_project(&invalid_recursion, &[])
            .expect_err("partial selection must not hide invalid recursion");
        assert!(error.message().contains("recurse"), "{error}");

        let checked_recursion = ClickProject::new(
            "entry.click",
            [
                ClickModuleSource::new(
                    "good.click",
                    r#"
spec enum Countdown { Done, More(Countdown), }
function finish(x: Countdown) -> int32 decreases x {
    match x { Countdown::Done => 0, Countdown::More(previous) => finish(previous), }
}
"#,
                    [],
                ),
                ClickModuleSource::new(
                    "entry.click",
                    "import \"good.click\"; theorem selected() { ensures 0 == 0 by close(); }",
                    ["good.click".to_string()],
                ),
            ],
        );
        resolve_click_project(&checked_recursion, &[])
            .expect("the existing checked structural recursion rule remains valid");
    }
}
