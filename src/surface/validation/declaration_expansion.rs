use super::constructor_inference::{CallKind, ConstructorTypes, SavedTypes, Site};
use super::*;
use crate::persistent::PersistentMap;
use std::sync::Arc;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/validation/declaration_expansion.rs");
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct DeclaredResourceInfo {
    fields: std::sync::Arc<BTreeMap<String, (usize, ClickType)>>,
    witnesses: std::sync::Arc<BTreeMap<String, InterfaceType>>,
    field_schema: Option<crate::kernel::ResourceFieldSchema>,
    parameter_types: Vec<InterfaceType>,
    resource_parameter_families: Vec<String>,
    kind: ResourceKind,
    has_fields: bool,
    /// Declared `authorized resource`.
    authorized: bool,
    /// Each matched-arm child slot of this resource and the resource that
    /// slot declares, or `None` when two arms give one slot name different
    /// resources. A child may name another declared resource, so the slot's
    /// family is a property of this definition rather than of the proof.
    child_slots: std::sync::Arc<BTreeMap<String, Option<String>>>,
    /// The field this resource's body matches on, and each arm's child slots
    /// with their resources ([`CompositeResourceBody::arm_child_slot_resources`]).
    arm_child_slots: std::sync::Arc<Option<(String, BTreeMap<String, BTreeMap<String, String>>)>>,
}

impl DeclaredResourceInfo {
    fn token(parameter_types: Vec<InterfaceType>) -> Self {
        Self {
            fields: Default::default(),
            field_schema: None,
            has_fields: false,
            authorized: false,
            resource_parameter_families: Vec::new(),
            parameter_types,
            kind: ResourceKind::Token,
            witnesses: Default::default(),
            child_slots: Default::default(),
            arm_child_slots: Default::default(),
        }
    }
}

/// Declared resources plus what the expansion has learned about the resource
/// instances a proof names. `let { slot: name } = unfold(parent)` introduces
/// `name` before any definition is available to the parser, so the parser
/// records the parent's family provisionally and the slot decides the real
/// one here.
struct DeclaredResourceScope {
    /// Whether the family rules apply: only `authorized` families are
    /// counted. The standard library's own expansion applies none.
    family_rules: bool,
    definitions: Arc<BTreeMap<String, DeclaredResourceInfo>>,
    /// What the current proof path has fixed about each instance identity,
    /// in source order. A proof name keeps one identity in its declaration,
    /// so two alternative arms can bind it to different resources; each arm
    /// starts from the state before the alternatives ([`Self::alternatives`]).
    families: std::cell::RefCell<PersistentMap<InstanceId, InstanceFamily>>,
    /// The previous value of each `families` entry changed since the
    /// declaration began, so an arm's changes can be undone.
    family_log: std::cell::RefCell<Vec<(InstanceId, Option<InstanceFamily>)>>,
    /// The innermost proof match selecting each instance and field.
    selected_arms: std::cell::RefCell<PersistentMap<(InstanceId, String), String>>,
    unowned_resource_parameters: std::cell::RefCell<Arc<BTreeMap<InstanceId, SurfaceBinder>>>,
    /// The enclosing C function's parameters of signed character pointer
    /// type. A resource argument naming one, passed to `uint8` bytes, is
    /// read through its explicit byte view, as a predicate argument is.
    character_parameters: std::cell::RefCell<Arc<BTreeSet<String>>>,
    /// Fills in the type arguments of constructors that leave them out.
    constructors: ConstructorTypes,
}

/// Save the lexical environment of an implicit step proof until the
/// prover supplies its goal. All tables share immutable roots. Expanding
/// a proof starts a new family log and cannot change its enclosing path.
pub(in crate::surface) struct StepScope {
    family_rules: bool,
    definitions: Arc<BTreeMap<String, DeclaredResourceInfo>>,
    families: PersistentMap<InstanceId, InstanceFamily>,
    selected_arms: PersistentMap<(InstanceId, String), String>,
    unowned_resource_parameters: Arc<BTreeMap<InstanceId, SurfaceBinder>>,
    character_parameters: Arc<BTreeSet<String>>,
    constructors: SavedTypes,
}

impl StepScope {
    fn open(&self) -> DeclaredResourceScope {
        DeclaredResourceScope {
            family_rules: self.family_rules,
            definitions: self.definitions.clone(),
            families: self.families.clone().into(),
            family_log: Default::default(),
            selected_arms: self.selected_arms.clone().into(),
            unowned_resource_parameters: self.unowned_resource_parameters.clone().into(),
            character_parameters: self.character_parameters.clone().into(),
            constructors: self.constructors.open(),
        }
    }
}

impl StepBody {
    pub(in crate::surface) fn expand_for_goal(
        &self,
        goal: &SyntaxProposition,
    ) -> Result<SourceProof, ClickError> {
        let proof = SourceProof::Script(self.tactics.clone());
        match &self.scope {
            // This is the same type-checking pass as file expansion,
            // even though the obligation has become available later.
            Some(scope) => expand_declared_resource_proof_of(proof, Some(goal), &scope.open())
                .map_err(|error| error.with_kind(ClickErrorKind::Type)),
            None => Ok(proof),
        }
    }
}

impl DeclaredResourceScope {
    fn snapshot(&self) -> StepScope {
        StepScope {
            family_rules: self.family_rules,
            definitions: self.definitions.clone(),
            families: self.families.borrow().clone(),
            selected_arms: self.selected_arms.borrow().clone(),
            unowned_resource_parameters: self.unowned_resource_parameters.borrow().clone(),
            character_parameters: self.character_parameters.borrow().clone(),
            constructors: self.constructors.snapshot(),
        }
    }

    /// Binder IDs are allocated by each module's parser. Only the enclosing
    /// declaration gives them meaning; another declaration (especially in an
    /// importer) may reuse an ID for a different resource family. Clear only
    /// the preceding declaration's learned instances, retaining the shared
    /// immutable resource definitions without a per-declaration clone.
    fn begin_declaration(&self) {
        self.families.take();
        self.family_log.borrow_mut().clear();
        self.unowned_resource_parameters.take();
        self.character_parameters.take();
    }

    /// `arguments` of a resource whose parameters have `parameter_types`,
    /// expanded, with the C-string bridge of a predicate argument: a bare
    /// name of a signed character pointer parameter passed to `uint8` bytes
    /// becomes its explicit byte view
    /// ([`crate::surface::lowering::character_byte_view`]).
    fn expand_arguments(
        &self,
        arguments: Vec<SyntaxTerm>,
        parameter_types: &[InterfaceType],
    ) -> Result<Vec<SyntaxTerm>, ClickError> {
        let character_parameters = self.character_parameters.borrow();
        arguments
            .into_iter()
            .enumerate()
            .map(|(index, argument)| {
                let named = match &argument {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(name),
                    ))
                    | SyntaxTerm::Binding(name)
                    | SyntaxTerm::ProgramBinding(name) => Some(name.as_str()),
                    _ => None,
                };
                match (named, parameter_types.get(index)) {
                    (
                        Some(name),
                        Some(
                            InterfaceType::Pointer(interned!(InterfaceType::UInt8))
                            | InterfaceType::Array(interned!(InterfaceType::UInt8), _),
                        ),
                    ) if character_parameters.contains(name) => {
                        Ok(crate::surface::lowering::character_byte_view(name))
                    }
                    _ => expand_declared_resource_expression(argument, self),
                }
            })
            .collect()
    }

    fn get(&self, name: &str) -> Option<&DeclaredResourceInfo> {
        self.definitions.get(name)
    }

    fn contains_key(&self, name: &str) -> bool {
        self.definitions.contains_key(name)
    }

    fn family(&self, identity: InstanceId) -> Option<InstanceFamily> {
        self.families.borrow().get(&identity).cloned()
    }

    fn set_family(&self, identity: InstanceId, family: Option<InstanceFamily>) {
        let previous = self.family(identity);
        if previous != family {
            match family {
                Some(family) => self.families.borrow_mut().insert(identity, family),
                None => self.families.borrow_mut().remove(&identity),
            }
            self.family_log.borrow_mut().push((identity, previous));
        }
    }

    /// The resource of the instance `identity`, if the current path has
    /// fixed it.
    fn instance_resource(&self, identity: InstanceId) -> Option<String> {
        match self.family(identity)? {
            InstanceFamily::Child(name) | InstanceFamily::Instance(name) => Some(name),
            InstanceFamily::FieldValue | InstanceFamily::Ambiguous(_) => None,
        }
    }

    /// Refuses a use of `name` when alternative paths bound it to
    /// instances of different resources.
    fn refuse_ambiguous(&self, identity: InstanceId, name: &str) -> Result<(), ClickError> {
        match self.family(identity) {
            Some(InstanceFamily::Ambiguous(resources)) => Err(ClickError::new(format!(
                "`{name}` names a `{}` instance on one path and a `{}` instance on another; give each its own name",
                resources.0, resources.1
            ))),
            _ => Ok(()),
        }
    }

    /// Record the resource of `identity`. An explicit `fold(name(...), ...)`
    /// construction names its own resource, so it also replaces whatever
    /// child slot the identity was introduced by.
    fn record_instance(&self, identity: InstanceId, name: &str, construction: bool) {
        if !construction && matches!(self.family(identity), Some(InstanceFamily::Child(_))) {
            return;
        }
        self.set_family(identity, Some(InstanceFamily::Instance(name.to_string())));
    }

    fn record_field_binder(&self, identity: InstanceId) {
        self.set_family(identity, Some(InstanceFamily::FieldValue));
    }

    fn record_child(&self, identity: InstanceId, name: &str) {
        self.set_family(identity, Some(InstanceFamily::Child(name.to_string())));
    }

    /// The resource slot `slot` of `parent`'s instance `identity` owns in
    /// the arm an enclosing proof `match` on its matched field selects.
    fn selected_arm_slot(&self, identity: InstanceId, parent: &str, slot: &str) -> Option<String> {
        let info = self.get(parent)?;
        let (field, arms) = info.arm_child_slots.as_ref().as_ref()?;
        let selected = self.selected_arms.borrow();
        let variant = selected.get(&(identity, field.clone()))?;
        arms.get(variant)?.get(slot).cloned()
    }

    /// Begins alternative arms: each arm ([`Self::arm`]) starts from the
    /// state here, and [`Self::finish_alternatives`] joins them.
    fn begin_alternatives(&self) -> Alternatives {
        Alternatives {
            start: self.family_log.borrow().len(),
            outcomes: Default::default(),
        }
    }

    /// Expands one alternative arm, then undoes its changes, keeping what
    /// it left for the identities it changed.
    fn arm<T>(
        &self,
        alternatives: &Alternatives,
        expand: impl FnOnce() -> Result<T, ClickError>,
    ) -> Result<T, ClickError> {
        let expanded = expand()?;
        let changes = self.family_log.borrow_mut().split_off(alternatives.start);
        let mut outcome = BTreeMap::new();
        for (identity, _) in &changes {
            outcome
                .entry(*identity)
                .or_insert_with(|| self.family(*identity));
        }
        let mut families = self.families.borrow_mut();
        for (identity, previous) in changes.into_iter().rev() {
            match previous {
                Some(family) => families.insert(identity, family),
                None => families.remove(&identity),
            };
        }
        alternatives.outcomes.borrow_mut().push(outcome);
        Ok(expanded)
    }

    /// After alternative arms, an instance holds what every arm agrees on.
    /// An arm that left it alone agrees with the state before them, unless
    /// that held nothing. Arms that gave it different resources leave it
    /// ambiguous, so a later use is refused rather than read with one arm's
    /// resource. The work is the arms' own changes.
    fn finish_alternatives(&self, alternatives: Alternatives) {
        let outcomes = alternatives.outcomes.into_inner();
        let changed = outcomes
            .iter()
            .flat_map(BTreeMap::keys)
            .copied()
            .collect::<BTreeSet<_>>();
        for identity in changed {
            let before = self.family(identity);
            let joined = outcomes
                .iter()
                .map(|outcome| outcome.get(&identity).cloned().unwrap_or(before.clone()))
                .reduce(join_instance_families)
                .flatten();
            self.set_family(identity, joined);
        }
    }
}

/// Alternative arms in progress ([`DeclaredResourceScope::begin_alternatives`]).
struct Alternatives {
    start: usize,
    outcomes: std::cell::RefCell<Vec<BTreeMap<InstanceId, Option<InstanceFamily>>>>,
}

fn join_instance_families(
    left: Option<InstanceFamily>,
    right: Option<InstanceFamily>,
) -> Option<InstanceFamily> {
    use InstanceFamily::*;
    let (left, right) = match (left, right) {
        (None, family) | (family, None) => return family,
        (Some(left), Some(right)) => (left, right),
    };
    match (left, right) {
        (Ambiguous(resources), _) | (_, Ambiguous(resources)) => Some(Ambiguous(resources)),
        (left, right) if left == right => Some(left),
        (FieldValue, _) | (_, FieldValue) => Some(FieldValue),
        (Child(left) | Instance(left), Child(right) | Instance(right)) if left == right => {
            Some(Child(left))
        }
        (Child(left) | Instance(left), Child(right) | Instance(right)) => {
            Some(Ambiguous(Box::new((left, right))))
        }
    }
}

/// What a proof path has fixed about one resource instance identity.
#[derive(Clone, Debug, PartialEq, Eq)]
enum InstanceFamily {
    /// A child an unfold introduced, of its slot's resource. A later use
    /// under another resource keeps the slot's: the parser could only
    /// record the parent's.
    Child(String),
    /// An instance of a resource a declaration, fold or call named.
    Instance(String),
    /// A name an unfold pattern bound to a scalar field's value.
    FieldValue,
    /// Alternative paths gave it these two resources.
    Ambiguous(Box<(String, String)>),
}

// Only immutable surface syntax is shared. Lowered environments, authorities,
// and certificates must still be constructed in each verification session.
// Only a successful parse is shared: the parse charges the run that performs
// it, so a run whose budget or containment bound expires mid-parse fails that
// run alone instead of every later run in the process.
static LIBRARY_MODULES: std::sync::OnceLock<Vec<LibraryModule>> = std::sync::OnceLock::new();
static STANDARD_LIBRARY_INITIALIZATION: std::sync::Mutex<()> = std::sync::Mutex::new(());
/// Every library selection built in this process, by its module mask. A
/// selection is a few modules' declarations, and a process sees at most one
/// per distinct set of library imports, so each is built once and kept.
static LIBRARY_SELECTIONS: std::sync::Mutex<BTreeMap<u64, &'static LibrarySelection>> =
    std::sync::Mutex::new(BTreeMap::new());

#[cfg(test)]
static STANDARD_LIBRARY_PARSES: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

/// The Click library modules every file sees without an import. A C
/// program's declarations bring the library interfaces they name, such as
/// `click::c::string`; see `ProgramLayouts::library_modules`.
const IMPLICIT_LIBRARY_MODULES: &[&str] = &[
    "library/primitives.click",
    "library/nat.click",
    "library/list.click",
    "library/option.click",
    "library/result.click",
    "library/int_range.click",
];

/// The `library/` identities of the implicit Click library modules.
pub(in crate::surface) fn implicit_library_modules() -> impl Iterator<Item = &'static str> {
    IMPLICIT_LIBRARY_MODULES.iter().copied()
}

/// One parsed Click library module and the mask of the modules it needs: its
/// own bit and those of its library imports, transitively.
struct LibraryModule {
    file: ClickFile,
    closure: u64,
    next_resource_field_variable: u64,
}

/// The declarations of a set of Click library modules in library order, with
/// a name index of its theorems.
#[derive(Debug)]
pub(in crate::surface) struct LibrarySelection {
    pub(in crate::surface) file: ClickFile,
    /// No local proof ordinals escape the checked library.
    pub(in crate::surface) exported_bounds: Arc<bounds::Catalog>,
    theorem_index: BTreeMap<String, usize>,
    theorem_conclusions: planning::theorems::TheoremConclusionIndex,
    next_resource_field_variable: u64,
}

impl LibrarySelection {
    pub(in crate::surface) fn next_resource_field_variable(&self) -> u64 {
        self.next_resource_field_variable
    }

    /// The library's function blocks, which lead
    /// [`combined_external_function_blocks`].
    pub(in crate::surface) fn function_blocks(&'static self) -> &'static [FunctionBlock] {
        self.file.function_blocks()
    }

    pub(in crate::surface) fn resource_definitions(&'static self) -> &'static [ResourceDefinition] {
        self.file.resource_definitions()
    }

    pub(in crate::surface) fn theorem_definitions(&'static self) -> &'static [TheoremDefinition] {
        self.file.theorem_definitions()
    }

    pub(in crate::surface) fn theorem_index(&'static self) -> &'static BTreeMap<String, usize> {
        &self.theorem_index
    }

    pub(in crate::surface) fn theorem_conclusions(
        &'static self,
    ) -> &'static planning::theorems::TheoremConclusionIndex {
        &self.theorem_conclusions
    }
}

thread_local! {
    // Only this thread's setup work affects a module's measured charge.
    // Other threads may be initializing unrelated selections concurrently.
    static LIBRARY_SETUPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(in crate::surface) fn library_setup_count() -> usize {
    LIBRARY_SETUPS.get()
}

fn library_modules() -> Result<&'static [LibraryModule], ClickError> {
    if let Some(modules) = LIBRARY_MODULES.get() {
        return Ok(modules);
    }
    let _initializing = STANDARD_LIBRARY_INITIALIZATION
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    if let Some(modules) = LIBRARY_MODULES.get() {
        return Ok(modules);
    }
    #[cfg(test)]
    STANDARD_LIBRARY_PARSES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    LIBRARY_SETUPS.set(library_setup_count() + 1);
    let modules = load_library_modules(CLICK_LIBRARY_MODULES)?;
    Ok(LIBRARY_MODULES.get_or_init(|| modules))
}

/// The variadic interface is needed while parsing the prelude's own
/// extern declarations and while preparing C units, before a sidecar
/// selects its modules. Bootstrap just the declarations those types use
/// through the ordinary library loader. Publish only a successful result
/// so a budget refusal cannot poison a later verification.
pub(in crate::surface) fn variadic_types()
-> Result<&'static crate::languages::c::variadic::Types, String> {
    use crate::languages::c::variadic::{STDARG_MODULE, Types};
    static TYPES: std::sync::OnceLock<Types> = std::sync::OnceLock::new();
    if let Some(types) = TYPES.get() {
        return Ok(types);
    }
    let selected: Vec<_> = CLICK_LIBRARY_MODULES
        .iter()
        .copied()
        .filter(|(path, _)| {
            matches!(
                *path,
                "library/primitives.click"
                    | "library/nat.click"
                    | "library/list.click"
                    | "library/option.click"
                    | STDARG_MODULE
            )
        })
        .collect();
    let modules = load_library_modules(&selected).map_err(|e| e.message().to_owned())?;
    let definitions = modules
        .into_iter()
        .flat_map(|module| module.file.algebraic_type_definitions)
        .collect::<Vec<_>>();
    let types = Types::resolve(crate::surface::datatype_declarations::compile(
        &definitions,
    )?)?;
    Ok(TYPES.get_or_init(|| types))
}

/// The `let` value parameters of the Click library's declaration of the C
/// function `name`: `strlen`'s `let n: uint64;` is `n`. A call map in a
/// program's sidecar names them.
pub(in crate::surface) fn library_program_function_value_parameters(
    name: &str,
) -> Result<Vec<String>, ClickError> {
    Ok(library_modules()?
        .iter()
        .flat_map(|module| module.file.function_blocks())
        .find(|block| block.is_external() && block.signature().name() == name)
        .map(|block| {
            let parameters = block.signature().parameters();
            parameters[parameters.len() - block.witness_count()..]
                .iter()
                .map(|parameter| parameter.name().to_string())
                .collect()
        })
        .unwrap_or_default())
}

/// The library modules visible to `file`: the implicit modules and the
/// file's own library imports, each with its library imports.
fn library_mask(file: &ClickFile) -> Result<u64, ClickError> {
    let modules = library_modules()?;
    let mut mask = 0;
    for identity in IMPLICIT_LIBRARY_MODULES
        .iter()
        .copied()
        .chain(file.library_imports().iter().map(String::as_str))
    {
        let index = library_module_index(identity)?;
        mask |= modules[index].closure;
    }
    Ok(mask)
}

fn library_module_index(identity: &str) -> Result<usize, ClickError> {
    CLICK_LIBRARY_MODULES
        .iter()
        .position(|(module, _)| *module == identity)
        .ok_or_else(|| ClickError::new(format!("unknown Click library module `{identity}`")))
}

/// The Click library as `file` sees it.
pub(in crate::surface) fn file_library(
    file: &ClickFile,
) -> Result<&'static LibrarySelection, ClickError> {
    library_selection(library_mask(file)?)
}

/// Every Click library module. The library's own proofs are checked against
/// this, and a library theorem cited by a certified proof is checked once
/// against the declarations before it.
pub(in crate::surface) fn full_library() -> Result<&'static LibrarySelection, ClickError> {
    library_selection((1u64 << CLICK_LIBRARY_MODULES.len()) - 1)
}

fn library_selection(mask: u64) -> Result<&'static LibrarySelection, ClickError> {
    let modules = library_modules()?;
    if let Some(selection) = LIBRARY_SELECTIONS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .get(&mask)
    {
        return Ok(selection);
    }
    LIBRARY_SETUPS.set(library_setup_count() + 1);
    // Built outside the lock: two runs that race build equal selections, and
    // the first one stored is kept. A selection can first be needed in the
    // middle of a proof, and expansion resets the thread's ambient proof
    // source and diagnostic naming, so it is built on its own thread.
    let (file, theorem_index, exported_bounds) = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("click-library-selection".to_string())
            .stack_size(64 * 1024 * 1024)
            .spawn_scoped(scope, || build_library_selection(modules, mask))
            .map_err(|error| {
                ClickError::new(format!(
                    "could not build a Click library selection: {error}"
                ))
            })?
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })?;
    let mut selections = LIBRARY_SELECTIONS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    Ok(*selections.entry(mask).or_insert_with(|| {
        Box::leak(Box::new(LibrarySelection {
            theorem_conclusions: {
                let mut index = planning::theorems::TheoremConclusionIndex::default();
                for (ordinal, theorem) in file.theorem_definitions().iter().enumerate() {
                    if !theorem.is_bound_law() {
                        index.insert(theorem, ordinal);
                    }
                }
                index
            },
            file,
            theorem_index,
            exported_bounds,
            next_resource_field_variable: modules.last().map_or(
                crate::surface::lowering::FIRST_RESOURCE_FIELD_VARIABLE,
                |module| module.next_resource_field_variable,
            ),
        }))
    }))
}

/// The library module position of each Click library theorem.
fn library_theorem_owners() -> Result<&'static BTreeMap<String, usize>, ClickError> {
    static OWNERS: std::sync::OnceLock<BTreeMap<String, usize>> = std::sync::OnceLock::new();
    let modules = library_modules()?;
    Ok(OWNERS.get_or_init(|| {
        modules
            .iter()
            .enumerate()
            .flat_map(|(index, module)| {
                module
                    .file
                    .theorem_definitions()
                    .iter()
                    .map(move |theorem| (theorem.name().to_string(), index))
            })
            .collect()
    }))
}

/// Refuses a theorem a proof in `file` cites by name when the theorem is
/// declared in a Click library module that `file` does not see.
pub(in crate::surface) fn reject_unimported_library_citations(
    file: &ClickFile,
    local: &ClickFile,
) -> Result<(), ClickError> {
    // Library theorems are cited by their qualified identity, so a file
    // theorem may share a library theorem's bare name.
    let owners = library_theorem_owners()?;
    let mut cited = crate::surface::AppliedProofs::default();
    for theorem in local.theorem_definitions() {
        for clause in theorem.ensures() {
            crate::surface::collect_applied_theorems_from_proof(&clause.proof, &mut cited);
        }
    }
    for function in local.function_blocks() {
        if let Some(proof) = function.grouped_proof() {
            crate::surface::collect_applied_theorems_from_proof(proof, &mut cited);
        }
        for clause in function.ensures() {
            crate::surface::collect_applied_theorems_from_proof(&clause.proof, &mut cited);
        }
    }
    let cited = cited.theorems;
    if cited.is_empty() {
        return Ok(());
    }
    let local = file
        .theorem_definitions()
        .iter()
        .map(|theorem| theorem.name())
        .collect::<BTreeSet<_>>();
    let visible = library_mask(file)?;
    for name in cited.iter().filter(|name| !local.contains(name.as_str())) {
        if let Some(index) = owners.get(name)
            && visible & (1 << index) == 0
        {
            let bare = name.rsplit("::").next().unwrap_or(name);
            return Err(ClickError::new(format!(
                "unknown theorem `{bare}`{}",
                library_import_hint(name)
            )));
        }
    }
    Ok(())
}

/// The Click library modules, in library order, that declare a theorem
/// among `cited` and that a file importing `imported` does not see.
pub(in crate::surface) fn library_modules_to_import<'a>(
    imported: &[String],
    cited: impl IntoIterator<Item = &'a str>,
) -> Vec<&'static str> {
    let Ok(modules) = library_modules() else {
        return Vec::new();
    };
    let mut visible = 0u64;
    for identity in IMPLICIT_LIBRARY_MODULES
        .iter()
        .copied()
        .chain(imported.iter().map(String::as_str))
    {
        if let Ok(index) = library_module_index(identity) {
            visible |= modules[index].closure;
        }
    }
    let cited = cited.into_iter().collect::<BTreeSet<_>>();
    let mut needed = 0u64;
    for (index, module) in modules.iter().enumerate() {
        if visible & (1 << index) == 0
            && module.file.theorem_definitions().iter().any(|theorem| {
                let name = theorem.name();
                cited.contains(name.rsplit("::").next().unwrap_or(name))
            })
        {
            needed |= 1 << index;
        }
    }
    (0..modules.len())
        .filter(|index| needed & (1 << index) != 0)
        .map(|index| CLICK_LIBRARY_MODULES[index].0)
        .collect()
}

/// The note an unknown-name error adds when `name` is declared in a Click
/// library module that is not implicit, so the fix is that module's import.
pub(in crate::surface) fn library_import_hint(name: &str) -> String {
    static OWNERS: std::sync::OnceLock<BTreeMap<String, &'static str>> = std::sync::OnceLock::new();
    let Ok(modules) = library_modules() else {
        return String::new();
    };
    let owners = OWNERS.get_or_init(|| {
        let implicit = IMPLICIT_LIBRARY_MODULES
            .iter()
            .filter_map(|identity| library_module_index(identity).ok())
            .fold(0, |mask, index| mask | modules[index].closure);
        let mut owners = BTreeMap::new();
        for (index, module) in modules.iter().enumerate() {
            if implicit & (1 << index) != 0 {
                continue;
            }
            let identity = CLICK_LIBRARY_MODULES[index].0;
            let file = &module.file;
            let names = file
                .algebraic_type_definitions()
                .iter()
                .map(|definition| definition.name())
                .chain(
                    file.predicate_definitions()
                        .iter()
                        .map(|definition| definition.name()),
                )
                .chain(
                    file.click_function_definitions()
                        .iter()
                        .map(|definition| definition.name()),
                )
                .chain(
                    file.resource_definitions()
                        .iter()
                        .map(|definition| definition.name()),
                )
                .chain(
                    file.theorem_definitions()
                        .iter()
                        .map(|definition| definition.name()),
                )
                .chain(
                    file.function_blocks()
                        .iter()
                        .map(|block| block.signature().name()),
                );
            for name in names {
                owners.insert(name.to_string(), identity);
            }
        }
        owners
    });
    owners.get(name).map_or_else(String::new, |identity| {
        let path = crate::surface::library_module_path(identity);
        // A library proof sees only the theorems declared above it, since
        // built-in bridges apply library theorems by name without a
        // citation, so a later sibling is out of scope and an import would
        // change nothing.
        let proving_in_same_module = crate::surface::ambient_declaration()
            .is_some_and(|declaration| owners.get(declaration.as_str()) == Some(identity));
        if proving_in_same_module {
            format!(
                "; it is declared later in Click library module `{path}`, and a library proof \
                 can cite only theorems declared above it, so move it above this one"
            )
        } else {
            format!("; it is declared in Click library module `{path}`, so add `import {path};`")
        }
    })
}

type LibraryDeclarations = (ClickFile, BTreeMap<String, usize>, Arc<bounds::Catalog>);

fn build_library_selection(
    modules: &[LibraryModule],
    mask: u64,
) -> Result<LibraryDeclarations, ClickError> {
    let mut file = empty_library_file()?;
    // The built-in tuple datatypes are part of every library selection.
    file.algebraic_type_definitions
        .extend(crate::surface::tuples::definitions());
    for (index, module) in modules.iter().enumerate() {
        if mask & (1 << index) != 0 {
            std::sync::Arc::make_mut(&mut file.bounds).import(&module.file.bounds)?;
            append_library_module(&mut file, module.file.clone());
        }
    }
    // Retain the public tables before expansion attaches proof ordinals.
    // Two selections differing only in imports can number the same
    // witnesses differently. Clients depend on the bindings themselves.
    let exported_bounds = file.bounds.clone();
    let mut file = expand_declared_resource_clauses(file)?;
    // The library's contracts are bodiless: each range is elaborated from
    // its block's declared signature.
    crate::surface::lowering::elaborate_contract_range_types(&mut file, &BTreeMap::new());
    crate::surface::lowering::elaborate_definition_range_types(&mut file);
    let theorem_index = file
        .theorem_definitions()
        .iter()
        .enumerate()
        .map(|(index, theorem)| (theorem.name().to_string(), index))
        .collect();
    Ok((file, theorem_index, exported_bounds))
}

/// The whole Click library, for the accessors that are not specific to one
/// file's library imports.
fn standard_library() -> Result<&'static ClickFile, ClickError> {
    Ok(&full_library()?.file)
}

fn empty_library_file() -> Result<ClickFile, ClickError> {
    parser::parse_file_items_for_module(
        "",
        "library",
        0,
        &[],
        &[],
        &[],
        &[],
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeSet::new(),
        &BTreeMap::new(),
        BTreeMap::new(),
        Default::default(),
        None,
        &Default::default(),
    )
    .map(|(file, _)| file)
}

/// Parses each module in library order with the declarations of the modules
/// before it. A module's library imports must name earlier modules.
fn load_library_modules(modules: &[(&str, &str)]) -> Result<Vec<LibraryModule>, ClickError> {
    if modules.len() > 64 {
        return Err(ClickError::new(
            "the Click library has more than 64 modules",
        ));
    }
    let mut loaded: Vec<LibraryModule> = Vec::new();
    // Keep the two schema inputs contiguous. Borrow earlier signatures
    // from their modules. The parser never needs a second copy of the
    // library's theorems, proofs, predicates or function bodies.
    let mut algebraic_types = crate::surface::tuples::definitions();
    let tuple_count = algebraic_types.len();
    let mut prior_resources = Vec::new();
    let mut next_resource_field_variable = crate::surface::lowering::FIRST_RESOURCE_FIELD_VARIABLE;
    for (position, (identity, source)) in modules.iter().enumerate() {
        let callees = loaded
            .iter()
            .flat_map(|module| module.file.function_blocks())
            .map(parser::ImportedCallee::Function)
            .chain(
                loaded
                    .iter()
                    .flat_map(|module| module.file.contract_definitions())
                    .map(parser::ImportedCallee::Contract),
            )
            .collect::<Vec<_>>();
        let resources = prior_resources.iter().collect::<Vec<_>>();
        let (module, _) = parser::parse_file_items_for_module(
            source,
            identity,
            0,
            &algebraic_types[tuple_count..],
            &callees,
            &resources,
            &[],
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeSet::new(),
            &BTreeMap::new(),
            BTreeMap::new(),
            Default::default(),
            None,
            &Default::default(),
        )?;
        if !module.verifying_sources().is_empty()
            || !module.imports().is_empty()
            || module
                .function_blocks()
                .iter()
                .any(|function| !function.is_external())
        {
            return Err(ClickError::new(format!(
                "Click library module `{identity}` must not contain file imports, verifying sources, or body-bearing C function specs"
            )));
        }
        let mut closure = 1u64 << position;
        for import in module.library_imports() {
            let index = modules[..position]
                .iter()
                .position(|(earlier, _)| earlier == import)
                .ok_or_else(|| {
                    ClickError::new(format!(
                        "Click library module `{identity}` imports `{import}`, which is not an earlier library module"
                    ))
                })?;
            closure |= loaded[index].closure;
        }
        let mut module = module;
        let path = crate::surface::library_module_path(identity);
        for theorem in &mut module.theorem_definitions {
            if !theorem.is_bound_law() {
                theorem.name = format!("{path}::{}", theorem.name);
            }
        }
        for function in &mut module.click_function_definitions {
            if !function.name.contains("::")
                && crate::surface::names::is_qualified_declaration(identity, &function.name)
            {
                function.name = format!("{path}::{}", function.name);
            }
        }
        for predicate in &mut module.predicate_definitions {
            if crate::surface::names::is_qualified_declaration(identity, &predicate.name) {
                predicate.name = format!("{path}::{}", predicate.name);
            }
        }
        algebraic_types.extend_from_slice(module.algebraic_type_definitions());
        // Assign field variables in module order so a contract is identical
        // in every cached selection that includes it.
        next_resource_field_variable = crate::surface::lowering::annotate_resource_field_schemas(
            &mut module,
            &prior_resources,
            &algebraic_types,
            next_resource_field_variable,
        )?;
        prior_resources.extend_from_slice(module.resource_definitions());
        loaded.push(LibraryModule {
            file: module,
            closure,
            next_resource_field_variable,
        });
    }
    Ok(loaded)
}

#[cfg(test)]
fn load_standard_library(modules: &[(&str, &str)]) -> Result<ClickFile, ClickError> {
    build_library_selection(&load_library_modules(modules)?, u64::MAX).map(|(file, _, _)| file)
}

/// Appends one library module's declarations after the earlier modules', so
/// the library keeps one declaration order across its files.
fn append_library_module(file: &mut ClickFile, module: ClickFile) {
    std::sync::Arc::make_mut(&mut file.program_function_names).extend(
        module
            .program_function_names
            .iter()
            .map(|(spelling, name)| (spelling.clone(), name.clone())),
    );
    file.imports.extend(module.imports);
    file.library_imports.extend(module.library_imports);
    file.verifying_sources.extend(module.verifying_sources);
    file.algebraic_type_definitions
        .extend(module.algebraic_type_definitions);
    file.predicate_definitions
        .extend(module.predicate_definitions);
    file.click_function_definitions
        .extend(module.click_function_definitions);
    file.resource_definitions
        .extend(module.resource_definitions);
    file.theorem_definitions.extend(module.theorem_definitions);
    file.contract_definitions
        .extend(module.contract_definitions);
    file.function_blocks.extend(module.function_blocks);
    file.cpp_virtual_interfaces
        .extend(module.cpp_virtual_interfaces);
    file.override_contracts.extend(module.override_contracts);
    file.binding_contracts
        .written
        .extend(module.binding_contracts.written);
    file.tactic_definitions.extend(module.tactic_definitions);
}

pub(in crate::surface) fn combined_algebraic_type_definitions(
    file: &ClickFile,
) -> Result<Vec<AlgebraicTypeDefinition>, ClickError> {
    let mut definitions = file_library(file)?.file.algebraic_type_definitions.clone();
    definitions.extend(file.algebraic_type_definitions().iter().cloned());
    Ok(definitions)
}

pub(in crate::surface) fn combined_external_function_blocks(
    file: &ClickFile,
) -> Result<Vec<FunctionBlock>, ClickError> {
    let mut function_blocks = file_library(file)?.file.function_blocks().to_vec();
    function_blocks.extend(file.function_blocks().iter().cloned());
    Ok(function_blocks)
}

/// The parsed standard-library function block whose declaration name is
/// `name`, if the library declares one. A recognized builtin effect is bound
/// to this exact declaration: matching a bare name would let an unrelated
/// user function acquire the effect when it merely shares the spelling.
pub(in crate::surface) fn standard_library_function_block(
    name: &str,
) -> Result<Option<FunctionBlock>, ClickError> {
    Ok(standard_library()?
        .function_blocks()
        .iter()
        .find(|function| function.signature().name() == name)
        .cloned())
}

/// The standard library's expansion. The field schemas and family rules need
/// the library itself, so it applies neither; every verification unit's
/// expansion below applies both.
fn expand_declared_resource_clauses(file: ClickFile) -> Result<ClickFile, ClickError> {
    expand_declarations(file, None, None, &BTreeMap::new())
}

/// Expand a single file against its selected library. Project modules
/// additionally inherit declarations from their checked imports.
pub(in crate::surface) fn expand_declared_resource_clauses_for_project(
    file: ClickFile,
    locals: &BTreeMap<String, parser::FunctionLocals>,
) -> Result<ClickFile, ClickError> {
    let library = file_library(&file)?;
    expand_declarations(file, Some(library), None, locals)
}

/// An imported declaration has already been expanded where it was defined.
/// Its signature participates in inference, but its body is never rewritten
/// in the importer's larger namespace.
pub(in crate::surface) fn expand_module_declarations(
    local: ClickFile,
    imports: &ClickFile,
    locals: &BTreeMap<String, parser::FunctionLocals>,
) -> Result<ClickFile, ClickError> {
    let library = file_library(imports)?;
    expand_declarations(local, Some(library), Some(imports), locals)
}

/// Resolve ghost parameters after imports and forward declarations are
/// available. Reuse the structural carrier for enum-valued bindings. Only
/// the trailing proof parameters can acquire a carrier here.
fn resolve_contract_value_parameters(
    file: &mut ClickFile,
    types: &[AlgebraicTypeDefinition],
) -> Result<(), ClickError> {
    let functions = file
        .function_blocks
        .iter_mut()
        .chain(file.cpp_virtual_interfaces.values_mut())
        .chain(file.binding_contracts.written.values_mut())
        .map(|block| (block.witness_count(), block));
    let contracts = file
        .contract_definitions
        .iter_mut()
        .chain(file.override_contracts.values_mut())
        .map(|contract| {
            (
                contract.value_parameters.len(),
                &mut contract.function_block,
            )
        });
    let mut parameters = functions
        .chain(contracts)
        .flat_map(|(count, block)| block.signature.parameters.iter_mut().rev().take(count))
        .filter(|parameter| matches!(parameter.click_type, ClickType::Algebraic(_)))
        .peekable();
    if parameters.peek().is_none() {
        return Ok(());
    }
    let env = ClickFunctionEnvironment::with_algebraic_types(&[], types);
    env.datatypes().map_err(ClickError::new)?;
    let definitions = types
        .iter()
        .map(|d| (d.name(), d))
        .collect::<BTreeMap<_, _>>();
    for parameter in parameters {
        let ClickType::Algebraic(application) = &parameter.click_type else {
            unreachable!()
        };
        super::algebraic_types::validate_type_application(
            application,
            &definitions,
            "contract value parameter",
        )?;
        let ty = crate::surface::lowering::algebraic_kernel_type(&env, application)
            .map_err(ClickError::new)?;
        parameter.click_type = ClickType::Program(InterfaceType::Parameter(
            crate::kernel::TypeParameterName::of(&ty),
        ));
    }
    Ok(())
}

fn expand_declarations(
    mut file: ClickFile,
    library: Option<&LibrarySelection>,
    imports: Option<&ClickFile>,
    locals: &BTreeMap<String, parser::FunctionLocals>,
) -> Result<ClickFile, ClickError> {
    crate::surface::clear_ambient_proof_source();
    bounds::resolve(&mut file, imports, library.map(|l| &l.exported_bounds))?;
    let library = library.map(|l| &l.file);
    // The library itself has neither a parent library nor family rules.
    let family_rules = library.is_some();
    let inherited = library.into_iter().chain(imports);
    let types = inherited
        .clone()
        .flat_map(ClickFile::algebraic_type_definitions)
        .chain(file.algebraic_type_definitions())
        .cloned()
        .collect::<Vec<_>>();
    if family_rules {
        super::validate_resource_fields(&file, &types)?;
    }
    resolve_contract_value_parameters(&mut file, &types)?;
    if family_rules {
        crate::surface::lowering::resolve_resource_field_schemas(&mut file, &types)?;
    }
    let visible = inherited.chain(std::iter::once(&file));
    let resources = visible.clone().flat_map(ClickFile::resource_definitions);
    let mut resource_definitions = resources
        .map(|definition| {
            Ok((
                definition.name().to_string(),
                DeclaredResourceInfo {
                    fields: std::sync::Arc::new(definition.fields().iter().enumerate()
                        .map(|(index, field)| (field.name().to_string(), (index, field.click_type().clone())))
                        .collect()),
                    witnesses: std::sync::Arc::new(definition.composite_body().into_iter()
                        .flat_map(|body| body.witnesses())
                        .map(|witness| (witness.name().to_owned(), witness.interface_type())).collect()),
                    field_schema: definition.field_schema.clone(),
                    has_fields: !definition.is_fieldless(),
                    authorized: definition.is_authorized(),
                    resource_parameter_families: definition.resource_parameters().iter().map(|parameter| {
                        let ResourceClause::Named { resource, .. } = parameter else { unreachable!() };
                        let ResourceClause::Declared { name, .. } = resource.as_ref() else { unreachable!() };
                        name.clone()
                    }).collect(),
                    parameter_types: definition
                        .parameters()
                        .iter()
                        .map(|parameter| {
                            parameter.click_type().interface_type().ok_or_else(|| {
                                ClickError::new(format!(
                                    "resource `{}` parameter `{}` uses an algebraic type; algebraic resource arguments are not supported yet",
                                    definition.name(),
                                    parameter.name()
                                ))
                            })
                        })
                        .collect::<Result<Vec<_>, ClickError>>()?,
                    kind: if definition.composite_body().is_some() {
                        ResourceKind::Composite
                    } else {
                        ResourceKind::Token
                    },
                    child_slots: std::sync::Arc::new(
                        definition
                            .composite_body()
                            .map(CompositeResourceBody::child_slot_resources)
                            .unwrap_or_default(),
                    ),
                    arm_child_slots: std::sync::Arc::new(
                        definition
                            .composite_body()
                            .and_then(CompositeResourceBody::arm_child_slot_resources),
                    ),
                },
            ))
        })
        .collect::<Result<BTreeMap<_, _>, ClickError>>()?;
    resource_definitions
        .entry(ResourceFact::ALLOCATION_RESOURCE_NAME.to_string())
        .or_insert_with(|| {
            DeclaredResourceInfo::token(vec![InterfaceType::Opaque.ptr(), InterfaceType::Int32])
        });
    for name in [
        "mutex_guard",
        "mutex_live",
        "mutex_use",
        "publisher",
        "subscriber",
    ] {
        resource_definitions.insert(
            name.into(),
            DeclaredResourceInfo::token(vec![InterfaceType::Void.ptr()]),
        );
    }
    resource_definitions.insert("authority".into(), DeclaredResourceInfo::token(Vec::new()));
    let constructors = ConstructorTypes::new(
        &types,
        visible
            .clone()
            .flat_map(ClickFile::click_function_definitions),
        visible.clone().flat_map(ClickFile::predicate_definitions),
        visible.flat_map(ClickFile::theorem_definitions),
    );
    let resource_definitions = DeclaredResourceScope {
        family_rules,
        definitions: resource_definitions.into(),
        families: Default::default(),
        family_log: Default::default(),
        selected_arms: Default::default(),
        unowned_resource_parameters: Default::default(),
        character_parameters: Default::default(),
        constructors,
    };

    file.resource_definitions = file
        .resource_definitions
        .drain(..)
        .map(|definition| {
            resource_definitions.begin_declaration();
            resource_definitions.constructors.enter_declaration(
                declaration_parameter_types(definition.parameters()),
                file.bounds.resource_scope(definition.name()),
            );
            expand_declared_resource_definition(definition, &resource_definitions)
        })
        .collect::<Result<Vec<_>, _>>()?;

    for predicate in &mut file.predicate_definitions {
        resource_definitions.begin_declaration();
        resource_definitions.constructors.enter_declaration(
            declaration_parameter_types(predicate.parameters()),
            &predicate.type_bounds,
        );
        predicate.body =
            expand_declared_resource_proposition(predicate.body.clone(), &resource_definitions)?;
    }

    for function in &mut file.click_function_definitions {
        resource_definitions.begin_declaration();
        resource_definitions.constructors.enter_declaration(
            declaration_parameter_types(function.parameters()),
            &function.type_bounds,
        );
        // The return type fixes the constructors in the body's result
        // positions before their arguments are read, so an argument that
        // converts to a field exactly does not fix a narrower type argument.
        if let Some(mut body) = function.body.clone() {
            resource_definitions
                .constructors
                .push_expected(&mut body, &function.return_type)?;
            let mut body = expand_declared_resource_value(
                body,
                &resource_definitions,
                function.return_type == ClickType::Integer,
            )?;
            resource_definitions
                .constructors
                .push_expected(&mut body, &function.return_type)?;
            function.body = Some(body);
        }
        function.decreases = function
            .decreases
            .take()
            .map(|expression| {
                expand_declared_resource_expression(expression, &resource_definitions)
            })
            .transpose()?;
    }

    for contract in file
        .contract_definitions
        .iter_mut()
        .chain(file.override_contracts.values_mut())
    {
        resource_definitions.begin_declaration();
        if let Some(parameters) = &mut contract.proof_parameters {
            for parameter in parameters {
                *parameter =
                    expand_declared_resource_clause(parameter.clone(), &resource_definitions)?;
            }
        }
        expand_declared_resources_in_function_block(
            &mut contract.function_block,
            &resource_definitions,
            locals,
        )?;
    }

    for function in file
        .function_blocks
        .iter_mut()
        .chain(file.cpp_virtual_interfaces.values_mut())
        .chain(file.binding_contracts.written.values_mut())
    {
        resource_definitions.begin_declaration();
        expand_declared_resources_in_function_block(function, &resource_definitions, locals)?;
    }
    for tactic in &mut file.tactic_definitions {
        resource_definitions.begin_declaration();
        expand_declared_resources_in_function_block(
            tactic.function_block_mut(),
            &resource_definitions,
            locals,
        )?;
    }

    for theorem in &mut file.theorem_definitions {
        resource_definitions.begin_declaration();
        resource_definitions.constructors.enter_declaration(
            declaration_parameter_types(theorem.parameters()),
            &theorem.type_bounds,
        );
        crate::surface::enter_ambient_declaration(theorem.name());
        theorem.requires = theorem
            .requires
            .drain(..)
            .map(|requirement| {
                expand_declared_resource_requirement(requirement, &resource_definitions)
            })
            .collect::<Result<Vec<_>, _>>()?;
        // The execution proof uses the names written in the call. They
        // can differ from the source function's own parameter names.
        if let Some(execution) = &theorem.executes {
            resource_definitions
                .constructors
                .enter_program_parameters(&execution.parameters, None);
        }
        theorem.ensures = theorem
            .ensures
            .drain(..)
            .map(|clause| expand_declared_resource_ensure_clause(clause, &resource_definitions))
            .collect::<Result<Vec<_>, _>>()?;
    }

    crate::surface::clear_ambient_proof_source();
    Ok(file)
}

/// The declared parameters of a declaration, by name and type, for
/// constructor type inference.
fn declaration_parameter_types(
    parameters: &[FunctionParameter],
) -> impl Iterator<Item = (String, ClickType)> + '_ {
    parameters
        .iter()
        .map(|parameter| (parameter.name().to_string(), parameter.click_type().clone()))
}

fn expand_declared_resources_in_function_block(
    function: &mut FunctionBlock,
    resource_definitions: &DeclaredResourceScope,
    locals: &BTreeMap<String, parser::FunctionLocals>,
) -> Result<(), ClickError> {
    resource_definitions.constructors.enter_program(
        function.signature(),
        locals.get(function.signature().name()),
    );
    crate::surface::enter_ambient_declaration(function.signature().name());
    *resource_definitions.character_parameters.borrow_mut() = function
        .signature()
        .parameters()
        .iter()
        .filter(|parameter| {
            crate::surface::lowering::needs_character_byte_view(
                parameter.interface_type(),
                crate::kernel::ProgramType::UInt8.ptr(),
            )
        })
        .map(|parameter| parameter.name().to_string())
        .collect::<BTreeSet<_>>()
        .into();
    let declared_binders = function
        .requires
        .iter()
        .filter_map(|requirement| match requirement {
            Requirement::Resource(ResourceClause::Named { binding, .. }) => {
                Some(binding.name.clone())
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    function.decreases = function
        .decreases
        .take()
        .map(|decreases| match decreases {
            FunctionDecrease::Unresolved(expression) => {
                classify_function_decrease(expression, &declared_binders, resource_definitions)
            }
            FunctionDecrease::Numeric(expression) => Ok(FunctionDecrease::Numeric(
                expand_declared_resource_expression(expression, resource_definitions)?,
            )),
            // Every component of a tuple is numeric: a structural measure
            // is one resource, never a component of a tuple.
            FunctionDecrease::Lexicographic(components) => Ok(FunctionDecrease::Lexicographic(
                components
                    .into_iter()
                    .map(|component| {
                        expand_declared_resource_expression(component, resource_definitions)
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            )),
            FunctionDecrease::Resource(resource) => Ok(FunctionDecrease::Resource(
                expand_declared_resource_clause(resource, resource_definitions)?,
            )),
            FunctionDecrease::Binder(name) => Ok(FunctionDecrease::Binder(name)),
        })
        .transpose()?;
    for view in &mut function.iterated_views {
        view.element = expand_declared_resource_clause(view.element.clone(), resource_definitions)?;
    }
    function.requires = function
        .requires
        .drain(..)
        .map(|requirement| expand_declared_resource_requirement(requirement, resource_definitions))
        .collect::<Result<Vec<_>, _>>()?;
    function.ensures = function
        .ensures
        .drain(..)
        .map(|clause| expand_declared_resource_ensure_clause(clause, resource_definitions))
        .collect::<Result<Vec<_>, _>>()?;
    function.constructs = function
        .constructs
        .drain(..)
        .map(|resource| expand_declared_resource_clause(resource, resource_definitions))
        .collect::<Result<Vec<_>, _>>()?;
    function.grouped_proof = function
        .grouped_proof
        .take()
        .map(|proof| {
            expand_declared_resource_proof(
                std::sync::Arc::unwrap_or_clone(proof),
                resource_definitions,
            )
            .map(std::sync::Arc::new)
        })
        .transpose()?;
    Ok(())
}

fn expand_declared_resource_definition(
    mut definition: ResourceDefinition,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ResourceDefinition, ClickError> {
    crate::surface::enter_ambient_declaration(definition.name());
    if !definition.resource_parameters.is_empty() && definition.fields().is_empty() {
        return Err(ClickError::new(
            "resource parameters currently require a resource with fields",
        ));
    }
    definition.resource_parameters = definition
        .resource_parameters
        .into_iter()
        .map(|parameter| expand_declared_resource_clause(parameter, resource_definitions))
        .collect::<Result<_, _>>()?;
    if let Some(composite_body) = definition.composite_body {
        if !definition.resource_parameters.is_empty() && composite_body.matched.is_some() {
            return Err(ClickError::new(
                "resource parameters in matched resource bodies are not supported yet",
            ));
        }
        let owned = composite_body
            .contains
            .iter()
            .filter_map(|clause| match clause {
                ResourceClause::Named { binding, .. } => Some(binding.identity.instance()?),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        let unavailable = definition
            .resource_parameters
            .iter()
            .filter_map(|parameter| {
                let ResourceClause::Named { binding, .. } = parameter else {
                    unreachable!()
                };
                let identity = binding.identity.instance()?;
                (!owned.contains(&identity))
                    .then(|| (identity, SurfaceBinder::from(binding.name.clone())))
            })
            .collect();
        let previous = resource_definitions
            .unowned_resource_parameters
            .replace(Arc::new(unavailable));
        definition.composite_body = Some(expand_declared_composite_resource_body(
            composite_body,
            resource_definitions,
        )?);
        resource_definitions
            .unowned_resource_parameters
            .replace(previous);
    }
    Ok(definition)
}

fn expand_declared_composite_resource_body(
    composite_body: CompositeResourceBody,
    resource_definitions: &DeclaredResourceScope,
) -> Result<CompositeResourceBody, ClickError> {
    Ok(CompositeResourceBody {
        children: composite_body.children,
        fields: composite_body.fields,
        matched: composite_body
            .matched
            .map(|matched| {
                Ok(ResourceMatchBody {
                    field: matched.field,
                    arms: matched
                        .arms
                        .into_iter()
                        .map(|arm| {
                            Ok(ResourceMatchArm {
                                type_name: arm.type_name,
                                variant: arm.variant,
                                bindings: arm.bindings,
                                body: expand_declared_composite_resource_body(
                                    arm.body,
                                    resource_definitions,
                                )?,
                            })
                        })
                        .collect::<Result<Vec<_>, ClickError>>()?,
                })
            })
            .transpose()?,
        witnesses: composite_body.witnesses.clone(),
        condition: composite_body
            .condition
            .map(|condition| expand_declared_resource_proposition(condition, resource_definitions))
            .transpose()?,
        contains: composite_body
            .contains
            .into_iter()
            .map(|resource| expand_declared_resource_clause(resource, resource_definitions))
            .collect::<Result<Vec<_>, _>>()?,
        facts: composite_body
            .facts
            .into_iter()
            .map(|fact| expand_declared_resource_proposition(fact, resource_definitions))
            .collect::<Result<Vec<_>, _>>()?,
    })
}

fn expand_declared_resource_requirement(
    requirement: Requirement,
    resource_definitions: &DeclaredResourceScope,
) -> Result<Requirement, ClickError> {
    match requirement {
        Requirement::Proposition(SyntaxProposition::PredicateCall { name, arguments })
            if resource_definitions.contains_key(&name) =>
        {
            declared_resource_info(&name, arguments.len(), resource_definitions)?;
            Err(ClickError::new(format!(
                "`requires` accepts pure propositions only; use `owns {name}(...)`, `views {name}(...)`, or `consumes {name}(...)`"
            )))
        }
        Requirement::Resource(resource) => Ok(Requirement::Resource(
            expand_declared_resource_clause(resource, resource_definitions)?,
        )),
        Requirement::Proposition(proposition) => Ok(Requirement::Proposition(
            expand_declared_resource_proposition(proposition, resource_definitions)?,
        )),
        _ => Ok(requirement),
    }
}

fn expand_declared_resource_ensure_clause(
    mut clause: EnsureClause,
    resource_definitions: &DeclaredResourceScope,
) -> Result<EnsureClause, ClickError> {
    clause.ensure = match clause.ensure {
        Ensure::Proposition(SyntaxProposition::PredicateCall { name, arguments })
            if resource_definitions.contains_key(&name) =>
        {
            declared_resource_info(&name, arguments.len(), resource_definitions)?;
            return Err(ClickError::new(format!(
                "`ensures` accepts pure propositions only; use `owns {name}(...)` or `produces {name}(...)`"
            )));
        }
        Ensure::Proposition(proposition) => Ensure::Proposition(
            expand_declared_resource_proposition(proposition, resource_definitions)?,
        ),
        Ensure::Resource(resource) => Ensure::Resource(expand_declared_resource_clause(
            resource,
            resource_definitions,
        )?),
    };
    // The proof names contract lets directly. Resolve methods in that
    // spelling with the same lexical types as in the published proposition,
    // where each use of the name is wrapped in a let.
    if let Some(goal) = clause.proof_goal.take() {
        return resource_definitions.constructors.with_scope(|| {
            clause.proof_bindings = clause
                .proof_bindings
                .into_iter()
                .map(|(name, ty, value)| {
                    let (value, _) =
                        expand_let_value(&name, ty.as_ref(), value, resource_definitions)?;
                    Ok((name, ty, value))
                })
                .collect::<Result<_, ClickError>>()?;
            clause.proof_goal = Some(expand_declared_resource_proposition(
                goal,
                resource_definitions,
            )?);
            clause.proof = expand_declared_resource_proof_of(
                clause.proof,
                clause.proof_goal.as_ref(),
                resource_definitions,
            )?;
            Ok(clause)
        });
    }
    let goal = match &clause.ensure {
        Ensure::Proposition(proposition) => Some(proposition),
        _ => None,
    };
    clause.proof = expand_declared_resource_proof_of(clause.proof, goal, resource_definitions)?;
    Ok(clause)
}

fn expand_declared_resource_structural_clause(
    mut clause: StructuralClause,
    resource_definitions: &DeclaredResourceScope,
) -> Result<StructuralClause, ClickError> {
    clause.items = std::mem::take(&mut clause.items)
        .into_iter()
        .map(|item| expand_declared_resource_structural_item(item, resource_definitions))
        .collect::<Result<Vec<_>, _>>()?;
    clause.resources = std::mem::take(&mut clause.resources)
        .into_iter()
        .map(|resource| expand_declared_resource_clause(resource, resource_definitions))
        .collect::<Result<Vec<_>, _>>()?;
    clause.ensuring = expand_declared_join_interface(clause.ensuring.take(), resource_definitions)?;
    clause.initialize_proof = clause
        .initialize_proof
        .take()
        .map(|proof| expand_declared_resource_proof(proof, resource_definitions))
        .transpose()?;
    clause.preserve_proof = clause
        .preserve_proof
        .take()
        .map(|proof| expand_declared_resource_proof(proof, resource_definitions))
        .transpose()?;
    clause.otherwise_proof = clause
        .otherwise_proof
        .take()
        .map(|proof| expand_declared_resource_proof(proof, resource_definitions))
        .transpose()?;
    // A `decreases` component is an ordinary contract expression now that the
    // slot takes pure expressions, so a resource field it reads needs the same
    // declared-resource expansion an invariant's does. Without it the field's
    // declared type never reaches the component and lowering refuses a
    // perfectly ordinary `decreases c.rank`.
    clause.decreases = clause
        .decreases
        .take()
        .map(|measure| {
            Ok::<_, ClickError>(TerminationMeasure::new(
                measure
                    .components()
                    .iter()
                    .cloned()
                    .map(|component| {
                        expand_declared_resource_expression(component, resource_definitions)
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            ))
        })
        .transpose()?;
    Ok(clause)
}

fn expand_declared_resource_structural_item(
    mut item: StructuralItem,
    resource_definitions: &DeclaredResourceScope,
) -> Result<StructuralItem, ClickError> {
    item.claim = expand_declared_resource_proposition(item.claim, resource_definitions)?;
    Ok(item)
}

fn expand_declared_resource_proof(
    proof: SourceProof,
    resource_definitions: &DeclaredResourceScope,
) -> Result<SourceProof, ClickError> {
    expand_declared_resource_proof_of(proof, None, resource_definitions)
}

/// Expands a proof of `goal`. A name the script binds, an `intro()`
/// variable or an `obtain` witness, has its type for constructor inference
/// in the tactics after it, as a match arm's binder has in its arm.
fn expand_declared_resource_proof_of(
    proof: SourceProof,
    mut goal: Option<&SyntaxProposition>,
    resource_definitions: &DeclaredResourceScope,
) -> Result<SourceProof, ClickError> {
    let SourceProof::Script(tactics) = proof else {
        return Ok(proof);
    };
    let constructors = &resource_definitions.constructors;
    // Keep the original scope once. Each intro borrows the remaining
    // goal, so a nested proof never copies a tail of the proposition.
    let mut outer = None;
    let mut expanded = Vec::with_capacity(tactics.len());
    let mut result = Ok(());
    for tactic in tactics {
        if let ProofTactic::LetSatisfy(obtain) = &tactic {
            for (name, click_type) in &obtain.bindings {
                let previous = constructors.bind(name, click_type.clone());
                outer.get_or_insert(previous);
            }
        }
        let introduced = match &tactic {
            ProofTactic::Intro => Some(None),
            ProofTactic::IntroAs(name) => Some(Some(SurfaceBinder::from(name))),
            ProofTactic::IntroBinder(name) => Some(Some(name.clone())),
            ProofTactic::IntroBlock { binder, .. } => Some(binder.clone()),
            _ => None,
        };
        let scoped = matches!(tactic, ProofTactic::IntroBlock { .. });
        let introduces = introduced.is_some();
        let (inner_goal, binding) =
            match introduced.and_then(|rename| goal.take().map(|goal| (rename, goal))) {
                Some((
                    rename,
                    SyntaxProposition::ForAll {
                        click_type,
                        name,
                        written_name,
                        body,
                    },
                )) => (
                    Some(body.as_ref()),
                    Some(constructors.introduce(
                        rename,
                        name,
                        written_name.as_deref(),
                        click_type.clone(),
                    )),
                ),
                Some((
                    rename,
                    SyntaxProposition::RangeAll {
                        start,
                        end,
                        item,
                        written_item,
                        body,
                    },
                )) => (
                    Some(body.as_ref()),
                    Some(constructors.introduce(
                        rename,
                        item,
                        written_item.as_deref(),
                        constructors.range_item(start, end),
                    )),
                ),
                Some((_, SyntaxProposition::Implies(_, consequent))) => {
                    (Some(consequent.as_ref()), None)
                }
                _ => (None, None),
            };
        let tactic = match tactic {
            ProofTactic::IntroBlock { binder, body } => {
                expand_declared_intro_block(binder, body, inner_goal, resource_definitions)
            }
            tactic => expand_declared_resource_tactic(tactic, resource_definitions),
        };
        if let Some(binding) = binding {
            if scoped {
                constructors.restore(binding);
            } else {
                outer.get_or_insert(binding);
            }
        }
        match tactic {
            Ok(tactic) => {
                if introduces && !scoped {
                    goal = inner_goal;
                }
                expanded.push(tactic);
            }
            Err(error) => {
                result = Err(error);
                break;
            }
        }
    }
    if let Some(scope) = outer {
        constructors.restore(scope);
    }
    result.map(|()| SourceProof::Script(expanded))
}

/// Expands declared resources in the assertions of a join's `ensuring`
/// block.
fn expand_declared_join_interface(
    ensuring: Option<Vec<ProofAssertion>>,
    resource_definitions: &DeclaredResourceScope,
) -> Result<Option<Vec<ProofAssertion>>, ClickError> {
    ensuring
        .map(|assertions| {
            assertions
                .into_iter()
                .map(|assertion| match assertion {
                    ProofAssertion::Fact(fact) => Ok(ProofAssertion::Fact(
                        expand_declared_resource_proposition(fact, resource_definitions)?,
                    )),
                    ProofAssertion::Resource(resource) => Ok(ProofAssertion::Resource(
                        expand_declared_resource_clause(resource, resource_definitions)?,
                    )),
                })
                .collect::<Result<Vec<_>, ClickError>>()
        })
        .transpose()
}

// Keep the recursive tactic dispatcher small. Each helper owns only one
// family of large syntax temporaries, so nested proof scripts do not retain
// every tactic variant's frame at once.
#[inline(never)]
fn expand_declared_resource_tactic(
    tactic: ProofTactic,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    match tactic {
        tactic @ (ProofTactic::ApplyTheorem(_)
        | ProofTactic::Witness(_)
        | ProofTactic::ApplyInduction { .. }
        | ProofTactic::Reveal(_)
        | ProofTactic::Instantiate { .. }) => {
            expand_declared_resource_tactic_with_expressions(tactic, resource_definitions)
        }
        tactic @ (ProofTactic::CheckUintn(_)
        | ProofTactic::ArithmeticUsing(_)
        | ProofTactic::ApplyFact(_)
        | ProofTactic::ApplyFactUsing { .. }
        | ProofTactic::Rewrite(_)
        | ProofTactic::LetSatisfy(_)
        | ProofTactic::Deduce(_)) => {
            expand_declared_resource_tactic_with_propositions(tactic, resource_definitions)
        }
        tactic @ (ProofTactic::UnfoldResource(_)
        | ProofTactic::DestroyResource(_)
        | ProofTactic::UnfoldWitnesses { .. }
        | ProofTactic::ObserveResource(_)
        | ProofTactic::ObserveSubject(_)
        | ProofTactic::FoldResource(_)
        | ProofTactic::CreateResource(_)
        | ProofTactic::Iterated(_)) => {
            expand_declared_resource_tactic_with_resources(tactic, resource_definitions)
        }
        tactic @ (ProofTactic::IntroBlock { .. }
        | ProofTactic::Have(_)
        | ProofTactic::Open(_)
        | ProofTactic::If(_)
        | ProofTactic::Match(_)
        | ProofTactic::Cases(_)
        | ProofTactic::Branch(_)
        | ProofTactic::SwitchBranch(_)
        | ProofTactic::CallOutcomes(_)
        | ProofTactic::Loop(_)) => {
            expand_declared_resource_tactic_with_nested_proofs(tactic, resource_definitions)
        }
        tactic @ (ProofTactic::All(_)
        | ProofTactic::Both(_)
        | ProofTactic::CloseInvariantsBy(_)) => {
            expand_declared_resource_tactic_with_plain_scripts(tactic, resource_definitions)
        }
        ProofTactic::StepProved { step, proof } => {
            let step = Box::new(expand_declared_resource_tactic(
                *step,
                resource_definitions,
            )?);
            let proof = match proof {
                StepProof::By(mut body) => {
                    // An intro needs the type (and sometimes the name) of
                    // the actual obligation's binder. It can shadow any
                    // name in the current context, including a parameter.
                    if body
                        .tactics
                        .iter()
                        .any(|t| matches!(t, ProofTactic::IntroBlock { .. }))
                    {
                        body.scope = Some(Arc::new(resource_definitions.snapshot()));
                    } else {
                        body.tactics =
                            expand_declared_resource_script(body.tactics, resource_definitions)?;
                    }
                    StepProof::By(body)
                }
                StepProof::Requires(entries) => StepProof::Requires(
                    entries
                        .into_iter()
                        .map(|entry| {
                            let ProofTactic::Have(have) = expand_declared_resource_tactic(
                                ProofTactic::Have(entry.have),
                                resource_definitions,
                            )?
                            else {
                                unreachable!("a `have` expands to a `have`")
                            };
                            Ok(StepRequirement {
                                label: entry.label,
                                have,
                            })
                        })
                        .collect::<Result<_, ClickError>>()?,
                ),
            };
            Ok(ProofTactic::StepProved { step, proof })
        }
        ProofTactic::StepCall(transport) => {
            record_produced_instances(&transport, resource_definitions);
            Ok(ProofTactic::StepCall(transport.try_map_type_arguments(
                |resource| expand_declared_resource_clause(resource, resource_definitions),
            )?))
        }
        ProofTactic::UserTactic(mut application) => {
            // Resolve input fields in the caller's scope before introducing outputs.
            application.arguments = application
                .arguments
                .into_iter()
                .map(|argument| expand_declared_resource_expression(argument, resource_definitions))
                .collect::<Result<_, _>>()?;
            record_produced_instances(&application, resource_definitions);
            Ok(ProofTactic::UserTactic(application))
        }

        tactic => Ok(tactic),
    }
}

/// A tactic whose children are ordinary scripts and nothing else.
///
/// `both` nests as deeply as a written conjunction does, so it gets its own
/// helper rather than sharing the nested-proof dispatcher's frame, which holds
/// one large syntax temporary per tactic family. `close_invariants() by { .. }`
/// joins it because generated closers are exactly such a conjunction, and a
/// resource field named inside one needs the same expansion every other script
/// gets.
#[inline(never)]
fn expand_declared_resource_tactic_with_plain_scripts(
    tactic: ProofTactic,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    enum Frame {
        Visit(ProofTactic),
        Script(Vec<ProofTactic>),
        AllArm(Box<ProofAllArm>),
        FinishArm(Box<SyntaxProposition>, usize),
        All(usize),
        Both { left: usize, right: usize },
        Close { count: usize },
    }
    let mut pending = vec![Frame::Visit(tactic)];
    let mut expanded = Vec::new();
    let mut expanded_arms = Vec::new();
    while let Some(frame) = pending.pop() {
        match frame {
            Frame::Script(tactics) => {
                pending.extend(tactics.into_iter().rev().map(Frame::Visit));
            }
            Frame::Visit(ProofTactic::All(all)) => {
                pending.push(Frame::All(all.arms.len()));
                pending.extend(
                    all.arms
                        .into_iter()
                        .rev()
                        .map(|arm| Frame::AllArm(Box::new(arm))),
                );
            }
            Frame::AllArm(arm) => {
                let proposition =
                    expand_declared_resource_proposition(arm.proposition, resource_definitions)?;
                if arm.tactics.iter().any(|tactic| {
                    matches!(
                        tactic,
                        ProofTactic::LetSatisfy(_)
                            | ProofTactic::Intro
                            | ProofTactic::IntroAs(_)
                            | ProofTactic::IntroBinder(_)
                            | ProofTactic::IntroBlock { .. }
                    )
                }) {
                    let SourceProof::Script(tactics) = expand_declared_resource_proof_of(
                        SourceProof::Script(arm.tactics),
                        Some(&proposition),
                        resource_definitions,
                    )?
                    else {
                        unreachable!("expansion retains proof scripts");
                    };
                    expanded_arms.push(ProofAllArm {
                        proposition,
                        tactics,
                    });
                } else {
                    pending.push(Frame::FinishArm(Box::new(proposition), arm.tactics.len()));
                    pending.push(Frame::Script(arm.tactics));
                }
            }
            Frame::FinishArm(proposition, count) => {
                let tactics = expanded.split_off(expanded.len() - count);
                expanded_arms.push(ProofAllArm {
                    proposition: *proposition,
                    tactics,
                });
            }
            Frame::All(count) => {
                let arms = expanded_arms.split_off(expanded_arms.len() - count);
                expanded.push(ProofTactic::All(ProofAll { arms }));
            }
            Frame::Visit(ProofTactic::Both(both)) => {
                pending.push(Frame::Both {
                    left: both.left_tactics.len(),
                    right: both.right_tactics.len(),
                });
                pending.push(Frame::Script(both.right_tactics));
                pending.push(Frame::Script(both.left_tactics));
            }
            Frame::Visit(ProofTactic::CloseInvariantsBy(tactics)) => {
                pending.push(Frame::Close {
                    count: tactics.len(),
                });
                pending.push(Frame::Script(tactics));
            }
            Frame::Visit(tactic) => expanded.push(expand_declared_resource_tactic(
                tactic,
                resource_definitions,
            )?),
            Frame::Both { left, right } => {
                let right_tactics = expanded.split_off(expanded.len() - right);
                let left_tactics = expanded.split_off(expanded.len() - left);
                expanded.push(ProofTactic::Both(ProofBoth {
                    left_tactics,
                    right_tactics,
                }));
            }
            Frame::Close { count } => {
                let tactics = expanded.split_off(expanded.len() - count);
                expanded.push(ProofTactic::CloseInvariantsBy(tactics));
            }
        }
    }
    Ok(expanded.pop().expect("a plain script expansion has a root"))
}

#[inline(never)]
fn expand_declared_resource_tactic_with_expressions(
    tactic: ProofTactic,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    match tactic {
        ProofTactic::ApplyTheorem(mut application) => {
            application.arguments = application.arguments.try_map_values(|argument| {
                expand_declared_resource_expression(argument, resource_definitions)
            })?;
            resource_definitions.constructors.resolve_call(
                CallKind::Theorem,
                &application.name,
                &mut application.arguments,
            )?;
            Ok(ProofTactic::ApplyTheorem(application))
        }
        ProofTactic::Witness(witness) => {
            Ok(ProofTactic::Witness(witness.try_map_values(|value| {
                expand_declared_resource_expression(value.clone(), resource_definitions)
            })?))
        }
        ProofTactic::ApplyInduction {
            hypothesis,
            arguments,
        } => Ok(ProofTactic::ApplyInduction {
            hypothesis,
            arguments: arguments
                .into_iter()
                .map(|argument| expand_declared_resource_expression(argument, resource_definitions))
                .collect::<Result<_, _>>()?,
        }),
        ProofTactic::Reveal(target) => Ok(ProofTactic::Reveal(expand_reveal_target(
            target,
            resource_definitions,
        )?)),
        ProofTactic::Instantiate {
            quantified,
            arguments,
        } => Ok(ProofTactic::Instantiate {
            quantified: expand_declared_resource_proposition(quantified, resource_definitions)?,
            arguments: arguments
                .into_iter()
                .map(|argument| expand_declared_resource_expression(argument, resource_definitions))
                .collect::<Result<_, _>>()?,
        }),
        _ => unreachable!("tactic dispatched to the wrong declaration-expansion helper"),
    }
}

fn expand_reveal_target(
    target: SyntaxProposition,
    scope: &DeclaredResourceScope,
) -> Result<SyntaxProposition, ClickError> {
    match target {
        SyntaxProposition::At {
            selector,
            proposition,
        } => Ok(SyntaxProposition::At {
            selector,
            proposition: Box::new(expand_reveal_target(*proposition, scope)?),
        }),
        SyntaxProposition::PredicateCall { name, arguments } => {
            let mut arguments = arguments
                .try_map_values(|argument| expand_declared_resource_expression(argument, scope))?;
            scope
                .constructors
                .resolve_call(CallKind::Definition, &name, &mut arguments)?;
            Ok(SyntaxProposition::PredicateCall { name, arguments })
        }
        target => expand_declared_resource_proposition(target, scope),
    }
}

#[inline(never)]
fn expand_declared_resource_tactic_with_propositions(
    tactic: ProofTactic,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    match tactic {
        ProofTactic::CheckUintn(premises) => Ok(ProofTactic::CheckUintn(
            premises
                .into_iter()
                .map(|premise| expand_declared_resource_proposition(premise, resource_definitions))
                .collect::<Result<_, _>>()?,
        )),
        ProofTactic::ArithmeticUsing(premises) => Ok(ProofTactic::ArithmeticUsing(
            premises
                .into_iter()
                .map(|premise| expand_declared_resource_proposition(premise, resource_definitions))
                .collect::<Result<_, _>>()?,
        )),
        ProofTactic::ApplyFact(fact) => Ok(ProofTactic::ApplyFact(
            expand_declared_resource_proposition(fact, resource_definitions)?,
        )),
        ProofTactic::ApplyFactUsing { fact, premises } => Ok(ProofTactic::ApplyFactUsing {
            fact: expand_declared_resource_proposition(fact, resource_definitions)?,
            premises: premises
                .into_iter()
                .map(|premise| expand_declared_resource_proposition(premise, resource_definitions))
                .collect::<Result<_, _>>()?,
        }),
        ProofTactic::Rewrite(proposition) => Ok(ProofTactic::Rewrite(
            expand_declared_resource_proposition(proposition, resource_definitions)?,
        )),
        ProofTactic::LetSatisfy(binding) => Ok(ProofTactic::LetSatisfy(ProofLetSatisfy {
            bindings: binding.bindings,
            proposition: expand_declared_resource_proposition(
                binding.proposition,
                resource_definitions,
            )?,
        })),
        ProofTactic::Deduce(deduce) => Ok(ProofTactic::Deduce(ProofDeduce {
            premises: deduce
                .premises
                .into_iter()
                .map(|premise| expand_declared_resource_proposition(premise, resource_definitions))
                .collect::<Result<Vec<_>, _>>()?,
        })),
        _ => unreachable!("tactic dispatched to the wrong declaration-expansion helper"),
    }
}

#[inline(never)]
fn expand_declared_resource_tactic_with_resources(
    tactic: ProofTactic,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    let expand_target =
        |mut target: Box<IteratedTarget>| -> Result<Box<IteratedTarget>, ClickError> {
            target.resource =
                expand_resource_application(target.resource, resource_definitions, true)?;
            Ok(target)
        };
    let expand_unfold = |resource| match resource {
        ResourceClause::Declared { .. } => {
            expand_resource_application(resource, resource_definitions, true)
        }
        _ => expand_declared_resource_clause(resource, resource_definitions),
    };
    match tactic {
        ProofTactic::UnfoldResource(resource) => {
            Ok(ProofTactic::UnfoldResource(expand_unfold(resource)?))
        }
        ProofTactic::UnfoldWitnesses { resource, names } => Ok(ProofTactic::UnfoldWitnesses {
            resource: expand_unfold(resource)?,
            names,
        }),
        ProofTactic::ObserveResource(resource) => Ok(ProofTactic::ObserveResource(
            expand_declared_resource_clause(resource, resource_definitions)?,
        )),
        ProofTactic::CreateResource(resource) => Ok(ProofTactic::CreateResource(
            expand_declared_resource_clause(resource, resource_definitions)?,
        )),
        ProofTactic::DestroyResource(resource) => Ok(ProofTactic::DestroyResource(
            expand_declared_resource_clause(resource, resource_definitions)?,
        )),
        ProofTactic::FoldResource(resource) => Ok(ProofTactic::FoldResource(
            expand_declared_resource_clause(resource, resource_definitions)?,
        )),
        ProofTactic::Iterated(IteratedTactic::Unfold(target)) => Ok(ProofTactic::Iterated(
            IteratedTactic::Unfold(expand_target(target)?),
        )),
        ProofTactic::Iterated(IteratedTactic::Fold(target)) => Ok(ProofTactic::Iterated(
            IteratedTactic::Fold(expand_target(target)?),
        )),
        ProofTactic::ObserveSubject(resource) => Ok(ProofTactic::ObserveSubject(
            expand_declared_resource_subject(resource, resource_definitions)?,
        )),
        _ => unreachable!("tactic dispatched to the wrong declaration-expansion helper"),
    }
}

#[inline(never)]
fn expand_declared_resource_script(
    tactics: Vec<ProofTactic>,
    resource_definitions: &DeclaredResourceScope,
) -> Result<Vec<ProofTactic>, ClickError> {
    let SourceProof::Script(expanded) = expand_declared_resource_proof_of(
        SourceProof::Script(tactics),
        None,
        resource_definitions,
    )?
    else {
        unreachable!()
    };
    Ok(expanded)
}

fn expand_declared_intro_block(
    binder: Option<SurfaceBinder>,
    body: Vec<ProofTactic>,
    goal: Option<&SyntaxProposition>,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    let alternatives = resource_definitions.begin_alternatives();
    let proof = resource_definitions.arm(&alternatives, || {
        expand_declared_resource_proof_of(SourceProof::Script(body), goal, resource_definitions)
    })?;
    let SourceProof::Script(body) = proof else {
        unreachable!("expansion retains proof scripts");
    };
    Ok(ProofTactic::IntroBlock { binder, body })
}

fn expand_declared_resource_tactic_with_nested_proofs(
    tactic: ProofTactic,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ProofTactic, ClickError> {
    match tactic {
        ProofTactic::IntroBlock { binder, body } => {
            expand_declared_intro_block(binder, body, None, resource_definitions)
        }
        ProofTactic::Have(have) => {
            let proposition =
                expand_declared_resource_proposition(have.proposition, resource_definitions)?;
            let proof = expand_declared_resource_proof_of(
                have.proof,
                Some(&proposition),
                resource_definitions,
            )?;
            Ok(ProofTactic::Have(ProofHave {
                name: have.name,
                proposition,
                proof,
            }))
        }
        ProofTactic::Open(open) => Ok(ProofTactic::Open(ProofOpen {
            resource: match open.resource {
                OpenTarget::Composite(resource) => OpenTarget::Composite(
                    expand_declared_resource_clause(resource, resource_definitions)?,
                ),
                OpenTarget::Iterated(mut target) => {
                    target.resource =
                        expand_resource_application(target.resource, resource_definitions, true)?;
                    OpenTarget::Iterated(target)
                }
            },
            tactics: open
                .tactics
                .into_iter()
                .map(|tactic| expand_declared_resource_tactic(tactic, resource_definitions))
                .collect::<Result<Vec<_>, _>>()?,
            deferred_tail: open.deferred_tail,
        })),
        ProofTactic::If(proof_if) => {
            let condition =
                expand_declared_resource_proposition(proof_if.condition, resource_definitions)?;
            let ensuring = expand_declared_join_interface(proof_if.ensuring, resource_definitions)?;
            let alternatives = resource_definitions.begin_alternatives();
            let then_tactics = resource_definitions.arm(&alternatives, || {
                expand_declared_resource_script(proof_if.then_tactics, resource_definitions)
            })?;
            let else_tactics = resource_definitions.arm(&alternatives, || {
                expand_declared_resource_script(proof_if.else_tactics, resource_definitions)
            })?;
            resource_definitions.finish_alternatives(alternatives);
            Ok(ProofTactic::If(ProofIf {
                condition,
                ensuring,
                then_tactics,
                else_tactics,
            }))
        }
        ProofTactic::Cases(proof_cases) => {
            let ensuring =
                expand_declared_join_interface(proof_cases.ensuring.clone(), resource_definitions)?;
            let alternatives = resource_definitions.begin_alternatives();
            let proof_cases = proof_cases.try_map(
                |assumption| {
                    expand_declared_resource_proposition(assumption.clone(), resource_definitions)
                },
                |tactics| {
                    resource_definitions.arm(&alternatives, || {
                        expand_declared_resource_script(tactics.to_vec(), resource_definitions)
                    })
                },
            )?;
            resource_definitions.finish_alternatives(alternatives);
            Ok(ProofTactic::Cases(proof_cases.with_ensuring(ensuring)))
        }
        ProofTactic::Match(proof_match) => {
            let proof_match = std::sync::Arc::unwrap_or_clone(proof_match);
            let constructors = &resource_definitions.constructors;
            let scrutinee =
                expand_declared_resource_expression(proof_match.scrutinee, resource_definitions)?;
            let scrutinee_type = constructors.scrutinee_type(&scrutinee);
            // A match on an instance's own field selects one arm of its
            // resource's matched body in each proof arm.
            let selected_field = match &scrutinee {
                // A body's own field selects no instance's arm.
                SyntaxTerm::ResourceField(access) if access.children.is_empty() => access
                    .identity
                    .instance()
                    .map(|identity| (identity, access.field.clone())),
                _ => None,
            };
            let ensuring =
                expand_declared_join_interface(proof_match.ensuring, resource_definitions)?;
            let alternatives = resource_definitions.begin_alternatives();
            let arms = proof_match
                .arms
                .into_iter()
                .map(|arm| {
                    let types = constructors.proof_arm_binding_types(scrutinee_type.as_ref(), &arm);
                    let outer = resource_definitions.selected_arms.borrow().clone();
                    if let Some(key) = &selected_field {
                        resource_definitions
                            .selected_arms
                            .borrow_mut()
                            .insert(key.clone(), arm.variant.clone());
                    }
                    let tactics = constructors.with_bindings(&arm.bindings, types, || {
                        resource_definitions.arm(&alternatives, || {
                            expand_declared_resource_script(arm.tactics, resource_definitions)
                        })
                    });
                    resource_definitions.selected_arms.replace(outer);
                    let tactics = tactics?;
                    Ok(ProofInductionArm {
                        type_name: arm.type_name,
                        variant: arm.variant,
                        bindings: arm.bindings,
                        tactics,
                    })
                })
                .collect::<Result<_, ClickError>>()?;
            resource_definitions.finish_alternatives(alternatives);
            Ok(ProofTactic::Match(std::sync::Arc::new(ProofMatch {
                scrutinee,
                ensuring,
                arms,
            })))
        }
        ProofTactic::SwitchBranch(branch) => {
            let mut branch = std::sync::Arc::unwrap_or_clone(branch);
            branch.ensuring =
                expand_declared_join_interface(branch.ensuring, resource_definitions)?;
            let alternatives = resource_definitions.begin_alternatives();
            for arm in &mut branch.arms {
                arm.tactics = resource_definitions.arm(&alternatives, || {
                    expand_declared_resource_script(
                        std::mem::take(&mut arm.tactics),
                        resource_definitions,
                    )
                })?;
            }
            resource_definitions.finish_alternatives(alternatives);
            Ok(ProofTactic::SwitchBranch(std::sync::Arc::new(branch)))
        }
        ProofTactic::Branch(proof_branch) => {
            let ensuring =
                expand_declared_join_interface(proof_branch.ensuring, resource_definitions)?;
            let alternatives = resource_definitions.begin_alternatives();
            let then_tactics = resource_definitions.arm(&alternatives, || {
                expand_declared_resource_script(proof_branch.then_tactics, resource_definitions)
            })?;
            let else_tactics = resource_definitions.arm(&alternatives, || {
                expand_declared_resource_script(proof_branch.else_tactics, resource_definitions)
            })?;
            resource_definitions.finish_alternatives(alternatives);
            Ok(ProofTactic::Branch(ProofBranch {
                ensuring,
                then_tactics,
                else_tactics,
            }))
        }
        ProofTactic::CallOutcomes(mut outcomes) => {
            outcomes.ensuring =
                expand_declared_join_interface(outcomes.ensuring, resource_definitions)?;
            let alternatives = resource_definitions.begin_alternatives();
            outcomes.returned_tactics = resource_definitions.arm(&alternatives, || {
                expand_declared_resource_script(outcomes.returned_tactics, resource_definitions)
            })?;
            outcomes.threw_tactics = resource_definitions.arm(&alternatives, || {
                expand_declared_resource_script(outcomes.threw_tactics, resource_definitions)
            })?;
            resource_definitions.finish_alternatives(alternatives);
            Ok(ProofTactic::CallOutcomes(outcomes))
        }
        ProofTactic::Loop(clause) => Ok(ProofTactic::Loop(
            expand_declared_resource_structural_clause(clause, resource_definitions)?,
        )),
        _ => unreachable!("tactic dispatched to the wrong declaration-expansion helper"),
    }
}

/// Decides what a C function's parsed `decreases` expression names (D6).
///
/// Functions and resources share one namespace and declaration order creates
/// no scope, so the parser cannot make this decision; this pass can, because
/// it holds every declared resource and the function's own contract binders.
/// An application of a declared resource is a structural measure over that
/// entry resource, a bare contract resource binder is a structural measure
/// over the instance that binder names, and everything else stays the
/// existing numeric measure over an int32 parameter.
///
/// Cost is the one expression's head, not a search.
fn classify_function_decrease(
    expression: SyntaxTerm,
    declared_binders: &BTreeSet<String>,
    resource_definitions: &DeclaredResourceScope,
) -> Result<FunctionDecrease, ClickError> {
    match &expression {
        SyntaxTerm::Call { name, arguments }
            if arguments.types.is_empty() && resource_definitions.contains_key(name) =>
        {
            Ok(FunctionDecrease::Resource(expand_declared_resource_clause(
                ResourceClause::Declared {
                    type_schema: None,
                    resource_type_arguments: Vec::new(),
                    resource_arguments: Vec::new(),
                    access: ResourceAccessMode::View,
                    kind: ResourceKind::Token,
                    name: name.clone(),
                    arguments: arguments.values.clone(),
                    parameter_types: Vec::new(),
                },
                resource_definitions,
            )?))
        }
        SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramBinding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        )) if declared_binders.contains(name) => Ok(FunctionDecrease::Binder(name.clone())),
        _ => Ok(FunctionDecrease::Numeric(
            expand_declared_resource_expression(expression, resource_definitions)?,
        )),
    }
}

fn expand_declared_resource_clause(
    resource: ResourceClause,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ResourceClause, ClickError> {
    match resource {
        ResourceClause::Conditional {
            condition,
            resource,
        } => Ok(ResourceClause::Conditional {
            condition: expand_declared_resource_proposition(condition, resource_definitions)?,
            resource: Box::new(expand_declared_resource_clause(
                *resource,
                resource_definitions,
            )?),
        }),
        ResourceClause::Named {
            mut binding,
            resource,
        } => {
            if matches!(*resource, ResourceClause::OwnMemory(_))
                && binding.identity.authority().is_some()
            {
                if binding.fold_fields.is_some() || binding.child_bindings.is_some() {
                    return Err(ClickError::new(
                        "a memory segment has no resource body or fields",
                    ));
                }
                return Ok(ResourceClause::Named { binding, resource });
            }
            let ResourceClause::Declared {
                access: ResourceAccessMode::Own,
                name,
                arguments,
                type_schema,
                resource_type_arguments,
                resource_arguments,
                ..
            } = *resource
            else {
                return Err(ClickError::new(
                    "named ownership requires a declared resource",
                ));
            };
            if name == "authority" {
                return Err(ClickError::new(
                    "named authority binders are unsupported; use an ordinary unnamed authority clause",
                ));
            }
            // A step's produced instance carries no argument terms; the held
            // instance records the call's, which its declaration checked.
            let written_arguments = if binding.from_call {
                resource_definitions.get(&name).map_or(0, |info| {
                    info.parameter_types.len() + info.resource_parameter_families.len()
                })
            } else {
                arguments.len() + resource_arguments.len()
            };
            if matches!(
                name.as_str(),
                "mutex_live"
                    | "mutex_guard"
                    | "mutex_use"
                    | "authority"
                    | "publisher"
                    | "subscriber"
            ) {
                if binding.fold_fields.is_some() || binding.child_bindings.is_some() {
                    return Err(ClickError::new(
                        "mutex authority has no fields or resource body to fold or unfold",
                    ));
                }
                let resource_type_arguments = expand_resource_type_arguments(
                    &name,
                    resource_type_arguments,
                    resource_definitions,
                )?;
                let info = declared_resource_info(&name, written_arguments, resource_definitions)?;
                if !binding.from_call {
                    validate_resource_reference_arguments(
                        &name,
                        &arguments,
                        &resource_arguments,
                        &info,
                        resource_definitions,
                    )?;
                }
                return Ok(ResourceClause::Named {
                    binding,
                    resource: Box::new(ResourceClause::Declared {
                        type_schema: type_schema.clone(),
                        resource_type_arguments: resource_type_arguments.clone(),
                        resource_arguments: resource_arguments.clone(),
                        access: ResourceAccessMode::Own,
                        kind: info.kind,
                        name,
                        arguments: arguments
                            .into_iter()
                            .map(|arg| {
                                expand_declared_resource_expression(arg, resource_definitions)
                            })
                            .collect::<Result<_, _>>()?,
                        parameter_types: info.parameter_types,
                    }),
                });
            }
            let info = declared_resource_info_with_fields(
                &name,
                written_arguments,
                resource_definitions,
                true,
            )?;
            if !binding.from_call {
                validate_resource_reference_arguments(
                    &name,
                    &arguments,
                    &resource_arguments,
                    &info,
                    resource_definitions,
                )?;
            }
            if !info.has_fields && info.witnesses.is_empty() {
                return Err(ClickError::new(format!(
                    "resource `{name}` has no fields; use ordinary unnamed ownership"
                )));
            }
            // The parent's family decides what its child slots are. An
            // explicit fold names it; for an unfolded child instance the
            // parser could only record the family it was unfolded from, so
            // prefer what an earlier declaration fixed.
            let construction = binding.fold_fields.is_some();
            if !construction {
                resource_definitions.refuse_ambiguous(binding.instance()?, &binding.name)?;
            }
            let mut parent = if construction {
                name.clone()
            } else {
                resource_definitions
                    .instance_resource(binding.instance()?)
                    .unwrap_or_else(|| name.clone())
            };
            // Unfold syntax can still carry the parser's provisional parent
            // family for a child. Keep the family resolved above, including
            // after an explicit child fold removed its slot annotation.
            if binding.children.is_empty() {
                resource_definitions.record_instance(binding.instance()?, &parent, construction);
            } else if binding
                .child_bindings
                .as_ref()
                .is_some_and(|children| !children.is_empty())
            {
                for slot in &binding.children {
                    parent = resource_definitions
                        .get(&parent)
                        .and_then(|info| info.child_slots.get(slot))
                        .and_then(Clone::clone)
                        .ok_or_else(|| {
                            ClickError::new(format!(
                                "resource path has no unambiguous child slot `{slot}`"
                            ))
                        })?;
                }
            }
            if let Some(children) = binding.child_bindings.as_ref() {
                let slots = resource_definitions
                    .get(&parent)
                    .map(|info| info.child_slots.clone())
                    .unwrap_or_default();
                let fields = resource_definitions
                    .get(&parent)
                    .map(|info| info.fields.clone())
                    .unwrap_or_default();
                for (slot, child, identity) in children.iter() {
                    // An unfold pattern may also name a scalar field: the
                    // binder is then a proof name for the field's folded
                    // value, not a child instance.
                    if let Some((_, field_type)) = fields.get(slot) {
                        if construction {
                            return Err(ClickError::new(format!(
                                "`{slot}` is a field of `{parent}`, not a child slot; supply a field initializer in the input map"
                            )));
                        }
                        if !matches!(field_type, ClickType::Program(_)) {
                            return Err(ClickError::new(format!(
                                "field `{slot}` of `{parent}` is not C-typed; an unfold pattern binds only C scalar and pointer fields, so read an algebraic field's payload with a proof `match` on `{}.{slot}` before the unfold",
                                binding.name
                            )));
                        }
                        resource_definitions.record_field_binder(*identity);
                        continue;
                    }
                    let Some(declared) = slots.get(slot) else {
                        return Err(ClickError::new(format!(
                            "resource `{parent}` has no child slot or field `{slot}`"
                        )));
                    };
                    if construction && child.contains('.') {
                        // The path's root is the parent it is opened from,
                        // not this argument's identity. The checked fold
                        // resolves the path and checks the actual child.
                        continue;
                    }
                    // A slot whose resource differs between the parent's
                    // arms owns the one in the arm an enclosing proof
                    // `match` selects.
                    let Some(declared) = declared.clone().or_else(|| {
                        resource_definitions.selected_arm_slot(
                            binding.identity.instance()?,
                            &parent,
                            slot,
                        )
                    }) else {
                        continue;
                    };
                    let declared = &declared;
                    match resource_definitions.instance_resource(*identity) {
                        // An introduced child takes the slot's resource.
                        None => resource_definitions.record_child(*identity, declared),
                        Some(actual) if actual != *declared => {
                            return Err(ClickError::new(format!(
                                "child `{child}` is `{actual}`, but slot `{slot}` of `{parent}` owns `{declared}`"
                            )));
                        }
                        Some(_) => {}
                    }
                }
            }
            if let Some(fields) = binding.fold_fields.take() {
                binding.fold_fields = Some(
                    fields
                        .into_iter()
                        .map(|(name, value)| {
                            Ok((
                                name,
                                expand_declared_resource_expression(value, resource_definitions)?,
                            ))
                        })
                        .collect::<Result<_, ClickError>>()?,
                );
            }
            Ok(ResourceClause::Named {
                binding,
                resource: Box::new(ResourceClause::Declared {
                    type_schema: type_schema.clone(),
                    resource_type_arguments: resource_type_arguments.clone(),
                    resource_arguments: resource_arguments.clone(),
                    access: ResourceAccessMode::Own,
                    kind: info.kind,
                    name,
                    arguments: resource_definitions
                        .expand_arguments(arguments, &info.parameter_types)?,
                    parameter_types: info.parameter_types,
                }),
            })
        }
        ResourceClause::Quantified { quantity, resource } => {
            reject_counted_field_resource(&resource, resource_definitions)?;
            Ok(ResourceClause::Quantified {
                quantity: expand_declared_resource_expression(quantity, resource_definitions)?,
                resource: Box::new(expand_declared_resource_clause(
                    *resource,
                    resource_definitions,
                )?),
            })
        }
        ResourceClause::Declared { .. } => {
            expand_resource_application(resource, resource_definitions, false)
        }
        resource => Ok(resource),
    }
}

/// Resolve and type the application. A slot operand uses the declaration's
/// clause, so it can name a family's arguments even when a whole instance
/// of that family would require a bound model.
fn expand_resource_application(
    resource: ResourceClause,
    resource_definitions: &DeclaredResourceScope,
    allow_fields: bool,
) -> Result<ResourceClause, ClickError> {
    match resource {
        ResourceClause::Declared {
            type_schema,
            resource_type_arguments,
            resource_arguments,
            access,
            kind: _,
            name,
            arguments,
            parameter_types,
        } if parameter_types.is_empty() => {
            let resource_type_arguments = expand_resource_type_arguments(
                &name,
                resource_type_arguments,
                resource_definitions,
            )?;
            let info = declared_resource_info_with_fields(
                &name,
                arguments.len() + resource_arguments.len(),
                resource_definitions,
                allow_fields,
            )?;
            validate_resource_reference_arguments(
                &name,
                &arguments,
                &resource_arguments,
                &info,
                resource_definitions,
            )?;
            if (name == ResourceFact::ALLOCATION_RESOURCE_NAME
                || name == "mutex_guard"
                || name == "mutex_live"
                || name == "mutex_use"
                || name == "authority"
                || name == "publisher"
                || name == "subscriber")
                && access == ResourceAccessMode::View
            {
                return Err(ClickError::new(format!(
                    "{name} authority is owned and cannot be viewed or duplicated"
                )));
            }
            Ok(ResourceClause::Declared {
                type_schema: type_schema.clone(),
                resource_type_arguments: resource_type_arguments.clone(),
                resource_arguments: resource_arguments.clone(),
                access,
                kind: info.kind,
                name,
                arguments: resource_definitions
                    .expand_arguments(arguments, &info.parameter_types)?,
                parameter_types: info.parameter_types,
            })
        }
        resource => Ok(resource),
    }
}

fn declared_resource_type_schema(
    info: &DeclaredResourceInfo,
) -> Result<crate::kernel::ResourceFieldSchema, ClickError> {
    if let Some(schema) = &info.field_schema {
        return Ok(schema.clone());
    }
    let mut fields = info
        .fields
        .iter()
        .map(|(name, (index, ty))| {
            let ty = match ty {
                ClickType::Program(ty) => {
                    crate::kernel::ResourceFieldType::Program(ty.to_kernel_type())
                }
                ClickType::Integer => crate::kernel::ResourceFieldType::Integer,
                _ => {
                    return Err(ClickError::new(
                        "protected resource types currently require C or integer model fields",
                    ));
                }
            };
            Ok((*index, name.clone(), ty))
        })
        .collect::<Result<Vec<_>, ClickError>>()?;
    fields.sort_by_key(|(index, _, _)| *index);
    let schema = crate::kernel::ResourceFieldSchema::new(
        fields.into_iter().map(|(_, name, ty)| (name, ty)).collect(),
    )
    .ok_or_else(|| ClickError::new("invalid protected resource field schema"))?;
    Ok(schema)
}

fn expand_resource_type_arguments(
    name: &str,
    arguments: Vec<ResourceClause>,
    definitions: &DeclaredResourceScope,
) -> Result<Vec<ResourceClause>, ClickError> {
    let is_authority = name == "authority";
    if name == "authority" && arguments.len() != 1 {
        return Err(ClickError::new(
            "authority expects exactly one resource type",
        ));
    }
    if arguments.is_empty() {
        return Ok(arguments);
    }
    if !matches!(name, "mutex_use" | "authority" | "publisher" | "subscriber")
        || arguments.len() != 1
    {
        return Err(ClickError::new(format!(
            "resource `{name}` does not accept these resource type arguments"
        )));
    }
    arguments
        .into_iter()
        .map(|argument| {
            let ResourceClause::Declared {
                access,
                name,
                arguments,
                resource_arguments,
                resource_type_arguments,
                ..
            } = argument
            else {
                return Err(ClickError::new("expected a declared resource type"));
            };
            if !resource_arguments.is_empty()
                || !resource_type_arguments.is_empty()
                || matches!(
                    name.as_str(),
                    "mutex_live"
                        | "mutex_use"
                        | "mutex_guard"
                        | "authority"
                        | "publisher"
                        | "subscriber"
                )
            {
                return Err(ClickError::new(
                    "protected resource types currently require ordinary value arguments",
                ));
            }
            let info =
                declared_resource_info_with_fields(&name, arguments.len(), definitions, true)?;
            if is_authority && !info.authorized {
                return Err(unauthorized_family_error("authority", &name));
            }
            if is_authority
                && (arguments.is_empty()
                    || !info.parameter_types[0].is_thin_pointer()
                    || access != ResourceAccessMode::Own
                    || matches!(arguments[0], SyntaxTerm::ResourceWildcard)
                    || arguments
                        .iter()
                        .skip(1)
                        .any(|argument| !matches!(argument, SyntaxTerm::ResourceWildcard)))
            {
                return Err(ClickError::new(
                    "authority requires R(anchor) or R(anchor, _, ...) with a pointer anchor",
                ));
            }
            let schema = declared_resource_type_schema(&info)?;
            Ok(ResourceClause::Declared {
                type_schema: Some(schema),
                access,
                name,
                kind: info.kind,
                parameter_types: info.parameter_types,
                arguments: arguments
                    .into_iter()
                    .map(|arg| expand_declared_resource_expression(arg, definitions))
                    .collect::<Result<_, _>>()?,
                resource_arguments,
                resource_type_arguments,
            })
        })
        .collect()
}

fn expand_declared_resource_subject(
    resource: ResourceSubject,
    resource_definitions: &DeclaredResourceScope,
) -> Result<ResourceSubject, ClickError> {
    match resource {
        ResourceSubject::At { selector, resource } => Ok(ResourceSubject::At {
            selector,
            resource: Box::new(expand_declared_resource_subject(
                *resource,
                resource_definitions,
            )?),
        }),
        ResourceSubject::Emp => Ok(ResourceSubject::Emp),
        ResourceSubject::Star(left, right) => Ok(ResourceSubject::Star(
            Box::new(expand_declared_resource_subject(
                *left,
                resource_definitions,
            )?),
            Box::new(expand_declared_resource_subject(
                *right,
                resource_definitions,
            )?),
        )),
        ResourceSubject::SavedMemory { base, start, end } => Ok(ResourceSubject::SavedMemory {
            base: expand_declared_resource_expression(base, resource_definitions)?,
            start: expand_declared_resource_expression(start, resource_definitions)?,
            end: end
                .map(|end| expand_declared_resource_expression(end, resource_definitions))
                .transpose()?,
        }),
        ResourceSubject::Declared {
            kind: _,
            name,
            arguments,
            parameter_types,
            whole_iterated,
        } if parameter_types.is_empty() => {
            let info = declared_resource_info_with_fields(
                &name,
                arguments.len(),
                resource_definitions,
                whole_iterated,
            )?;
            Ok(ResourceSubject::Declared {
                kind: info.kind,
                name,
                arguments: resource_definitions
                    .expand_arguments(arguments, &info.parameter_types)?,
                parameter_types: info.parameter_types,
                whole_iterated,
            })
        }
        // Checked as the contract clause `owns authority(...)` is.
        ResourceSubject::Authority(protected) => {
            let [protected] = <[ResourceClause; 1]>::try_from(expand_resource_type_arguments(
                "authority",
                vec![*protected],
                resource_definitions,
            )?)
            .map_err(|_| ClickError::new("authority expects exactly one resource type"))?;
            Ok(ResourceSubject::Authority(Box::new(protected)))
        }
        resource => Ok(resource),
    }
}

fn expand_declared_resource_proposition(
    proposition: SyntaxProposition,
    resource_definitions: &DeclaredResourceScope,
) -> Result<SyntaxProposition, ClickError> {
    enum Frame {
        Visit(SyntaxProposition),
        BuildAt(ProgramPointSelector),
        BuildAnd,
        BuildOr,
        BuildNot,
        BuildImplies,
        BuildForAll {
            click_type: ClickType,
            name: SurfaceBinder,
            written_name: Option<String>,
            shadowed: super::constructor_inference::Scope,
        },
        BuildExists {
            click_type: ClickType,
            name: SurfaceBinder,
            written_name: Option<String>,
            shadowed: super::constructor_inference::Scope,
        },
        BuildRangeAll {
            start: SyntaxTerm,
            end: SyntaxTerm,
            item: SurfaceBinder,
            written_item: Option<String>,
            shadowed: super::constructor_inference::Scope,
        },
        BuildRangeAny {
            start: SyntaxTerm,
            end: SyntaxTerm,
            item: SurfaceBinder,
            written_item: Option<String>,
            shadowed: super::constructor_inference::Scope,
        },
    }
    let constructors = &resource_definitions.constructors;
    // A binder's type holds for its body; the frame that rebuilds the
    // binder restores what its name meant outside. On an error the whole
    // declaration fails, so nothing is left to restore.

    let mut frames = vec![Frame::Visit(proposition)];
    let mut expanded = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Visit(proposition) => match proposition {
                SyntaxProposition::And(left, right) => {
                    frames.push(Frame::BuildAnd);
                    frames.push(Frame::Visit(*right));
                    frames.push(Frame::Visit(*left));
                }
                SyntaxProposition::Or(left, right) => {
                    frames.push(Frame::BuildOr);
                    frames.push(Frame::Visit(*right));
                    frames.push(Frame::Visit(*left));
                }
                SyntaxProposition::Implies(left, right) => {
                    frames.push(Frame::BuildImplies);
                    frames.push(Frame::Visit(*right));
                    frames.push(Frame::Visit(*left));
                }
                SyntaxProposition::Not(body) => {
                    frames.push(Frame::BuildNot);
                    frames.push(Frame::Visit(*body));
                }
                SyntaxProposition::At {
                    selector,
                    proposition,
                } => {
                    frames.push(Frame::BuildAt(selector));
                    frames.push(Frame::Visit(*proposition));
                }
                SyntaxProposition::ForAll {
                    click_type,
                    name,
                    written_name,
                    body,
                } => {
                    let shadowed = constructors.bind(&name, Some(click_type.clone()));
                    frames.push(Frame::BuildForAll {
                        click_type,
                        name,
                        written_name,
                        shadowed,
                    });
                    frames.push(Frame::Visit(*body));
                }
                SyntaxProposition::Exists {
                    click_type,
                    name,
                    written_name,
                    body,
                } => {
                    let shadowed = constructors.bind(&name, Some(click_type.clone()));
                    frames.push(Frame::BuildExists {
                        click_type,
                        name,
                        written_name,
                        shadowed,
                    });
                    frames.push(Frame::Visit(*body));
                }
                SyntaxProposition::RangeAll {
                    start,
                    end,
                    item,
                    written_item,
                    body,
                } => {
                    let start = expand_declared_resource_expression(start, resource_definitions)?;
                    let end = expand_declared_resource_expression(end, resource_definitions)?;
                    let ty = constructors.range_item(&start, &end);
                    let shadowed = constructors.bind(&item, Some(ty));
                    frames.push(Frame::BuildRangeAll {
                        start,
                        end,
                        item,
                        written_item,
                        shadowed,
                    });
                    frames.push(Frame::Visit(*body));
                }
                SyntaxProposition::RangeAny {
                    start,
                    end,
                    item,
                    written_item,
                    body,
                } => {
                    let start = expand_declared_resource_expression(start, resource_definitions)?;
                    let end = expand_declared_resource_expression(end, resource_definitions)?;
                    let ty = constructors.range_item(&start, &end);
                    let shadowed = constructors.bind(&item, Some(ty));
                    frames.push(Frame::BuildRangeAny {
                        start,
                        end,
                        item,
                        written_item,
                        shadowed,
                    });
                    frames.push(Frame::Visit(*body));
                }
                proposition => expanded.push(expand_declared_resource_proposition_one(
                    proposition,
                    resource_definitions,
                )?),
            },
            Frame::BuildAnd => {
                let right = expanded.pop().expect("expanded conjunction right operand");
                let left = expanded.pop().expect("expanded conjunction left operand");
                expanded.push(SyntaxProposition::And(Box::new(left), Box::new(right)));
            }
            Frame::BuildOr => {
                let right = expanded.pop().expect("expanded disjunction right operand");
                let left = expanded.pop().expect("expanded disjunction left operand");
                expanded.push(SyntaxProposition::Or(Box::new(left), Box::new(right)));
            }
            Frame::BuildImplies => {
                let right = expanded.pop().expect("expanded implication right operand");
                let left = expanded.pop().expect("expanded implication left operand");
                expanded.push(SyntaxProposition::Implies(Box::new(left), Box::new(right)));
            }
            Frame::BuildNot => {
                let body = expanded.pop().expect("expanded negation body");
                expanded.push(SyntaxProposition::Not(Box::new(body)));
            }
            Frame::BuildAt(selector) => {
                let proposition = expanded.pop().expect("expanded state proposition");
                expanded.push(SyntaxProposition::At {
                    selector,
                    proposition: Box::new(proposition),
                });
            }
            Frame::BuildForAll {
                click_type,
                name,
                written_name,
                shadowed,
            } => {
                constructors.restore(shadowed);
                let body = expanded.pop().expect("expanded universal body");
                expanded.push(SyntaxProposition::ForAll {
                    click_type,
                    name,
                    written_name,
                    body: Box::new(body),
                });
            }
            Frame::BuildExists {
                click_type,
                name,
                written_name,
                shadowed,
            } => {
                constructors.restore(shadowed);
                let body = expanded.pop().expect("expanded existential body");
                expanded.push(SyntaxProposition::Exists {
                    click_type,
                    name,
                    written_name,
                    body: Box::new(body),
                });
            }
            Frame::BuildRangeAll {
                start,
                end,
                item,
                written_item,
                shadowed,
            } => {
                constructors.restore(shadowed);
                let body = expanded.pop().expect("expanded range universal body");
                expanded.push(SyntaxProposition::RangeAll {
                    start,
                    end,
                    item,
                    written_item,
                    body: Box::new(body),
                });
            }
            Frame::BuildRangeAny {
                start,
                end,
                item,
                written_item,
                shadowed,
            } => {
                constructors.restore(shadowed);
                let body = expanded.pop().expect("expanded range existential body");
                expanded.push(SyntaxProposition::RangeAny {
                    start,
                    end,
                    item,
                    written_item,
                    body: Box::new(body),
                });
            }
        }
    }
    Ok(expanded
        .pop()
        .expect("expanded proposition should have one root"))
}

fn expand_declared_resource_proposition_one(
    proposition: SyntaxProposition,
    resource_definitions: &DeclaredResourceScope,
) -> Result<SyntaxProposition, ClickError> {
    match proposition {
        SyntaxProposition::Value(expression) => Ok(SyntaxProposition::Value(
            expand_declared_resource_expression(expression, resource_definitions)?,
        )),

        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } => {
            let mut left = expand_declared_resource_expression(left, resource_definitions)?;
            let mut right = expand_declared_resource_expression(right, resource_definitions)?;
            resource_definitions
                .constructors
                .resolve_comparison(&mut left, &mut right)?;
            if operator != ComparisonOperator::In {
                resource_definitions
                    .constructors
                    .observe_generic_comparison(&mut left, &mut right);
                resource_definitions
                    .constructors
                    .word_comparison(&mut left, operator, &mut right)?;
            }
            Ok(SyntaxProposition::Comparison {
                left,
                operator,
                right,
            })
        }
        SyntaxProposition::Defined { expression } => Ok(SyntaxProposition::Defined {
            expression: expand_declared_resource_expression(expression, resource_definitions)?,
        }),
        SyntaxProposition::IsA { class, pointer } => Ok(SyntaxProposition::IsA {
            class: class.clone(),
            pointer: expand_declared_resource_expression(pointer, resource_definitions)?,
        }),
        SyntaxProposition::Separate { left, right } => Ok(SyntaxProposition::Separate {
            left: expand_declared_resource_subject(left, resource_definitions)?,
            right: expand_declared_resource_subject(right, resource_definitions)?,
        }),
        SyntaxProposition::Contains { parent, child } => Ok(SyntaxProposition::Contains {
            parent: expand_declared_resource_subject(parent, resource_definitions)?,
            child: expand_declared_resource_subject(child, resource_definitions)?,
        }),
        SyntaxProposition::ResourceViewable { resource } => {
            Ok(SyntaxProposition::ResourceViewable {
                resource: expand_declared_resource_subject(resource, resource_definitions)?,
            })
        }
        SyntaxProposition::And(left, right) => Ok(SyntaxProposition::And(
            Box::new(expand_declared_resource_proposition(
                *left,
                resource_definitions,
            )?),
            Box::new(expand_declared_resource_proposition(
                *right,
                resource_definitions,
            )?),
        )),
        SyntaxProposition::Or(left, right) => Ok(SyntaxProposition::Or(
            Box::new(expand_declared_resource_proposition(
                *left,
                resource_definitions,
            )?),
            Box::new(expand_declared_resource_proposition(
                *right,
                resource_definitions,
            )?),
        )),
        SyntaxProposition::Implies(left, right) => Ok(SyntaxProposition::Implies(
            Box::new(expand_declared_resource_proposition(
                *left,
                resource_definitions,
            )?),
            Box::new(expand_declared_resource_proposition(
                *right,
                resource_definitions,
            )?),
        )),
        SyntaxProposition::Not(body) => Ok(SyntaxProposition::Not(Box::new(
            expand_declared_resource_proposition(*body, resource_definitions)?,
        ))),
        SyntaxProposition::At {
            selector,
            proposition,
        } => Ok(SyntaxProposition::At {
            selector,
            proposition: Box::new(expand_declared_resource_proposition(
                *proposition,
                resource_definitions,
            )?),
        }),
        SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => Ok(SyntaxProposition::ForAll {
            click_type: interface_type,
            name,
            written_name,
            body: Box::new(expand_declared_resource_proposition(
                *body,
                resource_definitions,
            )?),
        }),
        SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            written_name,
            body,
        } => Ok(SyntaxProposition::Exists {
            click_type: interface_type,
            name,
            written_name,
            body: Box::new(expand_declared_resource_proposition(
                *body,
                resource_definitions,
            )?),
        }),
        SyntaxProposition::RangeAll {
            start,
            end,
            item,
            written_item,
            body,
        } => Ok(SyntaxProposition::RangeAll {
            start: expand_declared_resource_expression(start, resource_definitions)?,
            end: expand_declared_resource_expression(end, resource_definitions)?,
            item,
            written_item,
            body: Box::new(expand_declared_resource_proposition(
                *body,
                resource_definitions,
            )?),
        }),
        SyntaxProposition::RangeAny {
            start,
            end,
            item,
            written_item,
            body,
        } => Ok(SyntaxProposition::RangeAny {
            start: expand_declared_resource_expression(start, resource_definitions)?,
            end: expand_declared_resource_expression(end, resource_definitions)?,
            item,
            written_item,
            body: Box::new(expand_declared_resource_proposition(
                *body,
                resource_definitions,
            )?),
        }),
        SyntaxProposition::PredicateCall { name, arguments } => {
            let mut arguments = arguments.try_map_values(|argument| {
                expand_declared_resource_expression(argument, resource_definitions)
            })?;
            resource_definitions.constructors.resolve_call(
                CallKind::Predicate,
                &name,
                &mut arguments,
            )?;
            Ok(SyntaxProposition::PredicateCall { name, arguments })
        }
        proposition => Ok(proposition),
    }
}

fn expand_declared_resource_expression(
    expression: SyntaxTerm,
    resource_definitions: &DeclaredResourceScope,
) -> Result<SyntaxTerm, ClickError> {
    expand_declared_resource_value(expression, resource_definitions, false)
}

/// A declared Integer result can determine a fold's accumulator. Carry
/// that context only through result positions, never into the arguments
/// of a call. In particular, keep the fold's initial literal as written.
fn expand_declared_resource_value(
    expression: SyntaxTerm,
    resource_definitions: &DeclaredResourceScope,
    expected_integer: bool,
) -> Result<SyntaxTerm, ClickError> {
    let result =
        |value| expand_declared_resource_value(value, resource_definitions, expected_integer);
    let mut add_depth = 0;
    let mut add_cursor = &expression;
    while let SyntaxTerm::Add(left, _) = add_cursor {
        add_depth += 1;
        add_cursor = left;
    }
    if add_depth > 0 {
        let mut operands = Vec::with_capacity(add_depth);
        let mut current = expression;
        while let SyntaxTerm::Add(left, right) = current {
            operands.push(*right);
            current = *left;
        }
        let mut expanded = result(current)?;
        for operand in operands.into_iter().rev() {
            expanded = SyntaxTerm::Add(Box::new(expanded), Box::new(result(operand)?));
        }
        return Ok(expanded);
    }
    // Peel a direct conditional chain before entering the large child match.
    // Conditions and sibling branches retain their source order while the
    // recursively nested `then` spine is rebuilt from the inside out.
    let mut conditionals = Vec::new();
    let mut expression = expression;
    while let SyntaxTerm::If {
        condition,
        then_branch,
        else_branch,
    } = expression
    {
        conditionals.push((
            expand_declared_resource_proposition(*condition, resource_definitions)?,
            result(*else_branch)?,
        ));
        expression = *then_branch;
    }

    // Let chains are common in generated specifications and can be much
    // deeper than the surrounding expression tree. Peel consecutive lets
    // iteratively so expanding their bodies does not retain one large match
    // frame per binding.
    let mut lets = Vec::new();
    let mut outer = None;
    while let SyntaxTerm::Let {
        name,
        click_type,
        value,
        body,
    } = expression
    {
        let expanded = expand_let_value(&name, click_type.as_ref(), *value, resource_definitions);
        let (value, previous) = match expanded {
            Ok(expanded) => expanded,
            Err(error) => {
                if let Some(scope) = outer {
                    resource_definitions.constructors.restore(scope);
                }
                return Err(error);
            }
        };
        outer.get_or_insert(previous);
        lets.push((name, click_type, value));
        expression = *body;
    }
    let expanded = expand_declared_resource_expression_node(
        expression,
        resource_definitions,
        expected_integer,
    )
    .and_then(|term| resource_definitions.constructors.unsigned_operation(term));
    if let Some(scope) = outer {
        resource_definitions.constructors.restore(scope);
    }
    let mut expanded = expanded?;
    while let Some((name, click_type, value)) = lets.pop() {
        expanded = SyntaxTerm::Let {
            name,
            click_type,
            value: Box::new(value),
            body: Box::new(expanded),
        };
    }
    while let Some((condition, else_branch)) = conditionals.pop() {
        expanded = SyntaxTerm::If {
            condition: Box::new(condition),
            then_branch: Box::new(expanded),
            else_branch: Box::new(else_branch),
        };
    }
    Ok(expanded)
}

/// A `let` value, expanded, with a written type pushed into it, and the
/// binding its name had before the `let`, for the caller to restore once
/// the body is expanded.
fn expand_let_value(
    name: impl Into<SurfaceBinder>,
    click_type: Option<&ClickType>,
    value: SyntaxTerm,
    resource_definitions: &DeclaredResourceScope,
) -> Result<(SyntaxTerm, super::constructor_inference::Scope), ClickError> {
    let name = name.into();
    let constructors = &resource_definitions.constructors;
    let mut value = value;
    if let Some(click_type) = click_type {
        constructors.push_expected(&mut value, click_type)?;
    }
    let mut value = expand_declared_resource_value(
        value,
        resource_definitions,
        click_type == Some(&ClickType::Integer),
    )?;
    if let Some(click_type) = click_type {
        // A bare alias or a generic call carries no concrete scalar
        // format. Preserve the declared word type on the initializer
        // just as for a calculation in the same binding.
        if let ClickType::Parameter(parameter) = click_type
            && constructors.is_unsigned_parameter(parameter)
            && !matches!(value, SyntaxTerm::MachineContext(..))
        {
            constructors.check_calculation(&mut value, click_type)?;
        } else {
            constructors.push_expected(&mut value, click_type)?;
        }
    } else {
        value = constructors.standalone(value, Site::Let(&name))?;
    }
    let bound = click_type
        .cloned()
        .or_else(|| constructors.binding_type(&value));
    Ok((value, constructors.bind(name, bound)))
}

fn expand_declared_resource_expression_node(
    expression: SyntaxTerm,
    resource_definitions: &DeclaredResourceScope,
    expected_integer: bool,
) -> Result<SyntaxTerm, ClickError> {
    match expression {
        // For `intro()` the parser does not yet know the goal's binder.
        // A bare name it read as a datatype parameter can now denote the
        // introduced variable. Resolve it lexically before typing calls,
        // just as the parser does for an explicitly named introduction.
        SyntaxTerm::AlgebraicVariable {
            name: SurfaceBinder::Written(name),
            ..
        } if resource_definitions.constructors.intro_shadows(&name) => {
            Ok(SyntaxTerm::Binding(name))
        }
        SyntaxTerm::Binding(name) if resource_definitions.constructors.reads_reference(&name) => {
            Ok(SyntaxTerm::reference_read(
                crate::kernel::BindingName::reference_carrier(name),
            ))
        }
        SyntaxTerm::Resource(subject) => Ok(SyntaxTerm::Resource(Box::new(
            expand_declared_resource_subject(*subject, resource_definitions)?,
        ))),
        SyntaxTerm::Call { name, arguments }
            if arguments.types.is_empty()
                && resource_definitions.definitions.contains_key(&name) =>
        {
            Ok(SyntaxTerm::Resource(Box::new(
                expand_declared_resource_subject(
                    ResourceSubject::Declared {
                        kind: ResourceKind::Token,
                        name,
                        arguments: arguments.values,
                        parameter_types: vec![],
                        whole_iterated: false,
                    },
                    resource_definitions,
                )?,
            )))
        }

        SyntaxTerm::ResourceField(mut access) => {
            // A body's own fields belong to the definition being expanded, not
            // to an instance whose family or ownership is recorded here.
            if let Some(identity) = access.identity.instance() {
                if let Some(name) = resource_definitions
                    .unowned_resource_parameters
                    .borrow()
                    .get(&identity)
                {
                    return Err(ClickError::new(format!("Requires owns {name}")));
                }
                match resource_definitions.family(identity) {
                    Some(InstanceFamily::FieldValue) => {
                        return Err(ClickError::new(format!(
                            "`{}` names the value of a resource field, not a resource instance",
                            access.owner
                        )));
                    }
                    Some(InstanceFamily::Child(name)) => access.resource_name = name,
                    _ => resource_definitions.refuse_ambiguous(identity, &access.owner)?,
                }
            }
            let info = resource_definitions
                .get(&access.resource_name)
                .ok_or_else(|| {
                    ClickError::new(format!("unknown resource `{}`", access.resource_name))
                })?;
            let mut member = None;
            if !access.children.is_empty() {
                let path = access
                    .children
                    .iter()
                    .map(String::as_str)
                    .chain(std::iter::once(access.field.as_str()))
                    .collect::<Vec<_>>()
                    .join(".");
                member = info.fields.get(&path).cloned();
            }
            if member.is_none() {
                let mut info = info;
                for slot in &access.children {
                    let family = info
                        .child_slots
                        .get(slot)
                        .and_then(Option::as_ref)
                        .ok_or_else(|| {
                            ClickError::new(format!(
                                "resource path has no unambiguous child slot `{slot}`"
                            ))
                        })?;
                    info = resource_definitions
                        .get(family)
                        .ok_or_else(|| ClickError::new(format!("unknown resource `{family}`")))?;
                }
                member = info.fields.get(&access.field).cloned().or_else(|| {
                    info.witnesses.get(&access.field).map(|ty| {
                        (
                            crate::kernel::ResourceFieldProjection::WITNESS,
                            ClickType::Program(*ty),
                        )
                    })
                });
            }
            let (index, field) = member.ok_or_else(|| {
                ClickError::new(format!(
                    "resource `{}` has no field `{}`",
                    access.resource_name, access.field
                ))
            })?;
            access.field_index = index;
            access.click_type = Some(field);
            Ok(SyntaxTerm::ResourceField(access))
        }
        SyntaxTerm::ResourceCount(resource) => {
            if resource_definitions.family_rules
                && let ResourceClause::Declared { name, .. } = resource.as_ref()
                && resource_definitions
                    .get(name)
                    .is_some_and(|info| !info.authorized)
                && !matches!(
                    name.as_str(),
                    "authority"
                        | "mutex_guard"
                        | "mutex_live"
                        | "mutex_use"
                        | "publisher"
                        | "subscriber"
                )
                && name != ResourceFact::ALLOCATION_RESOURCE_NAME
            {
                return Err(unauthorized_family_error("count", name));
            }
            if resource_definitions.family_rules
                && let ResourceClause::Declared {
                    name,
                    arguments,
                    resource_arguments,
                    resource_type_arguments,
                    access,
                    ..
                } = resource.as_ref()
                && resource_definitions
                    .get(name)
                    .is_some_and(|info| info.has_fields)
            {
                let info = declared_resource_info_with_fields(
                    name,
                    arguments.len(),
                    resource_definitions,
                    true,
                )?;
                if !resource_arguments.is_empty() || !resource_type_arguments.is_empty() {
                    return Err(ClickError::new("count requires ordinary value arguments"));
                }
                return Ok(SyntaxTerm::ResourceCount(Box::new(
                    ResourceClause::Declared {
                        type_schema: Some(declared_resource_type_schema(&info)?),
                        kind: info.kind,
                        parameter_types: info.parameter_types,
                        name: name.clone(),
                        arguments: arguments
                            .iter()
                            .cloned()
                            .map(|argument| {
                                expand_declared_resource_expression(argument, resource_definitions)
                            })
                            .collect::<Result<_, _>>()?,
                        resource_arguments: resource_arguments.clone(),
                        resource_type_arguments: resource_type_arguments.clone(),
                        access: *access,
                    },
                )));
            }
            reject_counted_field_resource(&resource, resource_definitions)?;
            let resource = expand_declared_resource_clause(*resource, resource_definitions)?;
            Ok(SyntaxTerm::ResourceCount(Box::new(resource)))
        }
        expression @ (SyntaxTerm::SequenceConcat(..)
        | SyntaxTerm::Add(..)
        | SyntaxTerm::Subtract(..)
        | SyntaxTerm::Multiply(..)
        | SyntaxTerm::Divide(..)
        | SyntaxTerm::Remainder(..)
        | SyntaxTerm::ShiftLeft(..)
        | SyntaxTerm::RustShiftLeft(..)
        | SyntaxTerm::ShiftRight(..)
        | SyntaxTerm::RustShiftRight(..)
        | SyntaxTerm::BitwiseAnd(..)
        | SyntaxTerm::BitwiseOr(..)
        | SyntaxTerm::BitwiseXor(..)
        | SyntaxTerm::Index(..)) => expand_declared_resource_binary_expression(
            expression,
            resource_definitions,
            expected_integer,
        ),
        expression => expand_declared_resource_expression_children(
            expression,
            resource_definitions,
            expected_integer,
        ),
    }
}

// Keep the recursive expression walk's large child-rewriting match out of the
// frame retained by each nested expression.
#[inline(never)]
fn expand_declared_resource_binary_expression(
    expression: SyntaxTerm,
    resource_definitions: &DeclaredResourceScope,
    expected_integer: bool,
) -> Result<SyntaxTerm, ClickError> {
    let recurse =
        |expression| expand_declared_resource_expression(expression, resource_definitions);
    let result =
        |value| expand_declared_resource_value(value, resource_definitions, expected_integer);
    Ok(match expression {
        SyntaxTerm::SequenceConcat(left, right) => {
            SyntaxTerm::SequenceConcat(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::Add(left, right) => {
            SyntaxTerm::Add(Box::new(result(*left)?), Box::new(result(*right)?))
        }
        SyntaxTerm::Subtract(left, right) => {
            SyntaxTerm::Subtract(Box::new(result(*left)?), Box::new(result(*right)?))
        }
        SyntaxTerm::Multiply(left, right) => match (result(*left)?, result(*right)?) {
            (SyntaxTerm::Resource(left), SyntaxTerm::Resource(right)) => {
                SyntaxTerm::Resource(Box::new(ResourceSubject::Star(left, right)))
            }
            (left, right) => SyntaxTerm::Multiply(Box::new(left), Box::new(right)),
        },
        SyntaxTerm::Divide(left, right) => {
            SyntaxTerm::Divide(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::Remainder(left, right) => {
            SyntaxTerm::Remainder(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::ShiftLeft(left, right) => {
            SyntaxTerm::ShiftLeft(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::RustShiftLeft(left, right) => {
            SyntaxTerm::RustShiftLeft(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::ShiftRight(left, right) => {
            SyntaxTerm::ShiftRight(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::RustShiftRight(left, right) => {
            SyntaxTerm::RustShiftRight(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::BitwiseAnd(left, right) => {
            let operand = |term| {
                recurse(term)
                    .map(Box::new)
                    .map_err(|error| error.with_context("`&` requires integer operands"))
            };
            SyntaxTerm::BitwiseAnd(operand(*left)?, operand(*right)?)
        }
        SyntaxTerm::BitwiseOr(left, right) => {
            SyntaxTerm::BitwiseOr(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::BitwiseXor(left, right) => {
            SyntaxTerm::BitwiseXor(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
        }
        SyntaxTerm::Index(base, index) => {
            SyntaxTerm::Index(Box::new(recurse(*base)?), Box::new(recurse(*index)?))
        }
        _ => unreachable!("non-binary contract expression"),
    })
}

// Keep the remaining recursive expression cases out of the frame retained by
// each nested expression.
#[inline(never)]
fn expand_declared_resource_expression_children(
    expression: SyntaxTerm,
    resource_definitions: &DeclaredResourceScope,
    expected_integer: bool,
) -> Result<SyntaxTerm, ClickError> {
    let recurse =
        |expression| expand_declared_resource_expression(expression, resource_definitions);
    let result =
        |value| expand_declared_resource_value(value, resource_definitions, expected_integer);
    Ok(match expression {
        SyntaxTerm::Negate(inner) => SyntaxTerm::Negate(Box::new(result(*inner)?)),
        SyntaxTerm::Proposition(proposition) => SyntaxTerm::Proposition(Box::new(
            expand_declared_resource_proposition(*proposition, resource_definitions)?,
        )),

        SyntaxTerm::Lambda {
            parameters,
            result,
            body,
        } => {
            let constructors = &resource_definitions.constructors;
            let body = constructors.with_scope(|| {
                for (name, ty) in &parameters {
                    constructors.bind(name, Some(ty.clone()));
                }
                recurse(*body)
            });
            SyntaxTerm::Lambda {
                parameters,
                result,
                body: Box::new(body?),
            }
        }
        SyntaxTerm::Apply {
            function,
            arguments,
        } => SyntaxTerm::Apply {
            function: Box::new(recurse(*function)?),
            arguments: arguments
                .into_iter()
                .map(recurse)
                .collect::<Result<_, _>>()?,
        },

        SyntaxTerm::Package { form, operand } => {
            let operand = recurse(*operand)?;
            let operand = if matches!(form, PackageForm::Pack) {
                resource_definitions
                    .constructors
                    .standalone(operand, Site::Pack)?
            } else {
                operand
            };
            form.apply(operand)
        }
        SyntaxTerm::TypeOf(value) => SyntaxTerm::TypeOf(Box::new(
            resource_definitions
                .constructors
                .standalone(recurse(*value)?, Site::TypeOf)?,
        )),
        SyntaxTerm::MachineContext(ty, value) => {
            if let InterfaceType::Parameter(p) = ty {
                let constructors = &resource_definitions.constructors;
                if constructors.is_signed_parameter(p.name()) {
                    let mut inner = recurse(*value)?;
                    machine_context::signed_parameter(p.name(), &mut inner)?;
                    if constructors.word_operand_type(&inner)
                        != Some(machine_context::lexical_type(ty))
                    {
                        return Err(ClickError::new(format!(
                            "expected a value of `{}` in signed context",
                            p.name()
                        )));
                    }
                    return Ok(inner);
                }
                if !constructors.is_unsigned_parameter(p.name()) {
                    return Err(ClickError::new(format!(
                        "an unsigned arithmetic context requires the bound `{}: uintn` or a signed value requires `{}: intn`",
                        p.name(),
                        p.name()
                    )));
                }
                let mut inner = recurse(*value)?;
                if !matches!(&inner, SyntaxTerm::MachineContext(t, _) if *t == ty) {
                    inner = machine_context::annotate_parameter(p.name(), inner)?;
                }
                return Ok(inner);
            }
            let inner = recurse(*value)?;
            if matches!(&inner, SyntaxTerm::MachineContext(t, _) if *t == ty) {
                inner
            } else {
                SyntaxTerm::MachineContext(ty, Box::new(inner))
            }
        }
        SyntaxTerm::IntegerContext(value) => {
            // Explicit and inferred domains observe the same result positions
            // after resolving imported calls and instantiated match fields.
            // A complete fold is one such operand. Its own step and
            // initial value determine what the outer context observes.
            let mut value = recurse(*value)?;
            resource_definitions
                .constructors
                .check_calculation(&mut value, &ClickType::Integer)?;
            value
        }
        SyntaxTerm::AlgebraicConstructor {
            algebraic_type,
            variant,
            arguments,
        } => {
            let mut constructor = SyntaxTerm::AlgebraicConstructor {
                algebraic_type,
                variant,
                arguments: arguments
                    .into_iter()
                    .map(recurse)
                    .collect::<Result<_, _>>()?,
            };
            resource_definitions
                .constructors
                .resolve_constructor(&mut constructor)?;
            constructor
        }
        SyntaxTerm::AlgebraicMatch { scrutinee, arms } => {
            let scrutinee = recurse(*scrutinee)?;
            let constructors = &resource_definitions.constructors;
            let scrutinee_type = constructors.scrutinee_type(&scrutinee);
            SyntaxTerm::AlgebraicMatch {
                arms: arms
                    .into_iter()
                    .map(|mut arm| {
                        let types = constructors.arm_binding_types(scrutinee_type.as_ref(), &arm);
                        let body = std::mem::replace(&mut arm.body, SyntaxTerm::ResourceWildcard);
                        arm.body =
                            constructors.with_bindings(&arm.bindings, types, || result(body))?;
                        Ok(arm)
                    })
                    .collect::<Result<_, ClickError>>()?,
                scrutinee: Box::new(scrutinee),
            }
        }
        SyntaxTerm::SequenceLiteral(elements) => SyntaxTerm::SequenceLiteral(
            elements
                .into_iter()
                .map(recurse)
                .collect::<Result<_, _>>()?,
        ),
        SyntaxTerm::CUnary { operand, op } => SyntaxTerm::CUnary {
            operand: Box::new(recurse(*operand)?),
            op,
        },
        SyntaxTerm::MemoryLoad {
            pointer,
            value_type,
            volatile,
            pointee_constant,
        } => SyntaxTerm::MemoryLoad {
            pointer: Box::new(recurse(*pointer)?),
            value_type,
            volatile,
            pointee_constant,
        },
        SyntaxTerm::Field {
            base,
            field,
            field_type,
            lowered,
            offset_bytes,
        } => SyntaxTerm::Field {
            base: Box::new(recurse(*base)?),
            field,
            field_type,
            lowered,
            offset_bytes,
        },
        SyntaxTerm::Exact(place) => SyntaxTerm::Exact(Box::new(
            recurse(*place).map_err(|error| error.with_context("`exact` takes a memory read"))?,
        )),
        SyntaxTerm::Old(body) => SyntaxTerm::Old(Box::new(result(*body)?)),
        SyntaxTerm::At {
            selector,
            expression,
        } => match result(*expression)? {
            SyntaxTerm::Resource(resource) => {
                SyntaxTerm::Resource(Box::new(ResourceSubject::At { selector, resource }))
            }
            expression => SyntaxTerm::At {
                selector,
                expression: Box::new(expression),
            },
        },
        SyntaxTerm::BitwiseNot(body) => SyntaxTerm::BitwiseNot(Box::new(recurse(*body)?)),
        SyntaxTerm::If {
            condition,
            then_branch,
            else_branch,
        } => SyntaxTerm::If {
            condition: Box::new(expand_declared_resource_proposition(
                *condition,
                resource_definitions,
            )?),
            then_branch: Box::new(result(*then_branch)?),
            else_branch: Box::new(result(*else_branch)?),
        },
        SyntaxTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => {
            let start = recurse(*start)?;
            let end = recurse(*end)?;
            let initial = recurse(*initial)?;
            let constructors = &resource_definitions.constructors;
            let exact =
                expected_integer || constructors.integer_fold_body(&body, &accumulator, &item);
            let (accumulator_type, item_type) =
                constructors.fold_binders(&start, &end, &initial, exact);
            let body = constructors.with_scope(|| {
                let integer = accumulator_type == ClickType::Integer;
                constructors.bind(&accumulator, Some(accumulator_type));
                constructors.bind(&item, Some(item_type));
                expand_declared_resource_value(*body, resource_definitions, integer)
            });
            SyntaxTerm::RangeFold {
                start: Box::new(start),
                end: Box::new(end),
                initial: Box::new(initial),
                accumulator,
                item,
                body: Box::new(body?),
            }
        }
        SyntaxTerm::Let {
            name,
            click_type,
            value,
            body,
        } => {
            let (value, previous) =
                expand_let_value(&name, click_type.as_ref(), *value, resource_definitions)?;
            let body = result(*body);
            resource_definitions.constructors.restore(previous);
            SyntaxTerm::Let {
                name,
                click_type,
                value: Box::new(value),
                body: Box::new(body?),
            }
        }
        SyntaxTerm::Call { name, arguments } => {
            let mut arguments = arguments.try_map_values(recurse)?;
            resource_definitions.constructors.resolve_call(
                CallKind::Function,
                &name,
                &mut arguments,
            )?;
            SyntaxTerm::Call { name, arguments }
        }
        SyntaxTerm::MethodCall {
            receiver,
            method,
            arguments,
        } => {
            let receiver = recurse(*receiver)?;
            let arguments = arguments
                .into_iter()
                .map(recurse)
                .collect::<Result<Vec<_>, _>>()?;
            let constructors = &resource_definitions.constructors;
            let mut resolved = constructors.resolve_method(receiver, &method, arguments)?;
            if let SyntaxTerm::Call { name, arguments } = &mut resolved {
                constructors.resolve_call(CallKind::Function, name, arguments)?;
            }
            resolved
        }
        expression => expression,
    })
}

fn declared_resource_info(
    name: &str,
    actual: usize,
    resource_definitions: &DeclaredResourceScope,
) -> Result<DeclaredResourceInfo, ClickError> {
    declared_resource_info_with_fields(name, actual, resource_definitions, false)
}

/// Population accounting covers only families declared `authorized resource`;
/// `authority(...)` and `count(...)` name nothing on any other family.
fn unauthorized_family_error(form: &str, family: &str) -> ClickError {
    ClickError::new(format!(
        "`{form}` names `{family}`, which is not an authorized family; declare it `authorized resource {family}(...)`"
    ))
}

fn declared_resource_info_with_fields(
    name: &str,
    actual: usize,
    resource_definitions: &DeclaredResourceScope,
    allow_fields: bool,
) -> Result<DeclaredResourceInfo, ClickError> {
    let Some(info) = resource_definitions.get(name) else {
        return Err(ClickError::new(format!(
            "unknown resource `{name}`{}",
            library_import_hint(name)
        )));
    };
    let expected = info.parameter_types.len() + info.resource_parameter_families.len();
    if expected != actual {
        return Err(ClickError::new(format!(
            "resource `{name}` expects {expected} argument(s), got {actual}"
        )));
    }
    if info.has_fields && !allow_fields {
        return Err(ClickError::new(format!(
            "resource `{name}` has fields; bind it with `owns name: {name}(...);`"
        )));
    }
    Ok(info.clone())
}

fn reject_counted_field_resource(
    resource: &ResourceClause,
    definitions: &DeclaredResourceScope,
) -> Result<(), ClickError> {
    match resource {
        ResourceClause::Declared { name, .. } if name == "mutex_use" => Err(ClickError::new(
            "`mutex_use` is exclusive and not countable",
        )),
        ResourceClause::Declared { name, .. }
            if matches!(name.as_str(), "publisher" | "subscriber") =>
        {
            Err(ClickError::new(format!(
                "`{name}` is exclusive and not countable"
            )))
        }
        ResourceClause::Declared { name, .. } if name == "mutex_live" => Err(ClickError::new(
            "`mutex_live` is exclusive and not countable",
        )),
        ResourceClause::Declared { name, .. } if name == "mutex_guard" => Err(ClickError::new(
            "`mutex_guard` is exclusive and not countable",
        )),
        ResourceClause::Declared { name, .. } if name == "authority" => Err(ClickError::new(
            "`authority` is exclusive and not countable",
        )),
        ResourceClause::Declared { name, .. }
            if definitions.get(name).is_some_and(|info| info.has_fields) =>
        {
            Err(ClickError::new(format!(
                "resource `{name}` has fields; quantities require separately named members"
            )))
        }
        ResourceClause::Quantified { resource, .. } => {
            reject_counted_field_resource(resource, definitions)
        }
        _ => Ok(()),
    }
}

pub(in crate::surface) fn combined_predicate_definitions(
    file: &ClickFile,
) -> Result<Vec<PredicateDefinition>, ClickError> {
    let mut definitions = file_library(file)?.file.predicate_definitions().to_vec();
    definitions.extend(file.predicate_definitions().iter().cloned());
    Ok(definitions)
}

pub(in crate::surface) fn combined_click_function_definitions(
    file: &ClickFile,
) -> Result<Vec<ClickFunctionDefinition>, ClickError> {
    let mut definitions = file_library(file)?
        .file
        .click_function_definitions()
        .to_vec();
    definitions.extend(file.click_function_definitions().iter().cloned());
    Ok(definitions)
}

pub(in crate::surface) fn combined_resource_definitions(
    file: &ClickFile,
) -> Result<Vec<ResourceDefinition>, ClickError> {
    let mut definitions = file_library(file)?.resource_definitions().to_vec();
    definitions.extend(file.resource_definitions().iter().cloned());
    Ok(definitions)
}

/// The standard library's definitions followed by a file's, borrowed rather
/// than copied: the library is shared by every verification in the process.
pub(in crate::surface) struct CombinedDefinitions<'a, T: 'static> {
    standard_library: &'static [T],
    file: &'a [T],
}

impl<'a, T> CombinedDefinitions<'a, T> {
    pub(in crate::surface) fn iter(
        &self,
    ) -> std::iter::Chain<std::slice::Iter<'a, T>, std::slice::Iter<'a, T>> {
        self.standard_library.iter().chain(self.file.iter())
    }
}

impl<'a, T> IntoIterator for &CombinedDefinitions<'a, T> {
    type Item = &'a T;
    type IntoIter = std::iter::Chain<std::slice::Iter<'a, T>, std::slice::Iter<'a, T>>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(in crate::surface) fn combined_theorem_definitions(
    file: &ClickFile,
) -> Result<CombinedDefinitions<'_, TheoremDefinition>, ClickError> {
    Ok(CombinedDefinitions {
        standard_library: file_library(file)?.theorem_definitions(),
        file: file.theorem_definitions(),
    })
}

/// The whole Click library's theorems followed by `file`'s, as proof
/// checking sees them: built-in tactics apply library theorems whatever a
/// file imports.
#[cfg(test)]
pub(in crate::surface) fn proof_theorem_definitions(
    file: &ClickFile,
) -> Result<CombinedDefinitions<'_, TheoremDefinition>, ClickError> {
    Ok(CombinedDefinitions {
        standard_library: full_library()?.theorem_definitions(),
        file: file.theorem_definitions(),
    })
}

/// The standard library's theorem definitions in declaration order.
///
/// A verification uses these as dependency declarations; it does not re-prove
/// them. [`crate::surface::verify_standard_library`] is the one entry point that
/// proves them.
pub(in crate::surface) fn standard_library_theorem_definitions()
-> Result<&'static [TheoremDefinition], ClickError> {
    Ok(full_library()?.theorem_definitions())
}

/// The declaration-order position of the named theorem in the whole Click
/// library.
pub(in crate::surface) fn standard_library_theorem_index(name: &str) -> Option<usize> {
    full_library().ok()?.theorem_index().get(name).copied()
}

/// A produced instance is of the resource its callee's contract names,
/// as an explicit fold's result is. The name it binds may have held a child
/// an earlier unfold introduced, whose slot fixed another resource; that
/// child's resource no longer describes it.
fn record_produced_instances(transport: &CallBinderTransport, definitions: &DeclaredResourceScope) {
    for produced in transport.produced() {
        if let (Some(family), Some(identity)) = (produced.family(), produced.identity().instance())
        {
            definitions.record_instance(identity, family, true);
        }
    }
}

fn validate_resource_reference_arguments(
    name: &str,
    arguments: &[SyntaxTerm],
    references: &[ResourceInstanceBinding],
    info: &DeclaredResourceInfo,
    definitions: &DeclaredResourceScope,
) -> Result<(), ClickError> {
    if arguments.len() != info.parameter_types.len()
        || references.len() != info.resource_parameter_families.len()
    {
        return Err(ClickError::new(format!(
            "resource `{name}` expects {} ordinary and {} named resource argument(s)",
            info.parameter_types.len(),
            info.resource_parameter_families.len()
        )));
    }
    for (reference, expected) in references.iter().zip(&info.resource_parameter_families) {
        definitions.refuse_ambiguous(reference.instance()?, &reference.name)?;
        let actual = definitions
            .instance_resource(reference.instance()?)
            .ok_or_else(|| {
                ClickError::new(format!("unknown resource argument `{}`", reference.name))
            })?;
        if &actual != expected {
            return Err(ClickError::new(format!(
                "resource argument `{}` is `{actual}`, requires `{expected}`",
                reference.name
            )));
        }
    }
    Ok(())
}
