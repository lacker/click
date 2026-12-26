//! A transfer can name the type of a previous input without naming an
//! occurrence of that type. Concrete projections expand to ordinary clauses.
//! The selected runtime supplies the remaining projections at a call.
use super::*;
use crate::kernel::{
    DependentTransfer, ResourceBinder, ResourceTransferRole, TransferSource,
    thread_runtime::{ThreadRuntimeBinding, runtime_binder_ids},
};
use crate::languages::c::thread_runtime as runtime;
use std::sync::OnceLock;

type Declarations = BTreeMap<String, BTreeMap<String, CalleeResourceBinder>>;

struct RuntimeInterface {
    binders: Declarations,
    binding: ThreadRuntimeBinding,
}

fn runtime_interface() -> Result<&'static RuntimeInterface, ClickError> {
    static INTERFACE: OnceLock<Result<RuntimeInterface, String>> = OnceLock::new();
    INTERFACE
        .get_or_init(|| load_interface(runtime::INTERFACE).map_err(|error| error.to_string()))
        .as_ref()
        .map_err(|error| ClickError::new(error.clone()))
}

pub(in crate::surface) fn runtime_binding() -> Result<ThreadRuntimeBinding, ClickError> {
    Ok(runtime_interface()?.binding.clone())
}

fn load_interface(source: &str) -> Result<RuntimeInterface, ClickError> {
    let header = runtime::declarations().map_err(|error| ClickError::new(error.to_string()))?;
    let mut parser = Parser::with_program_layouts_and_catalog(
        source,
        ProgramLayouts {
            c_typedefs: header.head_typedefs,
            struct_layouts: header.structs.into_iter().collect(),
            union_layouts: header.unions.into_iter().collect(),
            ..Default::default()
        },
        Some(&crate::source::SourceContainer::new(
            runtime::INTERFACE_PATH,
            0,
        )),
        None,
        &ObjectModels::default(),
    )?;
    parser.resource_ids = runtime_binder_ids();
    parser.deferred_types = true;
    let file = validation::expand_declared_resource_clauses_for_project(
        parser.parse_file_items(&[])?,
        &BTreeMap::new(),
    )?;
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let definitions = SpecDefinitions::without_structs(&predicates, &functions);
    let resources = ResourceEnvironment::new(&[]);
    let mut binding = runtime::ModeledPthreadBinding::builtin().kernel_binding();
    for block in file.function_blocks() {
        let signature = block.signature();
        let name = signature.name();
        let prototype = header
            .function_declarations
            .get(name)
            .ok_or_else(|| ClickError::new(format!("missing runtime prototype for `{name}`")))?;
        if !block.is_external()
            || signature.return_type() != prototype.return_type()
            || signature.parameters().len() != prototype.parameters().len()
            || signature
                .parameters()
                .iter()
                .zip(prototype.parameters())
                .any(|(p, actual)| {
                    p.interface_type() != actual.interface_type()
                        || p.pointee_is_constant() != actual.pointee_is_constant()
                })
        {
            return Err(ClickError::new(format!(
                "runtime contract for `{name}` must match its prototype"
            )));
        }
        let function = verification::external_c_function(block);
        let (inputs, outputs) =
            verification::function_resource_summary(block, &function, definitions, &resources)?;
        let program = function.to_kernel_function();
        let result = signature.return_type().to_kernel_type();
        let entry = ExecutionState::new();
        let lower = |proposition, result| {
            lowering::elaborate_contract_proposition(
                ParameterBinding::new(function.parameters(), &[]),
                &entry,
                proposition,
                definitions,
                function.global_declarations(),
                result,
            )
        };
        let requires = block
            .requires()
            .iter()
            .filter_map(Requirement::proposition)
            .map(|p| lower(p, None))
            .collect::<Result<Vec<_>, _>>()?;
        let ensures = block
            .ensures()
            .iter()
            .filter_map(|e| match e.ensure() {
                Ensure::Proposition(p) => Some(lower(p, Some(result))),
                Ensure::Resource(_) => None,
            })
            .collect::<Result<Vec<_>, _>>()?;
        let function = program
            .with_resource_summary(inputs, outputs)
            .with_contract(requires, ensures, vec![], vec![], false);
        binding
            .declare(
                name,
                function.contract_interface().clone(),
                block.dependent_transfers.clone(),
            )
            .map_err(|err| ClickError::new(format!("{name}: {err}")))?;
    }
    for operation in crate::kernel::thread_runtime::MutexOperation::ALL {
        use runtime::PthreadName;
        if binding.interface(operation.name()).is_none() {
            return Err(ClickError::new(format!(
                "missing declaration of `{}`",
                operation.name()
            )));
        }
    }
    Ok(RuntimeInterface {
        binders: parser.callee_resource_binders,
        binding,
    })
}

impl Parser {
    pub(super) fn import_runtime_contracts(
        &mut self,
        selected: runtime::CThreadRuntime,
    ) -> Result<(), ClickError> {
        if selected == runtime::CThreadRuntime::None {
            return Ok(());
        }
        if self.deferred_types {
            return Err(self.error("a runtime interface cannot select a runtime"));
        }
        self.callee_resource_binders
            .extend(runtime_interface()?.binders.clone());
        self.callee_resource_binders
            .entry(runtime::ATOMIC_INIT_NAME.to_owned())
            .or_default()
            .insert(
                "payload".into(),
                CalleeResourceBinder {
                    identity: ResourceBinder::Instance(runtime::atomic_init_payload()),
                    family: None,
                    resource: None,
                    transfer: None,
                    parameter_names: vec!["object".into(), "value".into()],
                    kind: CalleeResourceBinderKind::Type,
                },
            );
        Ok(())
    }

    fn projection(&mut self) -> Result<(String, bool), ClickError> {
        self.expect_ident_spelling("type_of")?;
        self.expect(Token::LParen)?;
        let input = self.expect_resource_binder("resource input")?;
        let payload = self.peek() == Some(&Token::Dot);
        if payload {
            self.position += 1;
            self.expect_ident_spelling("payload")?;
        }
        self.expect(Token::RParen)?;
        Ok((input, payload))
    }

    /// A projected concrete clause takes the input's family and arguments.
    /// The outer declaration supplies an independent instance ID.
    pub(super) fn project_input_type(&mut self) -> Result<ResourceClause, ClickError> {
        let (input, payload) = self.projection()?;
        let Some(ResourceClause::Named { resource, .. }) = self.entry_resource_targets.get(&input)
        else {
            return Err(self.error(format!(
                "type_of requires an earlier resource input `{input}`"
            )));
        };
        let mut projected = if payload {
            payload_type(resource).cloned().ok_or_else(|| {
                self.error(format!(
                    "resource input `{input}` does not declare a payload type"
                ))
            })?
        } else {
            *resource.clone()
        };
        // Capture only the type arguments. A new instance's observations
        // and ownership still come from the clause's own (possibly post)
        // state. In particular a pointer loaded at entry can change later.
        match &mut projected {
            ResourceClause::Declared { arguments, .. } => {
                for argument in arguments {
                    if !matches!(argument, SyntaxTerm::Old(_)) {
                        *argument = SyntaxTerm::Old(Box::new(argument.clone()));
                    }
                }
            }
            ResourceClause::OwnMemory(segment) => segment.state = ContractSegmentState::Old,
            _ => return Err(self.error("type_of requires one named owned assertion")),
        }
        Ok(projected)
    }

    /// A trusted declaration may leave the family abstract. Record a
    /// dependency on the supplied binder ID, never its local spelling.
    pub(super) fn parse_dependent_transfer(&mut self, callee: &str) -> Result<bool, ClickError> {
        let role = match self.peek_ident() {
            Some("consumes") => ResourceTransferRole::Consume,
            Some("produces") => ResourceTransferRole::Produce,
            _ => return Ok(false),
        };
        if self.tokens.get(self.position + 2) != Some(&Token::Colon)
            || !matches!(self.tokens.get(self.position + 3), Some(Token::Ident(word)) if word == "type_of" || word == "optional")
        {
            return Ok(false);
        }
        let start = self.position;
        self.position += 1;
        let name = self.expect_resource_binder("resource binder")?;
        self.expect(Token::Colon)?;
        let optional = self.peek_ident() == Some("optional");
        if optional && !self.deferred_types {
            self.position = start;
            return Ok(false);
        }
        if optional {
            self.position += 1;
            self.expect(Token::LParen)?;
        }
        let source = if optional && self.peek_ident() == Some("Resource") {
            self.expect_ident_spelling("Resource")?;
            if role != ResourceTransferRole::Consume {
                return Err(self.error("an optional deposit is an input"));
            }
            TransferSource::Supplied
        } else {
            let (input, payload) = self.projection()?;
            if !self.deferred_types {
                // Concrete types expand through the ordinary clause parser.
                // Only a unary permission carries an abstract payload.
                let abstract_input = payload && self.entry_resource_targets.get(&input)
                    .is_some_and(|r| matches!(r, ResourceClause::Named { resource, .. }
                        if matches!(resource.as_ref(), ResourceClause::Declared {name, resource_type_arguments, ..}
                            if name == "mutex_use" && resource_type_arguments.is_empty())));
                if !abstract_input {
                    self.position = start;
                    return Ok(false);
                }
            }
            let entry = self
                .callee_resource_binders
                .get(callee)
                .and_then(|bindings| bindings.get(&input))
                .filter(|entry| entry.kind == CalleeResourceBinderKind::Supplied)
                .ok_or_else(|| self.error("type_of requires an earlier input"))?;
            if !payload || !matches!(entry.family.as_deref(), Some("mutex_use" | "mutex_live")) {
                return Err(self.error("input does not declare this association"));
            }
            TransferSource::Payload(entry.identity)
        };
        if optional {
            self.expect(Token::RParen)?;
        }
        self.expect(Token::Semicolon)?;
        if self.names.resource_bindings.contains_key(&name)
            || self.names.contains(NameKind::ContractBinding, &name)
        {
            return Err(self.error("duplicate resource transfer"));
        }
        self.names
            .set_scoped(NameKind::ContractBinding, &name, true);
        let identity = self.resource_ids.instance();
        let entry = CalleeResourceBinder {
            identity: ResourceBinder::Instance(identity),
            family: None,
            resource: None,
            parameter_names: vec![],
            kind: if role == ResourceTransferRole::Produce {
                CalleeResourceBinderKind::Produced
            } else {
                CalleeResourceBinderKind::Supplied
            },
            transfer: Some(DependentTransfer {
                name: name.clone(),
                identity,
                role,
                source,
                optional,
            }),
        };
        if self
            .callee_resource_binders
            .entry(callee.to_owned())
            .or_default()
            .insert(name, entry)
            .is_some()
        {
            return Err(self.error("duplicate resource transfer"));
        }
        Ok(true)
    }

    /// Only recover the caller's syntax for further proof steps. The
    /// actual resource and all observations come from the kernel transition.
    pub(super) fn instantiate_transfer_types(
        &self,
        declarations: &mut BTreeMap<String, CalleeResourceBinder>,
        supplied: &[CallBinderBinding],
    ) -> Result<(), ClickError> {
        // A deposited assertion supplies the associated type on the
        // resulting lifetime. Keep its syntax for typing future calls only.
        let actual = |id: ResourceBinder| {
            let argument = supplied.iter().find(|b| b.binder_identity == id)?;
            let ResourceClause::Named { resource, .. } =
                self.names.resource_targets.get(&argument.instance)?
            else {
                return None;
            };
            Some(resource.as_ref())
        };
        let deposit = declarations.values().find_map(|entry| {
            let dep = entry.transfer.as_ref()?;
            (dep.source == TransferSource::Supplied).then(|| actual(entry.identity))?
        });
        for (name, entry) in declarations {
            if entry.kind == CalleeResourceBinderKind::Produced
                && entry.family.as_deref() == Some("mutex_live")
                && let Some(resource) = deposit
                && let Some(ResourceClause::Named {
                    resource: output, ..
                }) = &mut entry.resource
                && let ResourceClause::Declared {
                    resource_type_arguments,
                    ..
                } = output.as_mut()
            {
                resource_type_arguments.push(resource.clone());
            }
            let Some(DependentTransfer {
                source: TransferSource::Payload(input),
                ..
            }) = &entry.transfer
            else {
                continue;
            };
            let Some(resource) = actual(*input) else {
                continue;
            };
            let Some(
                payload @ ResourceClause::Declared {
                    name: family,
                    type_schema,
                    ..
                },
            ) = payload_type(resource)
            else {
                // An opaque permission carries any payload with the guard.
                // The empty assertion also has no separately named transfer.
                entry.transfer.as_mut().unwrap().optional = true;
                continue;
            };
            // Compare the selected instance in the checked transition.
            // It can report both fully instantiated types and use equality
            // evidence for the arguments.
            entry.family = Some(family.clone());
            entry.resource = Some(ResourceClause::Named {
                binding: ResourceInstanceBinding {
                    unnamed: false,
                    name: name.clone(),
                    identity: entry.identity,
                    children: vec![],
                    schema: type_schema.clone(),
                    fields: None,
                    fold_fields: None,
                    child_bindings: None,
                    from_call: false,
                },
                resource: Box::new(payload.clone()),
            });
        }
        Ok(())
    }
}

fn payload_type(resource: &ResourceClause) -> Option<&ResourceClause> {
    let ResourceClause::Declared {
        resource_type_arguments,
        ..
    } = resource
    else {
        return None;
    };
    let [payload] = resource_type_arguments.as_slice() else {
        return None;
    };
    Some(payload)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        ResourceFamily,
        ResourceTransferRole::{Borrow, Consume, Produce},
    };
    use runtime::{
        MutexOperation::{Destroy, Init, Lock, Unlock},
        PthreadName,
    };

    #[test]
    fn declarations_link_resource_types_by_id_and_preserve_the_input_permission() {
        let interface = runtime_interface().unwrap();
        let rebuilt = load_interface(runtime::INTERFACE).unwrap();
        assert_eq!(interface.binding, rebuilt.binding);
        let mut ids = BTreeSet::from([runtime::atomic_init_payload().variable()]);
        for (op, roles) in [
            (
                Init,
                vec![
                    (ResourceFamily::Memory, Consume),
                    (ResourceFamily::MutexLive, Produce),
                ],
            ),
            (
                Destroy,
                vec![
                    (ResourceFamily::MutexLive, Consume),
                    (ResourceFamily::Memory, Produce),
                ],
            ),
            (
                Lock,
                vec![
                    (ResourceFamily::MutexUse, Borrow),
                    (ResourceFamily::MutexGuard, Produce),
                ],
            ),
            (
                Unlock,
                vec![
                    (ResourceFamily::MutexUse, Borrow),
                    (ResourceFamily::MutexGuard, Consume),
                ],
            ),
        ] {
            let contract = interface.binding.interface(op.name()).unwrap();
            assert!(!contract.opaque_contract_supported());
            assert_eq!(
                contract
                    .named_transfers()
                    .map(|s| (s.family(), s.role()))
                    .collect::<Vec<_>>(),
                roles
            );
            for s in contract.named_transfers() {
                let id = s.binding_identity().unwrap();
                assert!(ids.insert(id.variable()));
                assert_eq!(
                    interface.binders[op.name()][s.binding_name().unwrap()].identity,
                    id
                );
            }
            for t in contract.dependent_transfers() {
                assert!(ids.insert(t.identity.variable()));
                assert_eq!(
                    interface.binders[op.name()][&t.name].identity.instance(),
                    Some(t.identity)
                );
            }
            if matches!(op, Lock | Unlock) {
                assert_eq!(
                    contract.resource_requires()[0],
                    contract.resource_ensures()[0]
                );
                let [transfer] = contract.dependent_transfers() else {
                    panic!("one dependent state")
                };
                assert_eq!(
                    transfer.source,
                    TransferSource::Payload(
                        contract.resource_requires()[0].binding_identity().unwrap()
                    )
                );
                assert_eq!(transfer.role, if op == Lock { Produce } else { Consume });
            }
        }
        let mut ordinary = crate::kernel::ResourceBinderIds::default();
        for _ in 0..ids.len() {
            assert!(!ids.contains(&ordinary.instance().variable()));
        }
    }

    #[test]
    fn runtime_maps_follow_the_declaration_even_when_all_resource_binders_are_renamed() {
        let renamed = runtime::INTERFACE
            .replace("access", "permission")
            .replace("state:", "contents:")
            .replace("guard:", "held_lock:");
        let runtime = load_interface(&renamed).unwrap();
        let lock = &runtime.binders[Lock.name()];
        assert_eq!(lock.len(), 3);
        assert_eq!(
            lock["contents"].transfer.as_ref().unwrap().source,
            TransferSource::Payload(lock["permission"].identity)
        );
        assert_eq!(lock["held_lock"].kind, CalleeResourceBinderKind::Produced);
        for invalid in ["missing.payload", "guard.payload", "access.unknown"] {
            assert!(load_interface(&renamed.replace("permission.payload", invalid)).is_err());
        }
    }

    #[test]
    fn the_selected_transition_requires_the_declared_signature_and_effect() {
        for (original, replacement) in [
            ("requires attr == 0;", ""),
            ("ensures result == 0;", "ensures result == 1;"),
            ("pthread_mutex_t *mutex", "int *mutex"),
            ("consumes storage:", "owns storage:"),
            ("produces guard:", "consumes guard:"),
            (
                "state: type_of(access.payload)",
                "access: type_of(access.payload)",
            ),
            ("produces state: type_of(access.payload);", ""),
        ] {
            let changed = runtime::INTERFACE.replacen(original, replacement, 1);
            assert_ne!(changed, runtime::INTERFACE);
            assert!(load_interface(&changed).is_err(), "{changed}");
        }
        let omitted = &runtime::INTERFACE[..runtime::INTERFACE
            .find("int pthread_mutex_destroy")
            .unwrap()];
        assert!(load_interface(omitted).is_err());
    }
}
