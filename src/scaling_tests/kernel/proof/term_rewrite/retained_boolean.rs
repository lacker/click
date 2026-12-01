use super::*;

#[test]
fn retained_boolean_connective_rewriting_keeps_growing_dags_shared() {
    let _session = VerificationSession::enter();
    let from = Variable(992150);
    for size in [16_usize, 64, 256] {
        let mut root = KernelTerm::variable(KernelType::Bool, from);
        for index in 0..size {
            let side = KernelTerm::boolean_equal_raw([
                root.clone(),
                KernelTerm::variable(KernelType::Bool, Variable(992200 + index as u64)),
            ]);
            root = KernelTerm::boolean_if_raw([
                KernelTerm::variable(KernelType::Bool, Variable(993200 + index as u64)),
                root,
                side,
            ]);
        }
        for source in [from, Variable(994200)] {
            let program = BTreeMap::from([(
                source,
                TypedProgramValueReplacement::Bitvector(OldMachineTerm::bool_cast_stored(
                    MachineIntegerType::UInt8,
                    crate::kernel::StoredConditionTerm::variable(Variable(994201)),
                )),
            )]);
            let integer = BTreeMap::new();
            let algebraic = BTreeMap::new();
            let mut rewrite = TermRewrite::for_typed_variables(&program, &integer, &algebraic);
            let exports = KernelTermExport::machine_export_count();
            let (actual, work) = crate::instrumentation::measure_deterministic_work(|| {
                rewrite.shared_boolean_operand(&root).unwrap()
            });
            assert!(work <= 48 * (size + 1) + 128, "size={size}, work={work}");
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            assert!(!actual.has_cached_native_argument());
            assert!(rewrite.refusal().is_none());
            if source != from {
                assert_eq!(actual.id(), root.id());
            }
        }
    }
}

#[test]
fn stored_float_rewrite_probes_only_the_selected_native_key() {
    let _session = VerificationSession::enter();
    let format = KernelFloatType::Float64;
    let classify = |id| {
        KernelTerm::float_classify(
            format,
            FloatClassification::Finite,
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(id)),
        )
        .unwrap()
    };
    let root = classify(995101);
    let field = StoredConditionTerm::from_root(root.clone()).unwrap();
    let work = [1, 32, 256].map(|size| {
        let mut facts: HashMap<_, _> = (0..size)
            .map(|i| {
                (
                    KernelTermExport::condition(&classify(996000 + i)).unwrap(),
                    true,
                )
            })
            .collect();
        facts.insert(KernelTermExport::condition(&root).unwrap(), false);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_conditions(&facts).rewrite_written_field(&field)
        });
        assert_eq!(result.producer_view().constant(), Some(false));
        assert!(root.cached_condition_output().is_none());
        work
    });
    assert!(work.iter().all(|&units| units <= work[0] + 8), "{work:?}");
}
