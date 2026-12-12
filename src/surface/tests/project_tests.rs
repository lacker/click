use super::*;
use crate::kernel::{
    CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation, StoredConditionTerm,
};
use crate::surface::tests::raw_machine_comparison;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn c_constant_spellings_preserve_declared_identifiers_in_both_source_paths() {
    use crate::languages::c::compiler_import::PreparedCImport;

    for name in ["true", "false", "INFINITY", "NAN", "INFINITYF", "NANF"] {
        let source = format!(
            "int identity(int {name}) {{ return {name}; }}\n\
             int local(void) {{ int {name} = 7; return {name}; }}\n\
             static const int {name} = 9;\n\
             int global(void) {{ return {name}; }}\n"
        );
        let proof = format!(
            "verifying \"names.c\";\n\
             int identity(int {name}) {{ ensures result == {name}; }}\n\
             int local() {{ ensures result == 7; }}\n\
             int global() {{ ensures result == 9; }}\n"
        );
        verify_c_sources(&proof, &[("names.c", &source)])
            .unwrap_or_else(|error| panic!("ordinary {name}: {}", error.message()));
        let imports = [PreparedCImport::for_test("names.c", &source)];
        verify_c_prepared_sources(&proof, &imports)
            .unwrap_or_else(|error| panic!("prepared {name}: {}", error.message()));
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_00")]
fn c_constant_spellings_preserve_enumerators_and_functions() {
    use crate::languages::c::compiler_import::PreparedCImport;

    let source = "enum Constants { NAN = 3 };\n\
        static inline int INFINITY(void) { return 4; }\n\
        int combined(void) { return NAN + INFINITY(); }\n";
    let proof = "verifying \"declarations.c\";\n\
        int combined() { ensures result == 7; }\n";
    verify_c_sources(proof, &[("declarations.c", source)])
        .expect("ordinary enum and function declarations");
    let imports = [PreparedCImport::for_test("declarations.c", source)];
    verify_c_prepared_sources(proof, &imports).expect("prepared enum and function declarations");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_00")]
fn c_constant_spellings_do_not_prove_a_false_parameter_contract() {
    use crate::languages::c::compiler_import::PreparedCImport;

    let source = "int positive(int INFINITY) { return INFINITY > 0; }";
    let incorrect = "verifying \"positive.c\";\n\
        int positive(int INFINITY) { ensures result == 1; }";
    let correct = "verifying \"positive.c\";\n\
        int positive(int INFINITY) { requires INFINITY <= 0; ensures result == 0; }";
    assert!(verify_c_sources(incorrect, &[("positive.c", source)]).is_err());
    verify_c_sources(correct, &[("positive.c", source)])
        .expect("ordinary parameter-dependent contract");
    let imports = [PreparedCImport::for_test("positive.c", source)];
    assert!(verify_c_prepared_sources(incorrect, &imports).is_err());
    verify_c_prepared_sources(correct, &imports).expect("prepared parameter-dependent contract");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_00")]
fn c_constant_spellings_keep_actual_macro_expansion_authoritative() {
    use crate::languages::c::compiler_import::PreparedCImport;

    let source = "#define INFINITY 7\n\
        int expanded(void) { return INFINITY; }\n\
        #undef INFINITY\n\
        int identity(int INFINITY) { return INFINITY; }\n";
    let proof = "verifying \"macros.c\";\n\
        int expanded() { ensures result == 7; }\n\
        int identity(int INFINITY) { ensures result == INFINITY; }\n";
    verify_c_sources(proof, &[("macros.c", source)])
        .expect("macros expand before resolving surviving identifiers");
    let imports = [PreparedCImport::for_test(
        "macros.c",
        "# 2 \"macros.c\"\n\
         int expanded(void) { return 7; }\n\
         # 4 \"macros.c\"\n\
         int identity(int INFINITY) { return INFINITY; }\n",
    )];
    verify_c_prepared_sources(proof, &imports)
        .expect("prepared expanded tokens and surviving parameter references retain their meaning");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_01")]
fn location_verification_skips_unrelated_function_proofs() {
    let good_c = r#"
int32 good(int32 x) {
    return x;
}
"#;
    let bad_c = r#"
int32 bad(int32 x) {
    return x;
}
"#;
    let click_source = r#"
verifying "good.c";
verifying "bad.c";

int32 good(int32 x) {
    ensures result == x;
}

int32 bad(int32 x) {
    ensures result == x + 1;
}
"#;
    let sources = [("good.c", good_c), ("bad.c", bad_c)];
    let selected = click_source.find("ensures result == x;").unwrap();
    let position = expansion::position_at_offset(click_source, selected);

    verify_c_sources(click_source, &sources)
        .expect_err("complete verification should reject the bad function");
    let verified = verify_c_sources_at(click_source, &sources, position.line, position.column)
        .expect("location verification should skip the unrelated bad proof");
    assert!(
        verified
            .iter()
            .all(|theorem| theorem.function_block.signature().name() == "good")
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn location_verification_ignores_an_unselected_function_ranked_loop() {
    // A location-scoped run verifies one proof unit, so it builds a verified
    // loop rule only for the loops it checks. Planning termination for every
    // function in the file made C termination certification demand a rule for
    // a loop this run never visited, which failed `click audit` at every site
    // of any file whose other functions rank a loop while `click verify`
    // passed the same sidecar.
    let c_source = r#"
int32 identity(int32 x) {
    return x;
}

int32 count_to(int32 n) {
    int32 i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return i;
}
"#;
    let click_source = r#"
verifying "ranked.c";

int32 identity(int32 x) {
    ensures result == x;
}

int32 count_to(int32 n) {
    requires n >= 0;
    ensures result == n;
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i >= 0;
        invariant i <= n;

        initialize by close();
        maintain by {
            step();
        }
    }
    step();
    close();
}
"#;
    let sources = [("ranked.c", c_source)];
    verify_c_sources(click_source, &sources).expect("the whole file should verify");
    let selected = click_source.find("ensures result == x;").unwrap();
    let position = expansion::position_at_offset(click_source, selected);
    let verified = verify_c_sources_at(click_source, &sources, position.line, position.column)
        .expect("a scoped run must not demand a loop rule it was never going to build");
    assert!(
        verified
            .iter()
            .all(|theorem| theorem.function_block.signature().name() == "identity")
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_01")]
fn location_verification_assumes_unselected_callee_contracts() {
    let callee_c = r#"
int32 callee(int32 x) {
    return x + 1;
}
"#;
    let caller_c = r#"
int32 caller(int32 x) {
    int32 result;
    result = callee(x);
    return result;
}
"#;
    let click_source = r#"
verifying "callee.c";
verifying "caller.c";

int32 callee(int32 x) {
    ensures result == x;
} by {
    step_until(function.exit);
    close();
}

int32 caller(int32 x) {
    ensures result == x;
} by {
    step_until(function.exit);
    close();
}
"#;
    let sources = [("callee.c", callee_c), ("caller.c", caller_c)];
    let caller_proof = click_source.rfind("step_until(function.exit)").unwrap();
    let position = expansion::position_at_offset(click_source, caller_proof);

    let verified = verify_c_sources_at(click_source, &sources, position.line, position.column)
        .expect("targeted caller verification should assume its callee contract");
    assert!(
        verified
            .iter()
            .all(|theorem| { theorem.function_block.signature().name() == "caller" })
    );
    verify_c_sources(click_source, &sources)
        .expect_err("file selection must execute and reject the callee's failing proof");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_01")]
fn location_verification_of_a_refinement_finds_a_translation_unit_local_function() {
    // The address of a `static` function is keyed by its kernel name, which
    // carries its translation unit; selecting the theorem must still find
    // the function's declaration by its source name.
    let quiet_c = "static void quiet(void) { }\n";
    let click_source = r#"
verifying "quiet.c";
contract void Quiet() { ensures 1 == 1; }
void quiet() { ensures 1 == 1; } by { step_until(function.exit); close(); }
theorem quiet_by_execution() executes quiet() {
    ensures Quiet(&quiet) by { step_until(function.exit); close(); }
}
"#;
    let sources = [("quiet.c", quiet_c)];
    let selected = click_source.find("ensures Quiet(&quiet)").unwrap();
    let position = expansion::position_at_offset(click_source, selected);
    verify_c_sources_at(click_source, &sources, position.line, position.column)
        .expect("selecting the refinement theorem should verify it");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_01")]
fn a_translation_unit_local_target_keeps_its_file() {
    // Two units each define a `static` `pick`. The file-qualified kernel name
    // selects one definition, and its call closure is that definition's.
    let first_c = "int only_first(void) { return 1; }\n\
        static int pick(void) { return only_first(); }\n\
        int use_first(void) { return pick(); }\n";
    let second_c = "int only_second(void) { return 2; }\n\
        static int pick(void) { return only_second(); }\n\
        int use_second(void) { return pick(); }\n";
    let click_source = r#"
verifying "first.c" as first;
verifying "second.c" as second;
int32 first::pick() { ensures result == 1; }
int32 second::pick() { ensures result == 2; }
"#;
    let sources = [("first.c", first_c), ("second.c", second_c)];
    let file =
        crate::surface::verification::parse_click_file_with_c_sources(click_source, &sources)
            .unwrap();
    let parsed = crate::surface::verification::parse_verified_sources_context(
        &file,
        &crate::surface::verification::ProgramSourceContext::bundle(&sources),
    )
    .unwrap();
    for (unit, callee, other) in [
        ("first.c", "only_first", "only_second"),
        ("second.c", "only_second", "only_first"),
    ] {
        let target = parsed
            .iter()
            .find(|(_, (path, function))| path == unit && function.source_name() == "pick")
            .map(|(kernel_name, _)| kernel_name.clone())
            .unwrap();
        let required =
            crate::surface::verification::verification_required_functions(&file, &parsed, &target)
                .unwrap();
        assert!(required.contains(&target), "{required:?}");
        assert!(required.contains(callee), "{required:?}");
        assert!(!required.contains(other), "{required:?}");
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_01")]
fn external_dependency_report_is_transitive_and_per_function() {
    let helper_c = r#"
int32 helper(int32 x) {
    int32 result;
    result = external_identity(x);
    return result;
}
"#;
    let caller_c = r#"
int32 caller(int32 x) {
    return helper(x);
}
"#;
    let click_source = r#"
verifying "helper.c";
verifying "caller.c";

extern int32 external_identity(int32 x) {
    requires x >= 0;
    ensures result == x;
}

int32 helper(int32 x) {
    ensures result == x;
}

int32 caller(int32 x) {
    ensures result == x;
}
"#;
    let dependencies = c_external_dependencies(
        click_source,
        &[("helper.c", helper_c), ("caller.c", caller_c)],
    )
    .expect("external dependencies should parse");
    assert_eq!(
        dependencies.get("helper"),
        Some(&vec!["external_identity".to_string()])
    );
    assert_eq!(
        dependencies.get("caller"),
        Some(&vec!["external_identity".to_string()])
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_02")]
fn location_verification_does_not_inspect_an_unselected_abstract_callee_body() {
    let compare_c = r#"
int32 compare(int32 left, int32 right) {
    return left;
}
"#;
    let apply_c = r#"
int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) {
    int32 result;
    result = callback(left, right);
    return result;
}
"#;
    let caller_c = r#"
int32 caller() {
    int32 result;
    result = apply(&compare, 40, 2);
    return result;
}
"#;
    let click_source = r#"
verifying "compare.c";
verifying "apply.c";
verifying "caller.c";

int32 compare(int32 left, int32 right) {
    ensures result == left;
}

int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) {
    ensures result == left;
}

int32 caller() {
    ensures result == 40;
}
"#;
    let sources = [
        ("compare.c", compare_c),
        ("apply.c", apply_c),
        ("caller.c", caller_c),
    ];
    let caller_proof = click_source.rfind("ensures result == 40;").unwrap();
    let position = expansion::position_at_offset(click_source, caller_proof);

    let verified = verify_c_sources_at(click_source, &sources, position.line, position.column)
        .expect("the caller selection should assume the unselected helper contract");
    assert_eq!(verified.len(), 1);
    assert_eq!(
        verified[0]
            .selection
            .as_ref()
            .expect("partial verification should record its assumption boundary")
            .assumed_functions,
        &["compare".to_string(), "apply".to_string()]
    );

    let error = verify_c_sources(click_source, &sources)
        .expect_err("whole-project verification must still inspect the helper callback body");
    assert!(
        error.message().contains(
            "cannot verify call through function pointer `callback`: no matching named contract is available for this value"
        ),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_02")]
fn tactic_expansion_selects_only_the_containing_function_before_later_calls() {
    let sources = [
        ("first.c", "int32 first(int32 x) { return x; }"),
        ("later.c", "int32 later(int32 x) { return x; }"),
        (
            "caller.c",
            "int32 caller(int32 x) { int32 a = first(x); int32 b = later(x); return a + b; }",
        ),
    ];
    let click_source = r#"
verifying "first.c";
verifying "later.c";
verifying "caller.c";

int32 first(int32 x) { ensures result == x; } by close();
int32 later(int32 x) { ensures result == x; } by close();
int32 caller(int32 x) { ensures result == x + x; } by {
    step();
    step();
    step_until(function.exit);
    close();
}
"#;
    let source_map = sources.iter().copied().collect::<BTreeMap<_, _>>();
    let file = parse_click_file_with_c_sources(click_source, &sources).unwrap();
    let parsed = parse_verified_sources(&file, &source_map).unwrap();
    let required = tactic_expansion_required_functions(
        &file,
        &parsed,
        (
            ProofSite::FunctionClaim {
                function_name: "caller".to_string(),
                claim: ContractProofClaim::Grouped,
            },
            Some(0),
        ),
    )
    .unwrap();

    assert_eq!(required, BTreeSet::from(["caller".to_string()]));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.3s in the parallel gate"]
fn modular_call_state_anchor_checks_with_owned_resource() {
    let init_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_init(struct box* owner, int32 data[], int32 value) {
    owner->value = 0;
    owner->data = data;
    data[0] = 0;
    return 0;
}
"#;
    let read_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_read(struct box* owner) {
    return owner->data[0];
}
"#;
    let set_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_set(struct box* owner, int32 value) {
    int32 index;
    index = owner->value;
    owner->data[index] = value;
    owner->value = index + 1;
    return owner->value;
}
"#;
    let pipeline_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_pipeline(struct box* owner, int32 data[], int32 value) {
    int32 ignored;
    int32 observed;
    ignored = box_init(owner, data, value);
    ignored = box_set(owner, value);
    observed = box_read(owner);
    return observed;
}
"#;
    let click_source = r#"
resource owned_box(owner: struct box*) {
    owns owner->value;
    owns owner->data;
    owns owner->data[0..1];
    fact separate(memory(*owner), memory(owner->data[0..1]));
}

verifying "box_init.c";
verifying "box_set.c";
verifying "box_read.c";
verifying "box_pipeline.c";

int32 box_init(struct box* owner, int32 data[], int32 value) {
    requires separate(memory(*owner), memory(data[0..1]));
    consumes *owner;
    consumes data[0..1];
    produces owned_box(owner);
    ensures owner->data == data;
    ensures owner->value == 0;
} by {
    step_until(function.exit);
    have separate(memory(*owner), memory(owner->data[0..1])) by close();
    fold(owned_box(owner));
    close();
}

int32 box_read(struct box* owner) {
    views owned_box(owner);
    ensures result == owner->data[0];
}

int32 box_set(struct box* owner, int32 value) {
    requires owner->value == 0;
    owns owned_box(owner);
    ensures result == old(owner->value) + 1;
    ensures owner->value == old(owner->value) + 1;
    ensures owner->data[old(owner->value)] == value;
} by {
    unfold(owned_box(owner));
    have owner->value < 2147483647 by close();
    step_until(function.exit);
    have separate(memory(*owner), memory(owner->data[0..1])) by close();
    fold(owned_box(owner));
    close();
}

int32 box_pipeline(struct box* owner, int32 data[], int32 value) {
    requires separate(memory(*owner), memory(data[0..1]));
    consumes *owner;
    consumes data[0..1];
    produces owned_box(owner);
    ensures result == value;
} by {
    step_until(call(box_set, 0).entry);
    have owner->data == data by close();
    have owner->value == 0 by close();
    step(box_set);
    have owner->data[at(call(box_set, 0).entry, owner->value)] == value by {
        close();
    }
    have owner->data[0] == value by close();
    step_until(function.exit);
    close();
}
"#;

    verify_c_sources(
        click_source,
        &[
            ("box_init.c", init_c),
            ("box_set.c", set_c),
            ("box_read.c", read_c),
            ("box_pipeline.c", pipeline_c),
        ],
    )
    .expect("an explicit call-entry state should check with an owned resource");
}

/// deduce proves the pointer equality through the selected call
/// entry program points, retaining the equality rewrites in the certificate.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.6s in the parallel gate"]
fn state_bridged_solve_premises_expand_to_checked_offset_equality() {
    let init_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_init(struct box* owner, int32 data[], int32 value) {
    owner->value = value;
    owner->data = data;
    return 0;
}
"#;
    let touch_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_touch(struct box* owner) {
    owner->value = 1;
    return 0;
}
"#;
    let pipeline_c = r#"
struct box {
    int32 value;
    int32* data;
};

int32 box_pipeline(struct box* owner, int32 data[]) {
    int32 ignored;
    ignored = box_init(owner, data, 0);
    ignored = box_touch(owner);
    ignored = box_touch(owner);
    return 0;
}
"#;
    let click_source = r#"
resource owned_box(owner: struct box*) {
    owns owner->value;
    owns owner->data;
}

verifying "box_init.c";
verifying "box_touch.c";
verifying "box_pipeline.c";

int32 box_init(struct box* owner, int32 data[], int32 value) {
    consumes *owner;
    produces owned_box(owner);
    ensures owner->data == data;
    ensures owner->value == value;
} by {
    step_until(function.exit);
    fold(owned_box(owner));
    close();
}

int32 box_touch(struct box* owner) {
    owns owned_box(owner);
    ensures owner->data == old(owner->data);
} by {
    unfold(owned_box(owner));
    step_until(function.exit);
    fold(owned_box(owner));
    close();
}

int32 box_pipeline(struct box* owner, int32 data[]) {
    consumes *owner;
    produces owned_box(owner);
    ensures owner->data == data;
} by {
    step();
    step();
    step();
    step();
    have owner->data == data by {
        deduce(
            owner->data == at(region(3).entry, owner->data),
            at(region(3).entry, owner->data) == at(region(2).entry, owner->data),
            at(region(2).entry, owner->data) == data
        );
    }
    step_until(function.exit);
    close();
}
"#;
    let sources = [
        ("box_init.c", init_c),
        ("box_touch.c", touch_c),
        ("box_pipeline.c", pipeline_c),
    ];

    verify_c_sources(click_source, &sources)
        .expect("the state-bridged deduce certificate should check");

    let selected = click_source.find("have owner->data == data by {").unwrap();
    let position = expansion::position_at_offset(click_source, selected);
    let expanded =
        expand_c_tactic_source_at(click_source, &sources, position.line, position.column)
            .expect("expand deduce at the named program points");
    assert!(
        expanded.contains("rewrite(owner->data, at(region(3).entry, owner->data));"),
        "{expanded}"
    );
    assert!(!expanded.contains("normalize("), "{expanded}");

    let expanded = expand_c_claim_source(
        click_source,
        &sources,
        "box_pipeline",
        expansion::ContractProofClaim::Grouped,
    )
    .expect("expand the contract with its remaining execution steps");
    assert!(!expanded.contains("normalize("), "{expanded}");
    crate::surface::check_audit_claim(
        &crate::surface::claim_labels::claim(
            &expanded,
            &sources,
            "produces owned_box(owner);\n    ensures owner->data == data;\n} ‸by",
        ),
        true,
        || verify_c_sources(&expanded, &sources).map_err(|error| error.report()),
    )
    .unwrap_or_else(|error| panic!("{error}\n{expanded}"));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.5s in the parallel gate"]
fn execute_until_expands_mixed_state_call_postconditions() {
    let zero_c = r#"
struct counter {
    int32 value;
};

int32 zero(struct counter* owner) {
    owner->value = 0;
    return owner->value;
}
"#;
    let increment_c = r#"
struct counter {
    int32 value;
};

int32 increment(struct counter* owner) {
    int32 before;
    before = owner->value;
    owner->value = before + 1;
    return owner->value;
}
"#;
    let pipeline_c = r#"
struct counter {
    int32 value;
};

int32 pipeline(struct counter* owner) {
    int32 ignored;
    ignored = zero(owner);
    ignored = increment(owner);
    return owner->value;
}
"#;
    let click_source = r#"
resource counter(owner: struct counter*) {
    owns owner->value;
}

verifying "zero.c";
verifying "increment.c";
verifying "pipeline.c";

int32 zero(struct counter* owner) {
    consumes *owner;
    produces counter(owner);
    ensures result == 0;
    ensures owner->value == 0;
} by {
    step_until(function.exit);
    fold(counter(owner));
    close();
}

int32 increment(struct counter* owner) {
    requires owner->value < 2147483647;
    owns counter(owner);
    ensures result == old(owner->value) + 1;
    ensures owner->value == old(owner->value) + 1;
} by {
    unfold(counter(owner));
    step_until(function.exit);
    fold(counter(owner));
    close();
}

int32 pipeline(struct counter* owner) {
    consumes *owner;
    produces counter(owner);
    ensures result == 1;
    ensures owner->value == 1;
} by {
    step_until(statement(3).entry);
    have owner->value == 1 by close();
    step_until(function.exit);
    close();
}
"#;
    let sources = [
        ("zero.c", zero_c),
        ("increment.c", increment_c),
        ("pipeline.c", pipeline_c),
    ];

    let (verified, _events) =
        crate::instrumentation::collect(|| verify_c_sources(click_source, &sources));
    verified.expect("the original smart proof should verify");

    let frontier_have = click_source
        .find("have owner->value == 1 by close()")
        .unwrap();
    let have_position = expansion::position_at_offset(click_source, frontier_have);
    let have_expanded = expand_c_tactic_source_at(
        click_source,
        &sources,
        have_position.line,
        have_position.column,
    )
    .expect("the mixed-state frontier-local fact should expand");
    assert!(!have_expanded.contains("have owner->value == 1 by close()"));
    // Value-only proofs can now cite the current logical read directly;
    // only validity transport needs the historical read's source anchor.
    verify_c_sources(&have_expanded, &sources)
        .expect("the mixed-state frontier-local expansion should check");

    let selected = click_source
        .find("step_until(statement(3).entry);")
        .unwrap();
    let position = expansion::position_at_offset(click_source, selected);
    let expanded =
        expand_c_tactic_source_at(click_source, &sources, position.line, position.column)
            .expect("mixed-state smart execution should expand");
    assert!(!expanded.contains("step_until(statement(3).entry);"));
    verify_c_sources(&expanded, &sources)
        .expect("the mixed-state smart execution expansion should check");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6s in the parallel gate"]
fn execute_until_expands_vector_storage_call_postconditions() {
    let init_c = r#"
struct buffer {
    int32 len;
    int32 cap;
    int32* data;
};

int32 buffer_init(struct buffer* owner, int32 data[], int32 capacity) {
    owner->len = 0;
    owner->cap = capacity;
    owner->data = data;
    return owner->len;
}
"#;
    let push_c = r#"
struct buffer {
    int32 len;
    int32 cap;
    int32* data;
};

int32 buffer_push(struct buffer* owner, int32 value) {
    int32 index;
    int32* data;
    index = owner->len;
    data = owner->data;
    data[index] = value;
    owner->len = index + 1;
    return owner->len;
}
"#;
    let pipeline_c = r#"
struct buffer {
    int32 len;
    int32 cap;
    int32* data;
};

int32 buffer_pipeline(
    struct buffer* owner,
    int32 data[],
    int32 capacity,
    int32 value
) {
    int32 result;
    result = buffer_init(owner, data, capacity);
    result = buffer_push(owner, value);
    return result;
}
"#;
    let click_source = r#"
resource empty_buffer(owner: struct buffer*) {
    owns owner->len;
    owns owner->cap;
    owns owner->data;
    owns owner->data[0..owner->cap];
    fact owner->len == 0;
    fact 1 <= owner->cap;
    fact owner->cap <= 1073741823;
    fact separate(memory(*owner), memory(owner->data[0..owner->cap]));
}

resource buffer_storage(owner: struct buffer*) {
    owns owner->len;
    owns owner->cap;
    owns owner->data;
    owns owner->data[0..owner->cap];
    fact 0 <= owner->len;
    fact owner->len <= owner->cap;
    fact owner->cap <= 1073741823;
    fact viewable(owner->data[0..owner->len]);
    fact separate(memory(*owner), memory(owner->data[0..owner->cap]));
}

resource nonempty_buffer(owner: struct buffer*) {
    owns owner->len;
    owns owner->cap;
    owns owner->data;
    owns owner->data[0..owner->cap];
    fact 1 <= owner->len;
    fact owner->len <= owner->cap;
    fact owner->cap <= 1073741823;
    fact separate(memory(*owner), memory(owner->data[0..owner->cap]));
}

verifying "buffer_init.c";
verifying "buffer_push.c";
verifying "buffer_pipeline.c";

int32 buffer_init(struct buffer* owner, int32 data[], int32 capacity) {
    requires 1 <= capacity;
    requires capacity <= 1073741823;
    consumes *owner;
    consumes data[0..capacity];
    produces empty_buffer(owner);
    ensures result == 0;
    ensures owner->len == 0;
    ensures owner->cap == capacity;
    ensures owner->data == data;
} by {
    step_until(function.exit);
    fold(empty_buffer(owner));
    close();
}

int32 buffer_push(struct buffer* owner, int32 value) {
    requires owner->len < owner->cap;
    owns buffer_storage(owner);
    ensures result == old(owner->len) + 1;
    ensures owner->len == old(owner->len) + 1;
    ensures owner->data[old(owner->len)] == value;
    ensures owner->cap == old(owner->cap);
    ensures owner->data == old(owner->data);
} by {
    unfold(buffer_storage(owner));
    step_until(function.exit);
    have owner->len <= owner->cap by { close(); }
    apply(click::separation::contains_subrange(owner->data, 0, owner->cap, 0, owner->len));
    have viewable(owner->data[0..owner->cap]) by {
        observe(owner->data[0..owner->cap]);
        close();
    }
    apply(click::separation::viewable_restrict(
        memory(owner->data[0..owner->cap]), memory(owner->data[0..owner->len])));
    fold(buffer_storage(owner));
    close();
}

int32 buffer_pipeline(
    struct buffer* owner,
    int32 data[],
    int32 capacity,
    int32 value
) {
    requires 1 <= capacity;
    requires capacity <= 1073741823;
    consumes *owner;
    consumes data[0..capacity];
    produces nonempty_buffer(owner) by {
        step_until(call(buffer_push, 0).entry);
        unfold(empty_buffer(owner));
        have 0 <= owner->len by close();
        have owner->len <= owner->cap by close();
        have viewable(owner->data[0..owner->len]) by close();
        fold(buffer_storage(owner));
        step_until(statement(3).entry);
        unfold(buffer_storage(owner));
        have owner->len == 1 by close();
        have 1 <= owner->len by {
            rewrite(owner->len, 1);
            close();
        }
        fold(nonempty_buffer(owner));
        step_until(function.exit);
    }
}
"#;
    let sources = [
        ("buffer_init.c", init_c),
        ("buffer_push.c", push_c),
        ("buffer_pipeline.c", pipeline_c),
    ];

    let (verified, _events) =
        crate::instrumentation::collect(|| verify_c_sources(click_source, &sources));
    verified.expect("the original vector-shaped proof should verify");

    let selected = click_source
        .find("step_until(statement(3).entry);")
        .unwrap();
    let position = expansion::position_at_offset(click_source, selected);
    let expanded =
        expand_c_tactic_source_at(click_source, &sources, position.line, position.column)
            .expect("vector-shaped mixed-state smart execution should expand");
    assert!(!expanded.contains("step_until(statement(3).entry);"));
    verify_c_sources(&expanded, &sources)
        .expect("the vector-shaped mixed-state expansion should check");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_02")]
fn tactic_expansion_includes_a_call_at_the_execute_until_endpoint() {
    let callee_c = r#"
int32 callee(int32 x) {
    return x;
}
"#;
    let caller_c = r#"
int32 caller(int32 x) {
    int32 result;
    result = callee(x);
    return result;
}
"#;
    let click_source = r#"
verifying "callee.c";
verifying "caller.c";

int32 callee(int32 x) {
    ensures result == x;
}

int32 caller(int32 x) {
    ensures result == x;
} by {
    step_until(region(1).entry);
    step_until(function.exit);
    close();
}
"#;
    let sources = [("callee.c", callee_c), ("caller.c", caller_c)];
    let selected = click_source.find("step_until").unwrap();
    let position = expansion::position_at_offset(click_source, selected);

    let expanded =
        expand_c_tactic_source_at(click_source, &sources, position.line, position.column)
            .expect("the endpoint call dependency should be verified before expansion");
    assert!(!expanded.contains("step_until(region(1).entry);"));
}

/// A reusable session restores the kernel's tables to its baseline before each
/// check. Without that, every check's pinned state storage and load names
/// stay in the tables, so a session that audits many sites of one large proof
/// grows without limit. The same check, repeated, must leave the same number
/// of entries behind each time.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_02")]
fn retained_session_checks_leave_no_kernel_state_behind() {
    let c_source = r#"
int32 bump(int32 *p) {
    p[0] = p[0] + 0;
    p[0] = p[0] + 0;
    return p[0];
}
"#;
    let click_source = r#"
verifying "bump.c";

int32 bump(int32* p) {
    owns p[0..1];
    ensures result == old(p[0]);
}
"#;
    let sources = [("bump.c", c_source)];
    let position =
        expansion::position_at_offset(click_source, click_source.find("ensures").unwrap());
    let (session, _) =
        ProgramVerificationSession::new(click_source, &sources).expect("baseline should verify");
    let mut counts = Vec::new();
    for _ in 0..4 {
        session
            .verify_at(click_source, position.line, position.column)
            .expect("the unchanged proof unit rechecks");
        counts.push(crate::kernel::VerificationSession::state_entry_count());
    }
    assert!(
        counts.iter().all(|count| *count == counts[0]),
        "each check must start from the session's baseline tables: {counts:?}"
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_03")]
fn verification_session_erases_exceptional_proofs_but_preserves_contracts() {
    let source = r#"
verifying "identity.c";
int32 identity(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}
"#;
    let rewritten = source.replace(
        "\n}\n",
        "\n} by { step(); have result == x by { close(); } close(); }\n",
    );
    let position = expansion::position_at_offset(&rewritten, rewritten.find("step();").unwrap());
    let (session, _) = ProgramVerificationSession::new(
        source,
        &[("identity.c", "int32 identity(int32 x) { return x; }")],
    )
    .expect("baseline should verify");
    session
        .verify_at(&rewritten, position.line, position.column)
        .expect("normal and exceptional proof annotations belong to the selected proof unit");

    let exceptional_rewritten = source.replace("exception == 7;", "exception == 7 by { step(); }");
    let exceptional_position = expansion::position_at_offset(
        &exceptional_rewritten,
        exceptional_rewritten.find("step();").unwrap(),
    );
    session
        .verify_at(
            &exceptional_rewritten,
            exceptional_position.line,
            exceptional_position.column,
        )
        .expect("an individual exceptional clause's proof may also change");

    for changed in [
        rewritten.replace("exception == 7", "exception == 8"),
        rewritten
            .replace(" throws int32", "")
            .replace("    exceptional ensures exception == 7;\n", ""),
    ] {
        let changed_position =
            expansion::position_at_offset(&changed, changed.find("step();").unwrap());
        let error = session
            .verify_at(&changed, changed_position.line, changed_position.column)
            .expect_err("exceptional contracts and the throws channel must remain unchanged");
        assert!(
            error.message().contains("outside the selected proof unit"),
            "{}",
            error.message()
        );
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_03")]
fn verification_session_reuses_certified_dependencies_and_rechecks_target() {
    let callee_c = r#"
int32 callee(int32 x) {
    return x;
}
"#;
    let caller_c = r#"
int32 caller(int32 x) {
    int32 result;
    result = callee(x);
    return result;
}
"#;
    let click_source = r#"
verifying "callee.c";
verifying "caller.c";

int32 callee(int32 x) {
    ensures result == x;
} by {
    step_until(function.exit);
    close();
}

int32 caller(int32 x) {
    ensures result == x;
} by {
    step_until(function.exit);
    close();
}
"#;
    let sources = [("callee.c", callee_c), ("caller.c", caller_c)];
    let caller_solve = click_source.rfind("close();").unwrap();
    let position = expansion::position_at_offset(click_source, caller_solve);
    let expanded =
        expand_c_tactic_source_at(click_source, &sources, position.line, position.column)
            .expect("caller solve should expand");
    let expanded_position = c_tactic_source_position(
        &expanded,
        &sources,
        &crate::surface::claim_labels::claim(
            &expanded,
            &sources,
            "int32 caller(int32 x) {\n    ‸ensures result == x;",
        ),
        0,
    )
    .unwrap();
    // Expansion verifies on fresh kernel tables, so it runs before the
    // session is built: a session's environment names its own tables.
    let (session, _) =
        ProgramVerificationSession::new(click_source, &sources).expect("baseline should verify");

    let verified = session
        .verify_at(&expanded, expanded_position.line, expanded_position.column)
        .expect("session should verify the rewritten caller");
    assert!(
        verified
            .iter()
            .all(|theorem| theorem.function_block.signature().name() == "caller")
    );

    let broken_target = expanded.replacen("close();", "enumerate();", 1);
    session
        .verify_at(
            &broken_target,
            expanded_position.line,
            expanded_position.column,
        )
        .expect_err("the selected function must be rechecked");

    let changed_dependency = expanded.replacen(
        "int32 callee(int32 x) {\n    ensures result == x;",
        "int32 callee(int32 x) {\n    ensures result == x + 1;",
        1,
    );
    let error = session
        .verify_at(
            &changed_dependency,
            expanded_position.line,
            expanded_position.column,
        )
        .expect_err("dependency source changes must invalidate the baseline session");
    assert!(
        error.message().contains("outside the selected proof unit"),
        "{}",
        error.message()
    );

    let shifted = expanded.replacen("int32 caller", "\n\nint32 caller", 1);
    let shifted_position = c_tactic_source_position(
        &shifted,
        &sources,
        &crate::surface::claim_labels::claim(
            &shifted,
            &sources,
            "int32 caller(int32 x) {\n    ‸ensures result == x;",
        ),
        0,
    )
    .unwrap();
    assert_ne!(shifted_position.line, position.line);
    session
        .verify_at(&shifted, shifted_position.line, shifted_position.column)
        .expect("session selection should follow the rewritten claim, not baseline coordinates");
}

/// A session's verified environment names states in the kernel tables it
/// was built under. Any later verification on the same thread starts fresh
/// tables, so the session refuses to reuse its environment afterwards
/// instead of rechecking a rewrite against unrelated state derivations.
/// `click audit` interleaved expansion with session checks this way, and a
/// rewritten `arena_write` proof exhausted a simple tactic's work budget only
/// in the session.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_03")]
fn verification_session_refuses_kernel_tables_replaced_by_another_verification() {
    let c_source = r#"int32 same(int32 x) {
    return x;
}"#;
    let click_source = r#"
verifying "same.c";

theorem one_is_one(x: int32) {
    requires x == 1;

    ensures x == 1 by {
        close();
    }
}

int32 same(int32 x) {
    ensures result == x;
} by {
    step_until(function.exit);
    close();
}
"#;
    let sources = [("same.c", c_source)];
    let position = c_tactic_source_position(
        click_source,
        &sources,
        &crate::surface::claim_labels::claim(click_source, &sources, "step_until(function.exit);"),
        0,
    )
    .unwrap();
    let theorem_offset = click_source.find("close();").unwrap();
    let theorem_position = expansion::position_at_offset(click_source, theorem_offset);
    let (session, _) =
        ProgramVerificationSession::new(click_source, &sources).expect("baseline should verify");
    // A theorem target starts no retained environment; it still checks
    // inside the session's tables instead of replacing them.
    session
        .verify_at(click_source, theorem_position.line, theorem_position.column)
        .expect("the session checks a theorem target");
    session
        .verify_at(click_source, position.line, position.column)
        .expect("the session reuses its own kernel tables");
    verify_c_sources(click_source, &sources).expect("an unrelated verification succeeds");
    let error = session
        .verify_at(click_source, position.line, position.column)
        .expect_err("the session's kernel tables were replaced");
    assert!(
        error.message().contains("kernel state was replaced"),
        "{}",
        error.message()
    );
}

/// Termination evidence is recorded apart from the `ensures` judgment: a
/// `diverges` function still proves its postcondition for the runs that
/// return, and the session reports that it carries no termination evidence.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_03")]
fn verification_session_keeps_partial_and_termination_rules_separate() {
    let good_c = r#"int32 countdown(int32 n) {
    int32 result;
    if (n > 0) {
        result = countdown(n - 1);
        return result;
    }
    return 0;
}"#;
    let partial_c = r#"int32 stuck(int32 n) {
    int32 result;
    if (n > 0) {
        result = stuck(n);
        return result;
    }
    return 0;
}"#;
    let click_source = r#"verifying "countdown.c";
verifying "stuck.c";

int32 countdown(int32 n) {
    decreases n;
    ensures result == 0;
}

int32 stuck(int32 n) diverges {
    ensures result == 0;
}"#;
    let sources = [("countdown.c", good_c), ("stuck.c", partial_c)];
    let (session, _) = ProgramVerificationSession::new(click_source, &sources)
        .expect("both contracts should verify");

    assert!(session.function_termination_is_verified("countdown"));
    assert!(!session.function_termination_is_verified("stuck"));
}

/// Required termination refuses an unranked loop by name and rejects its
/// caller for depending on that loop.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_04")]
fn required_termination_refuses_an_unranked_loop_and_its_caller() {
    let c_source = r#"int32 wait_for_zero(int32 x) {
    while (x != 0) {
    }
    return 1;
}

int32 caller(int32 x) {
    int32 r;
    r = wait_for_zero(x);
    return r;
}"#;
    let wait_contract = r#"int32 wait_for_zero(int32 x) {
    ensures result == 1;
} by {
    loop {
        invariant 0 == 0;
        initialize by close();
        maintain by {
            step();
        }
    }
    step();
    close();
}
"#;
    let caller_contract = r#"int32 caller(int32 x) {
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    close();
}
"#;
    let both = format!("verifying \"wait.c\";\n\n{wait_contract}\n{caller_contract}");
    let sources = [("wait.c", c_source)];

    let error = ProgramVerificationSession::new(&both, &sources)
        .err()
        .expect("an unranked loop is refused");
    assert!(
        error.message().contains(
            "could not certify termination for `wait_for_zero`: loop 0 declares no `decreases` measure"
        ),
        "{}",
        error.message()
    );
}

/// `diverges` is contagious: a caller of a marked function is refused by name
/// until it carries the marker too, and then both verify.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_04")]
fn required_termination_spreads_diverges_to_callers() {
    let c_source = r#"int32 wait_for_zero(int32 x) {
    while (x != 0) {
    }
    return 1;
}

int32 caller(int32 x) {
    int32 r;
    r = wait_for_zero(x);
    return r;
}"#;
    let click_source = r#"verifying "wait.c";

int32 wait_for_zero(int32 x) diverges {
    ensures result == 1;
} by {
    loop diverges {
        invariant 0 == 0;
        initialize by close();
        maintain by {
            step();
        }
    }
    step();
    close();
}

int32 caller(int32 x) {
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    close();
}
"#;
    let sources = [("wait.c", c_source)];
    let error = ProgramVerificationSession::new(click_source, &sources)
        .err()
        .expect("an unmarked caller of a diverging function is refused");
    assert!(
        error.message().contains(
            "could not certify termination for `caller`: callee `wait_for_zero` has no termination evidence: it is declared `diverges`; declare `caller` `diverges` too"
        ),
        "{}",
        error.message()
    );

    let marked = click_source.replace(
        "int32 caller(int32 x) {",
        "int32 caller(int32 x) diverges {",
    );
    let (session, _) = ProgramVerificationSession::new(&marked, &sources)
        .expect("marking the caller admits the divergence");
    assert!(!session.function_termination_is_verified("caller"));
}

/// A straight-line function owes nothing but its callees' evidence, so it
/// verifies with no clause of its own, and its evidence is recorded.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_04")]
fn required_termination_certifies_loop_free_callers_unannotated() {
    let c_source = r#"int32 one() {
    return 1;
}

int32 two() {
    int32 r;
    r = one();
    return r + 1;
}"#;
    let click_source = r#"verifying "two.c";

int32 one() {
    ensures result == 1;
}

int32 two() {
    ensures result == 2;
}
"#;
    let (session, _) = ProgramVerificationSession::new(click_source, &[("two.c", c_source)])
        .expect("a call DAG with no loops terminates by height alone");
    assert!(session.function_termination_is_verified("one"));
    assert!(session.function_termination_is_verified("two"));
}

/// An `extern` contract is trusted to return exactly as its `ensures` is
/// trusted, so a ranked function that calls one has termination evidence.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn an_extern_callee_is_assumed_to_return() {
    let c_source = r#"int32 poll();

int32 drain(int32 n) {
    int32 seen;
    while (n > 0) {
        seen = poll();
        n = n - 1;
    }
    return n;
}"#;
    let click_source = r#"
verifying "drain.c";

extern int32 poll() {
    ensures result >= 0;
}

int32 drain(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    step();
    loop {
        decreases n;
        invariant n >= 0;
        initialize by close();
        maintain by {
            have 0 <= to_integer(n - 1) by {
                deduce(n > 0);
            }
            step();
            step();
            step();
        }
    }
    step();
    close();
}
"#;
    let (session, _) = ProgramVerificationSession::new(click_source, &[("drain.c", c_source)])
        .expect("the ranked loop verifies");
    assert!(session.function_termination_is_verified("drain"));
}

/// `condition_polarity_equivalent` used to answer through
/// `canonical_order_condition(left) == canonical_order_condition(right)`.
/// Only comparisons have a canonical order form, so every pair of
/// non-comparison conditions compared equal through `None == None`, and any
/// such premise counted as available once the context held any other
/// non-comparison condition.
#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_05")]
fn unrelated_non_comparison_conditions_are_not_polarity_equivalent() {
    let overflow = Proposition::condition_is(
        StoredConditionTerm::written_overflow(
            MachineIntegerType::Int32,
            OverflowOperation::Add,
            [
                &OldMachineTerm::var(Variable(1)),
                &OldMachineTerm::constant(1),
            ]
            .map(MachineOperandView::Old),
        ),
        false,
    );
    let constant =
        Proposition::condition_is(crate::kernel::StoredConditionTerm::constant(true), true);
    let equality = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            &OldMachineTerm::var(Variable(2)),
            &OldMachineTerm::constant(7),
        ),
        true,
    );

    for (left, right) in [
        (&overflow, &constant),
        (&constant, &equality),
        (&overflow, &equality),
    ] {
        assert!(
            !condition_polarity_equivalent(left, right),
            "conditions without a canonical order form must not match each other:\n  {left:?}\n  {right:?}"
        );
    }

    // Each is still equivalent to itself, and the canonical order form still
    // relates the two forms of one comparison.
    for condition in [&overflow, &constant, &equality] {
        assert!(condition_polarity_equivalent(condition, condition));
    }
    let less_than = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            &OldMachineTerm::var(Variable(1)),
            &OldMachineTerm::var(Variable(2)),
        ),
        true,
    );
    let greater_equal = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterEqual,
            &OldMachineTerm::var(Variable(1)),
            &OldMachineTerm::var(Variable(2)),
        ),
        false,
    );
    assert!(condition_polarity_equivalent(&less_than, &greater_equal));

    let greater_equal_true = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::GreaterEqual,
            &OldMachineTerm::var(Variable(2)),
            &OldMachineTerm::var(Variable(1)),
        ),
        true,
    );
    let reversed_less_equal = Proposition::condition_is(
        raw_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            &OldMachineTerm::var(Variable(1)),
            &OldMachineTerm::var(Variable(2)),
        ),
        true,
    );
    assert!(condition_polarity_equivalent(
        &greater_equal_true,
        &reversed_less_equal
    ));
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_05")]
fn unfolding_composite_rejects_concretely_overlapping_owned_children() {
    let c_source = r#"
        int32 preserve(int32* data) {
            return 0;
        }
    "#;
    let click_source = r#"
        resource overlapping(data: int32*) {
            owns data[0..2];
            owns data[1..3];
            fact separate(memory(data[0..2]), memory(data[1..3]));
        }

        verifying "preserve.c";

        int32 preserve(int32* data) {
            owns overlapping(data);
            ensures result == 0;
        } by {
            unfold(overlapping(data));
            step_until(function.exit);
            close();
        }
    "#;

    let error = verify_c_sources(click_source, &[("preserve.c", c_source)])
        .expect_err("a composite fact must not authorize overlapping owned children");
    assert!(
        error.message().contains(&format!(
            "`{} (in preserve)` setup failed",
            crate::surface::claim_labels::claim(click_source, &[("preserve.c", c_source)], "by {")
        )) && error
            .message()
            .contains("overlapping owned memory resource facts"),
        "{}",
        error.message()
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_05")]
fn unfolding_composite_accepts_propositionally_equal_arguments() {
    let c_source = r#"
        int32 preserve(int32* left, int32* right) {
            return 0;
        }
    "#;
    let click_source = r#"
        resource cell(data: int32*) {
            owns data[0..1];
        }

        verifying "preserve.c";

        int32 preserve(int32* left, int32* right) {
            requires left == right;
            owns cell(left);
            ensures result == 0;
        } by {
            unfold(cell(right));
            step_until(function.exit);
            fold(cell(left));
            close();
        }
    "#;

    verify_c_sources(click_source, &[("preserve.c", c_source)])
        .expect("unfold should retain its equality-aware resource-consumption fallback");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_05")]
fn incremental_selection_follows_reverse_call_dependencies_and_ignores_comments() {
    let sources = [
        ("leaf.c", "int32 leaf(int32 x) { return x; }"),
        (
            "middle.c",
            "int32 middle(int32 x) { int32 y = leaf(x); return y; }",
        ),
        (
            "top.c",
            "int32 top(int32 x) { int32 y = middle(x); return y; }",
        ),
        ("unrelated.c", "int32 unrelated(int32 x) { return x; }"),
    ];
    let baseline = r#"
verifying "leaf.c";
verifying "middle.c";
verifying "top.c";
verifying "unrelated.c";
int32 leaf(int32 x) { ensures result == x; } by close();
int32 middle(int32 x) { ensures result == x; }
int32 top(int32 x) { ensures result == x; }
int32 unrelated(int32 x) { ensures result == x; }
"#;
    let changed = baseline.replacen("} by close();", "}", 1);
    let selection = c_incremental_selection(&changed, &sources, baseline, &sources).unwrap();
    assert_eq!(selection.selected_functions, ["leaf", "middle", "top"]);
    assert_eq!(selection.reused_functions, ["unrelated"]);
    assert!(!selection.full_rebuild);
    let incremental =
        verify_c_sources_functions(&changed, &sources, selection.selected_functions.clone());
    let clean = verify_c_sources(&changed, &sources);
    assert!(clean.is_ok(), "clean verification failed: {clean:?}");
    assert_eq!(incremental.is_ok(), clean.is_ok(), "{incremental:?}");

    let commented_sources = [
        (
            "leaf.c",
            "// formatting-only edit\nint32 leaf(int32 x) { return x; }",
        ),
        sources[1],
        sources[2],
        sources[3],
    ];
    let unchanged =
        c_incremental_selection(baseline, &commented_sources, baseline, &sources).unwrap();
    assert!(unchanged.selected_functions.is_empty(), "{unchanged:?}");
    assert_eq!(unchanged.reused_functions.len(), 4);
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_06")]
fn incremental_selection_rebuilds_all_functions_for_shared_logic_changes() {
    let sources = [
        ("first.c", "int32 first(int32 x) { return x; }"),
        ("second.c", "int32 second(int32 x) { return x; }"),
    ];
    let baseline = r#"
verifying "first.c";
verifying "second.c";
predicate allowed(x: int32) { x == x }
int32 first(int32 x) { ensures result == x; } by close();
int32 second(int32 x) { ensures result == x; } by close();
"#;
    let changed = baseline.replace("x == x", "x == 0");
    let selection = c_incremental_selection(&changed, &sources, baseline, &sources).unwrap();
    assert!(selection.full_rebuild);
    assert_eq!(selection.selected_functions, ["first", "second"]);
    assert!(selection.reused_functions.is_empty());
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_06")]
fn incremental_selection_rebuilds_all_functions_for_named_contract_changes() {
    // A function block that names a shared `contract` is byte-identical when
    // only the contract's clauses change, so nothing pulls it back in through
    // the call graph. Weakening the contract must still force a rebuild.
    let sources = [
        (
            "compare.c",
            "int32 compare(int32 left, int32 right) { return left - right; }",
        ),
        (
            "apply.c",
            "int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) { int32 result; result = callback(left, right); return result; }",
        ),
    ];
    let baseline = r#"
verifying "compare.c";
verifying "apply.c";
contract int32 Comparator(int32 left, int32 right) {
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}
int32 compare(int32 left, int32 right) {
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}
int32 apply(int32 (*callback)(int32, int32), int32 left, int32 right) {
    requires Comparator(callback);
    requires 0 <= right;
    requires right <= left;
    ensures result == left - right;
}
"#;
    let changed = baseline.replace("ensures result == left - right;", "ensures result >= 0;");
    let selection = c_incremental_selection(&changed, &sources, baseline, &sources).unwrap();
    assert!(selection.full_rebuild, "{selection:?}");
    assert_eq!(selection.selected_functions, ["apply", "compare"]);
    assert!(selection.reused_functions.is_empty(), "{selection:?}");
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_06")]
fn incremental_selection_rebuilds_all_functions_for_algebraic_type_changes() {
    let sources = [("first.c", "int32 first(int32 x) { return x; }")];
    let baseline = r#"
verifying "first.c";
spec enum Flag { Off, On }
int32 first(int32 x) { ensures result == x; } by close();
"#;
    let changed = baseline.replace("Off, On", "Off, On, Unset");
    let selection = c_incremental_selection(&changed, &sources, baseline, &sources).unwrap();
    assert!(selection.full_rebuild, "{selection:?}");
    assert_eq!(selection.selected_functions, ["first"]);
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_06")]
fn incremental_selection_rechecks_functions_when_an_imported_header_changes() {
    let baseline_sources = [
        ("m.c", "#include \"cap.h\"\nint32 read_cap() { return 0; }"),
        ("other.c", "int32 unrelated() { return 0; }"),
        ("cap.h", "// baseline header contents"),
    ];
    let current_sources = [
        baseline_sources[0],
        baseline_sources[1],
        ("cap.h", "// edited header contents"),
    ];
    let click_source = r#"
verifying "m.c";
verifying "other.c";
int32 read_cap() { ensures result == 0; } by close();
int32 unrelated() { ensures result == 0; } by close();
"#;

    let selection = c_incremental_selection(
        click_source,
        &current_sources,
        click_source,
        &baseline_sources,
    )
    .expect("incremental selection should accept local headers");
    assert_eq!(selection.selected_functions, ["read_cap"]);
    assert_eq!(selection.reused_functions, ["unrelated"]);
    assert!(!selection.full_rebuild);
    assert!(
        selection
            .reasons
            .iter()
            .any(|reason| reason.contains("cap.h")),
        "{selection:?}"
    );
}

/// The perpetual-service example used to verify or fail depending on ambient
/// machine load: `fold(service(owner))` decided its body's separation fact
/// through an open-ended kernel search whose budget truncation was reported
/// as a missing fact. The bounded matchers now decide the rewriteed body
/// facts deterministically, so repeated verification must stay green under
/// the deterministic work budgets this test suite runs with.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn perpetual_service_example_verifies_stably_across_repeated_runs() {
    let project =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/perpetual-service");
    let mut click_paths = std::fs::read_dir(&project)
        .expect("the perpetual-service example project should exist")
        .map(|entry| {
            entry
                .expect("example directory entries should be readable")
                .path()
        })
        .filter(|path| {
            path.extension()
                .is_some_and(|extension| extension == "click")
        })
        .collect::<Vec<_>>();
    click_paths.sort();
    assert!(
        !click_paths.is_empty(),
        "expected a .click sidecar in {}",
        project.display()
    );
    for click_path in &click_paths {
        let click_source =
            std::fs::read_to_string(click_path).expect("the example sidecar should be readable");
        let c_sources = crate::cli::read_verifying_sources(click_path, &click_source)
            .expect("the example C sources should resolve");
        let sources = crate::cli::source_refs(&c_sources);
        let (verified, _events) =
            crate::instrumentation::collect(|| verify_c_sources(&click_source, &sources));
        verified.unwrap_or_else(|error| {
            panic!("`{}` failed: {}", click_path.display(), error.message())
        });
        // The flaky fold lives in `service_step`; repeat its verification to
        // pin cross-run determinism of the shared caches and interners.
        for round in 0..4 {
            verify_c_sources_functions(&click_source, &sources, ["service_step".to_string()])
                .unwrap_or_else(|error| {
                    panic!(
                        "repeat round {round}: `{}` failed: {}",
                        click_path.display(),
                        error.message()
                    )
                });
        }
    }
}

/// Whatever a reduced budget truncates inside `service_step`, the failure
/// must present itself as budget exhaustion. The perpetual-service fold used
/// to let a truncated kernel derivation surface as "missing pure fact" while
/// the available-fact list printed the very fact it claimed was missing.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn truncated_service_step_reports_the_budget_not_a_missing_fact() {
    let project =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/perpetual-service");
    let click_path = project.join("perpetual_service.click");
    let click_source =
        std::fs::read_to_string(&click_path).expect("the example sidecar should be readable");
    let c_sources = crate::cli::read_verifying_sources(&click_path, &click_source)
        .expect("the example C sources should resolve");
    let sources = crate::cli::source_refs(&c_sources);
    for simple_budget in [10_000, 40_000, 80_000, 160_000, 320_000] {
        let limits = crate::instrumentation::TacticWorkLimits {
            simple: simple_budget,
            ..Default::default()
        };
        let result = crate::instrumentation::with_tactic_work_limits(limits, || {
            verify_c_sources_functions(&click_source, &sources, ["service_step".to_string()])
        });
        let Err(error) = result else {
            continue;
        };
        let message = error.message();
        assert!(
            message.contains("budget"),
            "a truncated run must report its budget, not a semantic failure \
             (simple budget {simple_budget}): {message}"
        );
    }
}

/// Standing regression for the creation-time invariant of
/// `docs/internals/canonicalization.md`: every condition fact entering a
/// `PureFactContext` is already canonical (memory loads are content-addressed
/// load variables). The audit counts violations at fact creation while an
/// example project verifies — symbolic execution, contract and spec lowering,
/// resource projection, and call application all create terms there — and
/// requires zero. One test per project keeps each under the per-test budget.
fn example_project_creates_only_canonical_terms(project: &str, sidecar: &str) {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = manifest.join("examples").join(project).join(sidecar);
    let click_source = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("failed to read `{}`: {error}", path.display()));
    let sources = crate::cli::read_verifying_sources(&path, &click_source)
        .unwrap_or_else(|error| panic!("failed to load `{}`: {error}", path.display()));
    let c_sources = crate::cli::source_refs(&sources);
    let (verified, violations) = crate::kernel::count_canonical_at_creation_violations(|| {
        verify_c_sources(&click_source, &c_sources)
    });
    verified.unwrap_or_else(|error| panic!("`{}` failed: {error:?}", path.display()));
    assert_eq!(
        violations,
        0,
        "`{}` created {violations} non-canonical condition fact(s); each rewrite kind \
         and creator is reported on stderr above",
        path.display()
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn owned_split_buffer_carried_load_facts_stay_on_direct_proof_path() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let path = manifest
        .join("examples")
        .join("owned-split-buffer")
        .join("owned_split_buffer.click");
    let click_source = std::fs::read_to_string(&path)
        .unwrap_or_else(|error| panic!("failed to read `{}`: {error}", path.display()));
    let sources = crate::cli::read_verifying_sources(&path, &click_source)
        .unwrap_or_else(|error| panic!("failed to load `{}`: {error}", path.display()));
    let c_sources = crate::cli::source_refs(&sources);
    let verified = verify_c_sources(&click_source, &c_sources);
    verified.unwrap_or_else(|error| panic!("`{}` failed: {error:?}", path.display()));
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn borrowed_slice_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms("borrowed-slice", "borrowed_slice.click");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5s in the parallel gate"]
fn input_cursor_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms("input-cursor", "input_cursor.click");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn linked_list_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms("linked-list", "linked_list.click");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 4s in the parallel gate"]
fn owned_segmented_buffer_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms(
        "owned-segmented-buffer",
        "owned_segmented_buffer.click",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 7s in the parallel gate"]
fn owned_string_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms("owned-string", "owned_string.click");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn recursive_zero_list_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms(
        "recursive-zero-list",
        "recursive_zero_list.click",
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn vector_push_creates_only_canonical_terms() {
    example_project_creates_only_canonical_terms("vector-push", "vector_push.click");
}

/// Verifying a project is a pure function of its sources: two projects
/// back to back on one thread get the verdicts they get alone. Before
/// `VerificationSession`, `borrowed-slice` then `linked-list` failed the
/// second — the content-deduplicated memory arena handed the second
/// project the first one's DAG derivation for a same-content call-havoc
/// state, and the load registry its origins.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 13s in the parallel gate"]
fn verifications_on_one_thread_are_independent() {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for (project, sidecar) in [
        ("borrowed-slice", "borrowed_slice.click"),
        ("linked-list", "linked_list.click"),
        ("input-cursor", "input_cursor.click"),
        ("borrowed-slice", "borrowed_slice.click"),
    ] {
        let path = manifest.join("examples").join(project).join(sidecar);
        let click_source = std::fs::read_to_string(&path).unwrap();
        let sources = crate::cli::read_verifying_sources(&path, &click_source).unwrap();
        verify_c_sources(&click_source, &crate::cli::source_refs(&sources))
            .unwrap_or_else(|error| panic!("`{project}` failed: {error:?}"));
    }
}

/// `earlier` unrelated functions with pointer parameters, then `combine`,
/// which copies a field between two struct pointers. Returns the sidecar and the C
/// source.
fn earlier_units_then_combine(earlier: usize, reverse: bool) -> (String, String) {
    let mut c_source = String::from(
        "struct arena { int32* occupied; int32 capacity; };\nstruct region { struct arena* arena; int32 start; int32 end; };\n",
    );
    let mut click_source = String::from("verifying \"pipe.c\";\n");
    for index in (0..earlier).map(|index| if reverse { earlier - 1 - index } else { index }) {
        c_source.push_str(&format!(
            "void mark_{index}(struct region* r, int32* cells) {{ cells[0] = {index}; }}\n"
        ));
        click_source.push_str(&format!(
            "void mark_{index}(struct region* r, int32* cells) {{ owns cells[0..1]; ensures cells[0] == {index}; }}\n"
        ));
    }
    c_source.push_str(
        "int32 combine(struct arena* arena, struct region* first, struct region* combined) {\n\
         combined->start = first->start; combined->end = first->end;\n\
         combined->arena = arena; return combined->end - combined->start; }\n",
    );
    click_source.push_str(
        "int32 combine(struct arena* arena, struct region* first, struct region* combined) {
    owns first->arena; owns first->start; owns first->end;
    owns combined->arena; owns combined->start; owns combined->end;
    requires first->arena == arena;
    requires 0 <= first->start; requires first->start <= first->end; requires first->end <= 1000;
    ensures combined->arena == arena;
    ensures result == combined->end - combined->start;
} by {
    step(); step(); step();
    have combined->arena == arena;
    have combined->start == first->start;
    have combined->end == first->end;
    step_until(function.exit);
    close();
}
",
    );
    (click_source, c_source)
}

/// Verifies `earlier_units_then_combine(earlier)` on a fresh thread, the
/// whole file or only `combine`, and returns the names `combine`'s inputs
/// received and the work of each of its tactics. A fresh thread starts
/// with no input names, as a `click verify` process does.
pub(super) fn combine_names_and_work(
    earlier: usize,
    selected: bool,
) -> (Vec<(usize, crate::kernel::Variable)>, Vec<(String, usize)>) {
    combine_names_and_work_in_order(earlier, selected, false)
}

pub(super) fn combine_names_and_work_in_order(
    earlier: usize,
    selected: bool,
    reverse: bool,
) -> (Vec<(usize, crate::kernel::Variable)>, Vec<(String, usize)>) {
    let (click_source, c_source) = earlier_units_then_combine(earlier, reverse);
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let sources = [("pipe.c", c_source.as_str())];
            let combine_claim =
                crate::surface::claim_labels::claim(&click_source, &sources, "} ‸by {");
            let (result, samples) = crate::instrumentation::collect_tactic_work(|| {
                if selected {
                    verify_c_sources_functions(&click_source, &sources, ["combine".to_string()])
                } else {
                    verify_c_sources(&click_source, &sources)
                }
            });
            result.unwrap_or_else(|error| {
                panic!("{earlier} earlier units, selected {selected}: {error:?}")
            });
            let work = samples
                .into_iter()
                .filter(|sample| sample.tactic.claim == combine_claim)
                .map(|sample| {
                    (
                        format!(
                            "{} {} {}",
                            sample.tactic.tactic_index,
                            sample.tactic.tactic_name,
                            sample.tactic.class
                        ),
                        sample.work,
                    )
                })
                .collect();
            (
                crate::surface::lowering::input_identities_of("combine"),
                work,
            )
        })
        .unwrap()
        .join()
        .unwrap()
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_07")]
fn execute_until_assignment_checks_real_stores_and_rejects_bad_frontiers() {
    let source = "int32 f() {int32 x;int32 other;other=9;x=3;other=8;x=4;return x;}";
    let proof = r#"verifying "assignment.c";
int32 f() {ensures result==4;} by {
    step_until(assignment(x, 0).entry); step();
    have x==3 by {close();}
    step_until(assignment(x, 1).entry);
    have x==3 by {close();}
    step(); have x==4 by {close();}
    step_until(function.exit); close();
}"#;
    verify_c_sources(proof, &[("assignment.c", source)]).unwrap();
    for (from, to, diagnostic) in [
        (
            "assignment(x, 0)",
            "assignment(absent, 0)",
            "cannot resolve assignment(absent, 0)",
        ),
        (
            "assignment(x, 1)",
            "assignment(x, 2)",
            "cannot resolve assignment(x, 2)",
        ),
        ("assignment(x, 1)", "assignment(x, 0)", "backward"),
        ("have x==3", "have x==4", "x"),
    ] {
        let error =
            verify_c_sources(&proof.replace(from, to), &[("assignment.c", source)]).unwrap_err();
        assert!(error.message().contains(diagnostic), "{error:?}");
    }
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_07")]
fn execute_until_assignment_stops_before_call_results_and_respects_paths() {
    let source = "int32 id(int32 n) {return n;} int32 f() {int32 x; int32 other; x=id(3); other=8; x=id(4); return x;}";
    let proof = r#"verifying "assignment.c";
int32 id(int32 n) {ensures result==n; }
int32 f() {ensures result==4;} by {
    step_until(assignment(x, 0).entry); step(); have x==3 by {close();}
    step_until(assignment(x, 1).entry); have x==3 by {close();}
    step(); step_until(function.exit); close();
}"#;
    verify_c_sources(proof, &[("assignment.c", source)]).unwrap();
    let exited = proof.replace(
        "step(); step_until(function.exit); close();",
        "step(); step_until(function.exit); step_until(assignment(x, 1).entry); close();",
    );
    let error = verify_c_sources(&exited, &[("assignment.c", source)]).unwrap_err();
    assert!(error.message().contains("assignment(x, 1)"), "{error:?}");
    assert!(error.message().contains("function exit"), "{error:?}");
    for source in [
        "int32 f(int32 n) {int32 x; if(n==0) {x=1;} else {x=2;} return x;}",
        "int32 f(int32 n) {int32 x; if(0==1) {x=1;} else {x=2;} return x;}",
    ] {
        let proof = r#"verifying "assignment.c";
int32 f(int32 n) {ensures result==1; } by {step_until(assignment(x, 0).entry); step(); step_until(function.exit); close();}"#;
        assert!(verify_c_sources(proof, &[("assignment.c", source)]).is_err());
    }
    let retained_states = proof.replace("have x==3", "have at(assignment(x, 0).entry, x==3)");
    assert!(verify_c_sources(&retained_states, &[("assignment.c", source)]).is_err());
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_07")]
fn execute_until_read_checks_access_and_retains_real_loaded_bounds() {
    let source =
        "int32 f(const uint8* p) {int32 x;int32 other;other=1;x=(int32)*p;other=2;return x;}";
    let proof = r#"verifying "read.c";
int32 f(const uint8* p) {views p[0..1]; ensures 0<=result and result<=255;} by {
    step_until(read(0).entry); step(); have 0<=x and x<=255 by {close();} step_until(function.exit); close();
}"#;
    verify_c_sources(proof, &[("read.c", source)]).unwrap();
    for (from, to) in [
        ("views p[0..1];", ""),
        ("read(0)", "read(1)"),
        ("have 0<=x and x<=255", "have x==256"),
    ] {
        assert!(verify_c_sources(&proof.replace(from, to), &[("read.c", source)]).is_err());
    }
    let backwards = proof.replace("step(); have", "step(); step_until(read(0).entry); have");
    assert!(
        verify_c_sources(&backwards, &[("read.c", source)])
            .unwrap_err()
            .message()
            .contains("backward")
    );
}

#[test]
#[cfg_attr(feature = "fast-gate", ignore = "covered by project_batch_07")]
fn step_result_binding_names_checked_values_and_survives_overwrite() {
    let source = "int32 f(const uint8* p) {uint8 x; x=*p; x=(uint8)0; return (int32)x;}";
    let proof = r#"verifying "read.c";
int32 f(const uint8* p) {views p[0..1]; ensures result==0;} by {
    step_until(read(0).entry);
    let { result: value } = step();
    let loaded = statement(1).exit;
    have 0<=value as int32 and 255>=value as int32 by {close();}
    have value==load<uint8>(p) by {close();}
    step();
    have x==0 by {close();}
    have value==at(loaded, x) by {close();}
    have 0<=value as int32 and 255>=value as int32 by {close();}
    step_until(function.exit); close();
}"#;
    verify_c_sources(proof, &[("read.c", source)]).unwrap();
    for invalid in [
        proof.replace("views p[0..1];", ""),
        proof.replace("255>=value as int32", "256==value as int32"),
        proof.replace("value==at(loaded, x)", "value==x"),
        proof.replace(
            "let { result: value } = step();",
            "let { result: x } = step();",
        ),
        proof.replace(
            "let { result: value } = step();",
            "let { result: value } = step(); let { result: value } = step();",
        ),
        proof.replace(
            "step_until(read(0).entry);",
            "step_until(read(0).entry); step(); step();",
        ),
    ] {
        assert!(verify_c_sources(&invalid, &[("read.c", source)]).is_err());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/surface/tests/project_tests.rs");
}

#[cfg(feature = "fast-gate")]
test_batches! {
    file: "project_tests.rs",
    marker: "project_batch_",
    project_batch_00: [
        c_constant_spellings_preserve_enumerators_and_functions,
        c_constant_spellings_do_not_prove_a_false_parameter_contract,
        c_constant_spellings_keep_actual_macro_expansion_authoritative,
    ],
    project_batch_01: [
        location_verification_skips_unrelated_function_proofs,
        location_verification_assumes_unselected_callee_contracts,
        location_verification_of_a_refinement_finds_a_translation_unit_local_function,
        a_translation_unit_local_target_keeps_its_file,
        external_dependency_report_is_transitive_and_per_function,
    ],
    project_batch_02: [
        location_verification_does_not_inspect_an_unselected_abstract_callee_body,
        tactic_expansion_selects_only_the_containing_function_before_later_calls,
        tactic_expansion_includes_a_call_at_the_execute_until_endpoint,
        retained_session_checks_leave_no_kernel_state_behind,
    ],
    project_batch_03: [
        verification_session_erases_exceptional_proofs_but_preserves_contracts,
        verification_session_reuses_certified_dependencies_and_rechecks_target,
        verification_session_refuses_kernel_tables_replaced_by_another_verification,
        verification_session_keeps_partial_and_termination_rules_separate,
    ],
    project_batch_04: [
        required_termination_refuses_an_unranked_loop_and_its_caller,
        required_termination_spreads_diverges_to_callers,
        required_termination_certifies_loop_free_callers_unannotated,
    ],
    project_batch_05: [
        unrelated_non_comparison_conditions_are_not_polarity_equivalent,
        unfolding_composite_rejects_concretely_overlapping_owned_children,
        unfolding_composite_accepts_propositionally_equal_arguments,
        incremental_selection_follows_reverse_call_dependencies_and_ignores_comments,
    ],
    project_batch_06: [
        incremental_selection_rebuilds_all_functions_for_shared_logic_changes,
        incremental_selection_rebuilds_all_functions_for_named_contract_changes,
        incremental_selection_rebuilds_all_functions_for_algebraic_type_changes,
        incremental_selection_rechecks_functions_when_an_imported_header_changes,
    ],
    project_batch_07: [
        execute_until_assignment_checks_real_stores_and_rejects_bad_frontiers,
        execute_until_assignment_stops_before_call_results_and_respects_paths,
        execute_until_read_checks_access_and_retains_real_loaded_bounds,
        step_result_binding_names_checked_values_and_survives_overwrite,
    ],
}

/// A verification session numbers only the points of what it verifies,
/// whichever entry point reached it. Resolving a source validates its
/// definitions, and validating a resource whose facts read memory probes
/// obligations, which numbers points; the source entry resolved inside the
/// verification session and the project entry before it, so the two
/// numbered the same proof differently, and a refusal whose goal nests by
/// that numbering read differently in the gate than on the command line.
#[test]
fn source_and_project_entry_points_number_one_verification_alike() {
    let c = "struct node { struct node *left; struct node *right; int32 augmented; };\n\
             void set(struct node *n) { n->augmented = 1; }\n";
    let click = r#"resource shape(node: struct node*) {
    if node != 0 {
        owns node->left;
        owns node->right;
        owns shape(node->left);
        owns shape(node->right);
        fact defined(node->left);
        fact defined(node->right);
    }
}

verifying "set.c";

void set(struct node* n) {
    requires n != 0;
    views shape(n);
    owns n->augmented;
    ensures n->augmented == 2;
}
"#;
    let sources = [("set.c", c)];
    let from_source = verify_c_sources(click, &sources)
        .expect_err("the stored value is not the promised one")
        .report();
    let source_points = crate::kernel::program_point_sequence_count();
    let project = ClickProject::new(
        "set.click",
        [ClickModuleSource::new("set.click", click, [])],
    );
    let (_, verified) =
        verify_project_with_summary(&project, &ProgramInputs::Bundle(sources.to_vec()))
            .unwrap_or_else(|error| panic!("{}", error.report()));
    let from_project = verified
        .expect_err("the stored value is not the promised one")
        .report();
    let project_points = crate::kernel::program_point_sequence_count();
    assert_eq!(source_points, project_points);
    // The project entry names the module its positions are in.
    assert_eq!(from_source, from_project.replace("set.click:", ""));
}
