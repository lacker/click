// Scaling tests of tactic-budget attribution in src/surface/proof/driver/execution.rs.
use crate::instrumentation::VerificationEvent;

/// A `maintain` body whose `match` has `constructors` arms, all continuing.
fn maintenance_match_source(constructors: usize) -> String {
    let names = (0..constructors)
        .map(|index| format!("C{index}"))
        .collect::<Vec<_>>()
        .join(", ");
    let arms = (0..constructors)
        .map(|index| format!("                Choice::C{index} => {{}},\n"))
        .collect::<String>();
    format!(
        "verifying \"count.c\";\n\
         spec enum Choice {{ {names} }}\n\
         resource choice(p: int32*) {{\n    field model: Choice;\n    owns p[0..1];\n}}\n\
         int32 count_down(int32 n, int32* p) {{\n    requires n >= 0;\n    owns c: choice(p);\n    ensures result == 0;\n}} by {{\n\
         \x20   loop {{\n        owns c: choice(p);\n        invariant n >= 0;\n        decreases n;\n        maintain by {{\n\
         \x20           match c.model ensuring {{ fact n > 0; }} {{\n{arms}            }}\n\
         \x20           have n > 0 by close();\n            step();\n        }}\n    }}\n    step();\n    close();\n}}\n"
    )
}

/// A written `match` in a loop body is a control tactic of its own: its case
/// partition charges its budget, not the enclosing `loop`'s. Before the match
/// was scoped, the loop's charge grew with the match's arm count (7,253,
/// 10,442 and 16,783 units at 3, 12 and 30 arms) while no `match` was timed.
#[test]
fn a_loop_body_match_charges_its_own_budget_not_the_loops() {
    const C: &str = "int count_down(int n, int *p) {\n    while (n > 0) {\n        n--;\n    }\n    return n;\n}\n";
    let mut loop_work = Vec::new();
    let mut match_work = Vec::new();
    for constructors in [3, 12, 30] {
        let click = maintenance_match_source(constructors);
        let (result, events) = crate::instrumentation::collect(|| {
            crate::surface::verify_c_sources(&click, &[("count.c", C)])
        });
        result.unwrap_or_else(|error| panic!("{constructors} arms: {}", error.report()));
        let finished = |name: &str| {
            events
                .iter()
                .filter_map(|event| match event {
                    VerificationEvent::TacticFinished { tactic, work, .. }
                        if tactic.tactic_name == name =>
                    {
                        Some((tactic.class.clone(), *work))
                    }
                    _ => None,
                })
                .max_by_key(|(_, work)| *work)
                .unwrap_or_else(|| panic!("{constructors} arms: no `{name}` tactic finished"))
        };
        let (match_class, matched) = finished("match");
        assert_eq!(
            match_class, "control",
            "a written `match` is a control tactic"
        );
        loop_work.push(finished("loop").1);
        match_work.push(matched);
    }
    assert!(
        loop_work.iter().all(|work| *work == loop_work[0]),
        "the loop's own charge grew with its body's match arms: {loop_work:?}"
    );
    assert!(
        match_work[0] < match_work[1] && match_work[1] < match_work[2],
        "the match's partition work is charged to the match: {match_work:?}"
    );
}

/// A terminal `if` in `maintain` whose arms reach separate loop boundaries
/// (back-edge vs `break`) must run each arm once rather than speculatively
/// running both arms for a join, declining at the boundary, and re-running
/// them in the terminal preservation driver.
#[test]
fn a_terminal_maintenance_if_runs_each_arm_once() {
    const C: &str = "int count_down(int n) {\n    while (1) {\n        if (n > 0) {\n            n--;\n        } else {\n            break;\n        }\n    }\n    return n;\n}\n";
    let click = "\
verifying \"count.c\";
int32 count_down(int32 n) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            if n > 0 {
                let then_entry = loop(0).head;
                branch {
                    true => {
                        step();
                    }
                    false => {
                        close();
                    }
                }
            } else {
                let else_entry = loop(0).head;
                branch {
                    true => {
                        close();
                    }
                    false => {
                        step();
                    }
                }
            }
        }
    }
    step();
    close();
}
";
    let (result, events) = crate::instrumentation::collect(|| {
        crate::surface::verify_c_sources(click, &[("count.c", C)])
    });
    result.unwrap_or_else(|error| panic!("terminal maintenance if failed: {}", error.report()));
    let alias_count = events
        .iter()
        .filter(|event| {
            matches!(
                event,
                VerificationEvent::TacticFinished { tactic, .. } if tactic.tactic_name == "let"
            )
        })
        .count();
    assert_eq!(
        alias_count, 2,
        "expected each terminal `if` arm to execute its point binding exactly once, got {alias_count}"
    );
}
