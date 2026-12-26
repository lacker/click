use super::*;

#[test]
fn nested_type_uses_select_only_their_resource_block() {
    for count in [16, 64, 256] {
        let mut source = String::new();
        for index in 0..count {
            source.push_str(&format!(
                "resource slot{index}<A>(p: *const A) {{ views *p; }} \
                 owns slot{index}<Option<Box<T>>>(p); "
            ));
        }
        let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
        let length = tokens.len();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            expand_generic_resources(
                tokens,
                positions,
                BTreeSet::new(),
                Frontend::Rust(&BTreeSet::new()),
                &BTreeMap::new(),
            )
        });
        let (tokens, _, _, _) = result.unwrap();
        let instances = tokens.windows(4).filter(|w|
            matches!(w, [Token::Ident(name), Token::LessThan, Token::Ident(t), Token::GreaterThan]
                if name.ends_with("<Option<Box<T>>>") && t == "T")
        ).count();
        assert_eq!(instances, count);
        assert!(
            (length..=4 * length).contains(&work),
            "{work} for {length} tokens"
        );
    }
}

/// Repeated uses share one instance. Each additional wrapper contributes
/// its own abstract and concrete applications and unrelated declarations
/// contribute no instances of the selected family.
#[test]
fn click_resource_instances_grow_with_written_uses() {
    use std::fmt::Write;
    for count in [16, 64, 256] {
        let mut source = String::from("abstract resource item<T>();");
        for index in 0..count {
            write!(
                source,
                "resource layer{index}<A>() {{ owns item<Option<A>>(); }}
                 abstract resource other{index}<B>();
                 contract void Use{index}() {{ owns layer{index}<Option<Integer>>(); }}"
            )
            .unwrap();
        }
        for bad in [false, true] {
            if bad {
                source.push_str("contract void Miss() { owns item<Missing>(); }");
            }
            let mut parser = Parser::new(&source).unwrap();
            let length = parser.tokens.len();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                parser.expand_click_resources()
            });
            assert!(
                (length / 2..=8 * length).contains(&work),
                "n={count}, work={work}"
            );
            if bad {
                assert!(result.unwrap_err().message().contains("Missing"));
            } else {
                result.unwrap();
                let definitions = parser
                    .tokens
                    .windows(2)
                    .filter(|w| {
                        matches!(w,
                            [Token::Ident(keyword), Token::Ident(name)]
                            if keyword == "resource" && name == "item<Option<Option<Integer>>>"
                        )
                    })
                    .count();
                assert_eq!(definitions, 1);
            }
        }
    }
}

/// The C sidecar goes through the ordinary item parser, including symbolic
/// layout operands. A second spelling of int32 must reuse its instance.
#[test]
fn c_resource_layouts_scale_with_declarations_and_uses() {
    use std::fmt::Write;
    for count in [16, 64, 256] {
        let mut source = String::from(
            "verifying \"slots.c\"; resource block<T: Copy>(p: T*) {
                owns allocation(p, sizeof(T)); owns *p;
                fact sizeof(T) >= alignof(T);
            }",
        );
        for i in 0..count {
            write!(
                source,
                "abstract resource unused{i}<T>(p: T*);
                 contract void Use{i}(int32* p, int32* q) {{
                    owns block<int>(p); views block<int32>(q);
                 }}"
            )
            .unwrap();
        }
        let mut parser = Parser::new(&source).unwrap();
        let length = parser.tokens.len();
        let (file, work) = crate::instrumentation::measure_deterministic_work(|| {
            parser.parse_file_items(&[]).unwrap()
        });
        assert_eq!(file.resource_definitions().len(), count + 2);
        assert!(
            (length..=64 * length).contains(&work),
            "n={count}, work={work}"
        );
    }
}

#[test]
fn resource_bounds_scale_with_written_edges_including_a_missing_bound() {
    use std::fmt::Write;
    for count in [16, 64, 256] {
        let mut source = String::from("abstract resource leaf<T: TrivialDrop>();");
        for i in 0..count {
            write!(
                source,
                "resource holder{i}<T: Copy>() {{ owns leaf<T>(); }}
                contract void Use{i}() {{ owns holder{i}<uint32>(); }}"
            )
            .unwrap();
        }
        for missing in [false, true] {
            if missing {
                source.push_str("resource bad<T>() { owns leaf<T>(); }");
            }
            let mut parser = Parser::new(&source).unwrap();
            let length = parser.tokens.len();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                parser.expand_click_resources()
            });
            assert!(
                (length / 2..=8 * length).contains(&work),
                "n={count}, work={work}"
            );
            if missing {
                assert!(result.unwrap_err().message().contains("T: TrivialDrop"));
            } else {
                result.unwrap();
            }
        }
    }
}

#[test]
fn callback_specializations_follow_distinct_abis() {
    use std::fmt::Write;
    for count in [16, 64, 256] {
        let mut source = String::from("contract T Swap<T: Copy>(T* p, T x) { owns *p; }");
        for i in 0..count {
            write!(
                source,
                "contract void Other{i}() {{}} requires Swap<int>(f); requires Swap<int32>(g);"
            )
            .unwrap();
        }
        source.push_str("step(Swap<uint32>);");
        let mut parser = Parser::new(&source).unwrap();
        let length = parser.tokens.len();
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| parser.expand_click_resources());
        result.unwrap();
        assert!(
            (length / 2..=8 * length).contains(&work),
            "n={count}, work={work}"
        );
        let definitions = parser
            .tokens
            .windows(3)
            .filter(|w| {
                matches!(w, [Token::Ident(k), Token::Ident(_), Token::Ident(name)]
                if k == "contract" && name.starts_with("Swap<"))
            })
            .count();
        assert_eq!(definitions, 2);
    }
}
