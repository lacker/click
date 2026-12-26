//! Resolve a body's resource applications at the enclosing instance.
use super::*;

pub(super) fn leaf(tokens: &[Token], at: usize) -> Option<&String> {
    match &tokens[at] {
        Token::Ident(word)
            if !matches!(
                tokens.get(at + 1),
                Some(Token::ColonColon | Token::LessThan)
            ) && (at == 0 || tokens[at - 1] != Token::ColonColon) =>
        {
            Some(word)
        }
        _ => None,
    }
}

/// Ranges in the frontend's canonical spelling. Substitution is simultaneous,
/// so an argument that itself mentions a formal is never substituted twice.
pub(super) struct Argument<'a> {
    text: &'a str,
    slots: Vec<(std::ops::Range<usize>, usize)>,
}

impl Argument<'_> {
    fn plain(&self) -> bool {
        self.slots
            .first()
            .is_some_and(|(range, _)| *range == (0..self.text.len()))
    }

    pub(super) fn apply(
        &self,
        actual: &[String],
        rust: bool,
        position: &SourcePosition,
    ) -> Result<String, ClickError> {
        if self.slots.is_empty() {
            return Ok(self.text.to_owned());
        }
        if self.plain() {
            return Ok(actual[self.slots[0].1].clone());
        }
        // A finite chain of Pair<T, T> can still double at every step.
        const MAX_BYTES: usize = 64 * 1024;
        let bytes = self
            .slots
            .iter()
            .fold(self.text.len(), |len, (range, slot)| {
                (len - range.len()).saturating_add(actual[*slot].len())
            });
        if bytes > MAX_BYTES {
            return Err(error_at(
                position,
                format!("composed resource argument exceeds {MAX_BYTES} bytes"),
            ));
        }
        let mut result = String::with_capacity(bytes);
        let mut start = 0;
        for (range, slot) in &self.slots {
            result.push_str(&self.text[start..range.start]);
            result.push_str(&actual[*slot]);
            start = range.end;
        }
        result.push_str(&self.text[start..]);
        let (tokens, positions) = tokenizer::tokenize(&result, None)?;
        crate::instrumentation::record_deterministic_work(tokens.len());
        let mut depth = 0usize;
        for token in &tokens {
            match token {
                Token::LessThan | Token::LParen => depth += 1,
                Token::GreaterThan | Token::RParen => depth = depth.saturating_sub(1),
                Token::ShiftRight => depth = depth.saturating_sub(2),
                _ => {}
            }
            if depth > ALGEBRAIC_TYPE_NESTING_LIMIT {
                return Err(error_at(
                    position,
                    "composed resource argument exceeds the type nesting limit",
                ));
            }
        }
        if rust {
            // Rust normalizes some scalars differently inside a constructor.
            let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
            let ty = rust_type_resources::signature_type(&source)
                .ok_or_else(|| error_at(position, "invalid composed Rust resource argument"))?;
            return Ok(crate::languages::rust::names::contract_type_argument(&ty).into_owned());
        }
        Ok(result)
    }
}

/// Each edge passes a formal to a particular child parameter. A cycle
/// generates unbounded types exactly when one of its edges adds structure.
/// Constants have no edge and permutations alone preserve argument sizes.
pub(super) fn templates<'a>(
    source: &[Spanned],
    blocks: &BTreeMap<String, Block>,
    uses: &'a Uses,
) -> Result<BTreeMap<usize, Vec<Argument<'a>>>, ClickError> {
    let mut bases = BTreeMap::new();
    let mut edges = Vec::new();
    for (name, block) in blocks {
        bases.insert(name, edges.len());
        edges.resize_with(edges.len() + block.names.len(), Vec::new);
    }
    let mut growing = Vec::new();
    let mut templates = BTreeMap::new();
    for (name, block) in blocks {
        let params = block
            .names
            .iter()
            .enumerate()
            .map(|(i, n)| (n, i))
            .collect::<BTreeMap<_, _>>();
        for (&at, (target, args, _)) in uses.range(block.start..block.end) {
            let mut children = Vec::new();
            for (j, text) in args.iter().enumerate() {
                let mut slots = Vec::new();
                if let Some(&i) = params.get(text) {
                    slots.push((0..text.len(), i));
                } else if text.contains(['<', '(']) {
                    let (tokens, _, spans) = tokenizer::tokenize_with_spans(text, None)?;
                    crate::instrumentation::record_deterministic_work(tokens.len());
                    for (k, span) in spans.into_iter().enumerate() {
                        if let Some(&i) = leaf(&tokens, k).and_then(|n| params.get(n)) {
                            slots.push((span, i));
                        }
                    }
                }
                let arg = Argument { text, slots };
                if let Some(base) = bases.get(target) {
                    for (_, i) in &arg.slots {
                        let from = bases[name] + i;
                        let to = base + j;
                        edges[from].push(to);
                        if !arg.plain() {
                            growing.push((from, to, at));
                        }
                    }
                }
                children.push(arg);
            }
            templates.insert(at, children);
        }
    }
    if !growing.is_empty() {
        crate::instrumentation::record_deterministic_work(
            edges.len() + edges.iter().map(Vec::len).sum::<usize>(),
        );
        let mut component = vec![0; edges.len()];
        for (id, group) in crate::kernel::strongly_connected_components(&edges)
            .into_iter()
            .enumerate()
        {
            for node in group {
                component[node] = id;
            }
        }
        for (from, to, at) in growing {
            if component[from] == component[to] {
                return Err(error_at(
                    &source[at].1,
                    format!(
                        "recursive resource application of `{}` grows a type argument",
                        uses[&at].0
                    ),
                ));
            }
        }
    }
    Ok(templates)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simultaneous_substitution_preserves_fields_and_reuses_direct_instances() {
        let source = "spec enum T { One, Two }
            resource leaf<X>() { field model: X; }
            resource wrapper<T, TT>() { owns child: leaf<(TT, Option<T>, TT)>(); }
            contract void Use() {
                owns wrapper<int, Integer>();
                owns direct: leaf<(Integer, Option<int32>, Integer)>();
            }";
        let file = parse(source).unwrap();
        let expected = "(Integer, Option<int32>, Integer)";
        let mut leaves = file
            .resource_definitions()
            .iter()
            .filter(|r| r.name() == format!("leaf<{expected}>"));
        let model = leaves.next().unwrap().fields()[0].click_type();
        assert_eq!(
            crate::surface::validation::describe_click_type(model),
            expected
        );
        assert!(leaves.next().is_none());
    }

    #[test]
    fn bounds_apply_to_the_entire_child_argument() {
        let source = "abstract resource leaf<A: Copy>();
            resource wrapper<T: Copy>() { owns leaf<Option<T>>(); }";
        let err = parse(source).unwrap_err();
        assert!(err.message().contains("Option<T>: Copy"), "{err}");
        parse(&source.replace("A: Copy", "A: TrivialDrop")).unwrap();
    }

    #[test]
    fn growth_must_return_to_the_same_parameter() {
        for source in [
            "resource r<T>() { owns r<Option<T>>(); }",
            "resource r<T>() { owns s<Integer, T>(); }
             resource s<A, B>() { owns r<Option<B>>(); }",
            "resource r<T>() { owns r<(T, T)>(); }",
        ] {
            let err = Parser::new(source)
                .unwrap()
                .expand_click_resources()
                .unwrap_err();
            assert!(err.message().contains("grows a type argument"), "{err}");
        }
        // Test expansion independently of ordinary recursive ownership rules.
        for (source, target) in [
            ("resource r<A, B>() { owns r<B, A>(); }", "r<B, A>"),
            (
                "resource r<A, B>() { owns r<Option<B>, Integer>(); }",
                "r<Option<Integer>, Integer>",
            ),
            (
                "resource r<A>() { owns r<Option<Integer>>(); }",
                "r<Option<Integer>>",
            ),
        ] {
            let mut parser = Parser::new(source).unwrap();
            parser.expand_click_resources().unwrap();
            assert!(parser.tokens.contains(&Token::Ident(target.into())));
        }
    }

    #[test]
    fn finite_composition_respects_type_limits() {
        use std::fmt::Write;
        for (argument, reason) in [("Option<T>", "nesting limit"), ("(T, T)", "bytes")] {
            let mut source = String::from("abstract resource r0<T>();");
            for i in 0..=ALGEBRAIC_TYPE_NESTING_LIMIT {
                write!(
                    source,
                    "resource r{}<T>() {{ owns r{i}<{argument}>(); }}",
                    i + 1
                )
                .unwrap();
            }
            let error = Parser::new(&source)
                .unwrap()
                .expand_click_resources()
                .unwrap_err();
            assert!(error.message().contains(reason), "{error}");
        }
    }

    #[test]
    fn rust_normalizes_nested_scalars_after_substitution() {
        let source = "abstract resource leaf<A, B>();
            resource wrapper<T>() { owns leaf<Vec<Option<Box<T>>>, Vec<T>>(); }
            owns wrapper<u64>(); owns leaf<Vec<Option<Box<u64>>>, Vec<usize>>();";
        let (tokens, positions) = tokenizer::tokenize(source, None).unwrap();
        let (tokens, _, _, _) = expand_generic_resources(
            tokens,
            positions,
            BTreeSet::new(),
            Frontend::Rust(&BTreeSet::new()),
            &BTreeMap::new(),
        )
        .unwrap();
        let name = Token::Ident("leaf<Vec<Option<Box<u64>>>, Vec<usize>>".into());
        assert_eq!(
            tokens.iter().filter(|t| **t == name).count(),
            3,
            "{tokens:?}"
        );
    }
}
