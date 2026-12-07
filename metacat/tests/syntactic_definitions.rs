use hexpr::Hexpr;
use metacat::check::{self, CheckResult};
use metacat::dv::{DvError, dv_check};
use metacat::finrel::FiniteRelation;
use metacat::theory::{
    DefinitionAuthorization, LoadError, RawTheorySet, Theory, TheoryArrow, TheoryId, TheorySet,
};

const EXAMPLE: &str = include_str!("../../examples/syntactic-definitions.hex");
const BASE: &str = r#"
(theory syntax nat {
  (arr wff : 1 -> 1)
  (arr not : 1 -> 1)
  (arr implies : 2 -> 1)
  (arr iff : 2 -> 1)
  (arr |- : 1 -> 1)
  (arr in : 2 -> 1)
  (arr exists : 2 -> 1)
})
(theory proof syntax {
  (arr biid : [p .] -> ([p . p p] iff |-))
})
"#;

fn judgment() -> [DefinitionAuthorization; 1] {
    authorize("(iff |-)", None)
}

fn authorize(judgment: &str, formation: Option<&str>) -> [DefinitionAuthorization; 1] {
    [DefinitionAuthorization {
        judgment: judgment.parse().unwrap(),
        formation: formation.map(|w| w.parse().unwrap()),
    }]
}

fn load(source: &str) -> Result<TheorySet, LoadError> {
    TheorySet::from_raw_with_definitions(
        RawTheorySet::from_texts([BASE, source])?,
        Some(&judgment()),
    )
}

fn proof(theories: &TheorySet) -> &Theory {
    &theories.theories[&TheoryId("proof".parse().unwrap())]
}

fn declaration<'a>(theory: &'a Theory, name: &str) -> &'a TheoryArrow {
    theory.get_arrow(&name.parse().unwrap()).unwrap()
}

fn check_named(theory: &Theory, name: &str) -> Result<CheckResult, DvError> {
    check_named_with(theory, name, &judgment())
}

fn check_named_with(
    theory: &Theory,
    name: &str,
    allowed: &[DefinitionAuthorization],
) -> Result<CheckResult, DvError> {
    let d = declaration(theory, name);
    dv_check(
        theory,
        d.type_maps.0.clone(),
        d.type_maps.1.clone(),
        d.ar.as_ref(),
        &mut d.definition.clone().unwrap(),
        Some(allowed),
    )
}

#[test]
fn example_checks_with_explicit_justifications() {
    let theories = TheorySet::from_text_with_definitions(EXAMPLE, Some(&judgment())).unwrap();
    for name in ["dfand", "nonempty-just", "dfnonempty"] {
        check_named(proof(&theories), name).unwrap();
    }
    for name in ["df-and", "df-nonempty"] {
        let rule = declaration(proof(&theories), name);
        assert_eq!(rule.type_maps.0.targets.len(), 1);
        assert_eq!(rule.type_maps.1.targets.len(), 1);
        assert!(rule.definition.is_none());
    }
}

#[test]
fn authorization_is_required_for_loading_and_checking() {
    assert!(
        TheorySet::from_text(EXAMPLE)
            .unwrap_err()
            .to_string()
            .contains("--allow-defs")
    );
    let theories = TheorySet::from_text_with_definitions(EXAMPLE, Some(&judgment())).unwrap();
    let theory = proof(&theories);
    let d = declaration(theory, "dfand");
    for authorization in [None, Some(authorize("iff", None))] {
        assert!(matches!(
            check::check(
                theory,
                d.type_maps.0.clone(),
                d.type_maps.1.clone(),
                &mut d.definition.clone().unwrap(),
                authorization.as_ref().map(|a| a.as_slice())
            ),
            Err(check::Error::DefinitionAuthorization)
        ));
    }
    // A lemma invoking a previously elaborated definition cannot bypass opt-in.
    let mut reference = hexpr::try_interpret(&theory.local_signature(), &"dfand".parse().unwrap())
        .unwrap()
        .map_nodes(|_| ());
    assert!(matches!(
        check::check(
            theory,
            d.type_maps.0.clone(),
            d.type_maps.1.clone(),
            &mut reference,
            None
        ),
        Err(check::Error::DefinitionAuthorization)
    ));
}

#[test]
fn raw_annotations_and_top_level_declarations_roundtrip() {
    let text = r#"
      (!definition proof (choice : 1 -> 1)
        (dv (del sel)) (metadata :)
        ([x p . p] choice) ([x p] in))
    "#;
    let raw = RawTheorySet::from_texts([BASE, text]).unwrap();
    let rendered = raw.to_hexpr_text();
    assert_eq!(
        RawTheorySet::from_text(&rendered).unwrap().to_hexpr_text(),
        rendered
    );
    let theories = TheorySet::from_raw_with_definitions(raw, Some(&judgment())).unwrap();
    let generated = declaration(proof(&theories), "df-choice");
    assert!(
        generated
            .raw
            .annotations
            .iter()
            .any(|(kind, value)| kind.to_string() == "metadata" && value.to_string() == ":")
    );
}

#[test]
fn copies_share_only_public_inputs_even_when_bracket_names_repeat() {
    let theories = load(
        r#"
      (!definition proof (d : 1 -> 1) (dv (del sel))
        ([x v0 . v0] d)
        ([x v0 . x v0] in [shared . shared shared] implies))
    "#,
    )
    .unwrap();
    let rule = declaration(proof(&theories), "df-d");
    let premise = &rule.type_maps.0;
    let conclusion = &rule.type_maps.1;
    assert_eq!(premise.sources.len(), 3); // x, auxiliary y, v0
    let edges = |operation: &str| {
        premise
            .hypergraph
            .edges
            .iter()
            .zip(&premise.hypergraph.adjacency)
            .filter(|(op, _)| op.as_str() == operation)
            .map(|(_, edge)| edge)
            .collect::<Vec<_>>()
    };
    let memberships = edges("in");
    assert_eq!(memberships.len(), 2);
    assert_eq!(
        memberships[0].sources,
        [premise.sources[0], premise.sources[2]]
    );
    assert_eq!(
        memberships[1].sources,
        [premise.sources[1], premise.sources[2]]
    );
    let implications = edges("implies");
    assert_eq!(implications.len(), 2);
    for (member, implication) in memberships.iter().zip(implications) {
        assert_eq!(implication.sources, [member.targets[0]; 2]);
    }
    assert_ne!(memberships[0].targets, memberships[1].targets);
    assert_eq!(conclusion.sources.len(), 3);

    // The generated raw diagnostics must also reparse without changing sharing.
    let syntax = &theories.theories[&TheoryId("syntax".parse().unwrap())];
    let mut reparsed = hexpr::try_interpret(&syntax.local_signature(), &rule.raw.type_maps.0)
        .unwrap()
        .map_nodes(|_| ());
    reparsed.quotient().unwrap();
    assert_eq!(
        reparsed.hypergraph.nodes.len(),
        premise.hypergraph.nodes.len()
    );
    assert_eq!(
        reparsed.hypergraph.edges.len(),
        premise.hypergraph.edges.len()
    );
}

#[test]
fn reordered_public_arguments_and_forward_definition_references_work() {
    let theories = load(
        r#"
      (!definition proof (alias : 2 -> 1) ([p q] alias) ([p q . q p] swapped))
      (!definition proof (swapped : 2 -> 1) ([p q . q p] swapped) ([p q] {_ not} implies))
      (def proof example : [p q .]
        -> ([p q . q p p q] {swapped ({_ not} implies)} iff |-)
        = (biid df-swapped))
    "#,
    )
    .unwrap();
    check_named(proof(&theories), "example").unwrap();
    assert!(declaration(proof(&theories), "df-alias").ar.is_none());
}

#[test]
fn nullary_symbols_and_empty_contexts_work() {
    let theories = load(
        r#"
      (theory syntax nat { (arr truth : 0 -> 1) })
      (!definition proof (constant : 0 -> 1) constant truth)
      (def proof example : {} -> ({constant truth} iff |-) = (biid df-constant))
    "#,
    )
    .unwrap();
    check_named(proof(&theories), "example").unwrap();
}

#[test]
fn optional_dv_preserves_permissions_and_adds_fresh_auxiliary_rows() {
    // Here x may occur in A, while the auxiliary y must be disjoint from both.
    let theories = load(
        r#"
      (!definition proof (d : 1 -> 1) (dv _) ([x A . A] d) ([x A] in))
    "#,
    )
    .unwrap();
    let ar = FiniteRelation::from_term(declaration(proof(&theories), "df-d").ar.as_ref().unwrap())
        .unwrap();
    assert_eq!(ar.rows(), &[vec![true], vec![false]]);

    // Without an annotation the original x and A remain compound; only y is bare.
    let theories = load(
        r#"
      (!definition proof (d : 1 -> 1) ([x A . A] d) ([x A] in))
    "#,
    )
    .unwrap();
    let ar = FiniteRelation::from_term(declaration(proof(&theories), "df-d").ar.as_ref().unwrap())
        .unwrap();
    assert_eq!(ar.rows(), &[vec![false, false]]);
}

#[test]
fn public_bare_variables_and_selective_permissions_are_preserved() {
    let theories = load(
        r#"
      (!definition proof (d : 2 -> 1) (dv {_ sel})
        ([x A B . B x] d) ([x A B . x A] in))
    "#,
    )
    .unwrap();
    let rule = declaration(proof(&theories), "df-d");
    // A is hidden: context x, auxiliary A', A, B; x may reach A, but not B.
    let ar = FiniteRelation::from_term(rule.ar.as_ref().unwrap()).unwrap();
    assert_eq!(ar.rows(), &[vec![true, false], vec![false, false]]);
}

#[test]
fn multiple_hidden_inputs_lift_mixed_permissions_without_merging_rows() {
    let theories = load(
        r#"
      (!definition proof (d : 2 -> 1) (dv ([x y . x y x] {sup _}))
        ([x y A B . B x] d)
        ([x y A B] {in in} implies))
    "#,
    )
    .unwrap();
    let theory = proof(&theories);
    let rule = declaration(theory, "df-d");
    let ar = FiniteRelation::from_term(rule.ar.as_ref().unwrap()).unwrap();
    assert_eq!(
        ar.rows(),
        &[
            vec![true, true],
            vec![true, false],
            vec![false, false],
            vec![false, false]
        ]
    );
    // Context: original x,y; auxiliary y',A'; original A,B. The two body
    // copies retain their different hidden inputs and share exactly x and B.
    let premise = &rule.type_maps.0;
    let edges: Vec<_> = premise
        .hypergraph
        .edges
        .iter()
        .zip(&premise.hypergraph.adjacency)
        .filter(|(op, _)| op.as_str() == "in")
        .map(|(_, edge)| edge.sources.clone())
        .collect();
    let s = &premise.sources;
    assert_eq!(
        edges,
        [
            vec![s[0], s[1]],
            vec![s[4], s[5]],
            vec![s[0], s[2]],
            vec![s[3], s[5]]
        ]
    );
    let mut term = hexpr::try_interpret(&theory.local_signature(), &"df-d".parse().unwrap())
        .unwrap()
        .map_nodes(|_| ());
    dv_check(
        theory,
        rule.type_maps.0.clone(),
        rule.type_maps.1.clone(),
        rule.ar.as_ref(),
        &mut term,
        Some(&judgment()),
    )
    .unwrap();
}

#[test]
fn malformed_top_level_definitions_retain_the_original_error_expression() {
    let original: Hexpr = "(!definition proof (d : 1 => 1) d _)".parse().unwrap();
    let Err(metacat::theory::ast::ParseRawError::InvalidTheoryDeclaration(actual)) =
        RawTheorySet::from_text(&original.to_string())
    else {
        panic!("expected the original declaration in the parse error");
    };
    assert_eq!(actual, original);
}

#[test]
fn reflexivity_cannot_identify_hidden_copies_even_without_user_dv() {
    for annotation in ["", "(dv (del sel))", "(dv _)"] {
        let theories = load(&format!(
            r#"
          (!definition proof (bad : 1 -> 1) {annotation}
            ([x A . A] bad) ([x A] in))
          (def proof exploit (dv (del sel)) : [x A .]
            -> ([x A . A x A] {{bad in}} iff |-)
            = (biid df-bad))
        "#
        ))
        .unwrap();
        assert!(
            matches!(
                check_named(proof(&theories), "exploit"),
                Err(DvError::ForbiddenReachability { .. })
            ),
            "{annotation}"
        );
    }
}

#[test]
fn dropping_required_dv_from_the_derived_theorem_fails() {
    let text = EXAMPLE.replace("(def dfnonempty (dv (del sel))", "(def dfnonempty");
    let theories = TheorySet::from_text_with_definitions(&text, Some(&judgment())).unwrap();
    assert!(matches!(
        check_named(proof(&theories), "dfnonempty"),
        Err(DvError::BoundaryBareness { .. })
    ));
}

#[test]
fn malformed_declarations_and_unsafe_projections_are_rejected() {
    let cases = [
        "(!definition proof (d : 1 -> 2) d _)",
        "(!definition proof (d : 1 -> 1) (dv) d _)",
        "(!definition proof (d : 1 -> 1) (dv _) (dv _) d _)",
        "(!definition proof (d : 1 -> 1) (dv dup) d _)",
        "(!definition proof (d : 1 -> 1) (dv unknown) d _)",
        "(!definition proof (d : 2 -> 1) ([x . x x] d) _)",
        "(!definition proof (d : 1 -> 1) (not d) _)",
        "(!definition proof (d : 1 -> 1) (d not) _)",
        "(!definition proof (d : 1 -> 1) ([x x . x] d) in)",
        "(!definition proof (d : 1 -> 1) ([x . x y] {d [y .]}) _)",
        "(!definition proof (d : 1 -> 1) d in)",
        "(!definition proof (d : 1 -> 1) d [x . x x])",
        // Body introduces an unaccounted-for variable, or identifies its input.
        "(!definition proof (d : 1 -> 1) d [x . y])",
        "(!definition proof (d : 2 -> 1) d [x x . x])",
        // A cyclic body, and two constructor outputs identified as one.
        "(!definition proof (d : 1 -> 1) d ([x] not [x]))",
        "(!definition proof (d : 2 -> 1) d ({not not} [x x . x]))",
    ];
    for case in cases {
        assert!(load(case).is_err(), "accepted {case}");
    }
}

#[test]
fn symbol_and_generated_rule_collisions_are_rejected_across_files() {
    for case in [
        "(!definition proof (not : 1 -> 1) not _)",
        "(!definition proof (d : 1 -> 1) d _) (!definition proof (d : 1 -> 1) d _)",
        "(theory proof syntax { (arr df-d : _ -> _) }) (!definition proof (d : 1 -> 1) d _)",
    ] {
        assert!(load(case).is_err(), "accepted {case}");
    }
}

#[test]
fn syntax_dependency_cycles_are_rejected_including_ordinary_definitions() {
    for case in [
        "(!definition proof (d : 1 -> 1) d d)",
        "(!definition proof (d : 1 -> 1) d e) (!definition proof (e : 1 -> 1) e d)",
        "(def syntax e : 1 -> 1 = d) (!definition proof (d : 1 -> 1) d e)",
    ] {
        assert!(
            load(case)
                .unwrap_err()
                .to_string()
                .contains("cyclic syntax-definition"),
            "{case}"
        );
    }
}

#[test]
fn judgment_must_have_the_right_shape_and_use_existing_syntax() {
    let source = format!("{BASE}\n(!definition proof (d : 2 -> 1) d in)");
    for j in ["not", "{iff iff}", "unknown", "(d |-)"] {
        assert!(
            TheorySet::from_text_with_definitions(&source, Some(&authorize(j, None))).is_err(),
            "{j}"
        );
    }
    let source = format!("{source}\n(def syntax wrapper : 2 -> 1 = d)");
    assert!(
        TheorySet::from_text_with_definitions(&source, Some(&authorize("(wrapper |-)", None)))
            .unwrap_err()
            .to_string()
            .contains("depends on a newly defined symbol")
    );
}

const FORMATION_EXAMPLE: &str = include_str!("../../examples/syntactic-definitions-formation.hex");
const SORTED_EXAMPLE: &str = include_str!("../../examples/syntactic-definitions-sorted.hex");

#[test]
fn definition_profiles_use_the_syntax_theorys_sort_category() {
    let allowed = formation_pairs();
    let raw = RawTheorySet::from_text(SORTED_EXAMPLE).unwrap();
    let rendered = raw.to_hexpr_text();
    assert_eq!(
        RawTheorySet::from_text(&rendered).unwrap().to_hexpr_text(),
        rendered
    );
    let theories = TheorySet::from_raw_with_definitions(raw, Some(&allowed)).unwrap();
    let syntax = &theories.theories[&TheoryId("syntax".parse().unwrap())];
    for (name, source, target, arity) in [
        ("and", "{formula formula}", "formula", 2),
        ("nonempty", "collection", "formula", 1),
        ("singleton", "collection", "collection", 1),
    ] {
        let symbol = declaration(syntax, name);
        assert_eq!(
            symbol.raw.type_maps,
            (source.parse().unwrap(), target.parse().unwrap())
        );
        assert_eq!(symbol.type_maps.0.targets.len(), arity);
        assert_eq!(symbol.type_maps.1.targets.len(), 1);
    }
    for name in [
        "wa",
        "wnonempty",
        "csingleton",
        "dfand",
        "dfnonempty",
        "dfsingleton",
    ] {
        check_named_with(proof(&theories), name, &allowed).unwrap();
    }
    // Generalizing profiles must preserve the hidden-variable DV conditions.
    let invalid = SORTED_EXAMPLE.replace("(def wnonempty (dv (del sel))", "(def wnonempty");
    let theories = TheorySet::from_text_with_definitions(&invalid, Some(&allowed)).unwrap();
    assert!(matches!(
        check_named_with(proof(&theories), "wnonempty", &allowed),
        Err(DvError::BoundaryBareness { .. })
    ));
}

#[test]
fn definition_profiles_can_have_sort_parameters_and_deeper_bases() {
    let text = r#"
      (theory kinds nat { (arr type : 0 -> 1) })
      (theory sorts kinds {
        (arr formula : {} -> type)
        (arr list : type -> type)
      })
      (theory syntax sorts {
        (arr pick : ([T . T T] {_ list}) -> ([T] list))
        (arr equal : ([T . T T] {list list}) -> ([T .] formula))
      })
      (theory proof syntax {
        (arr refl : [a .] -> ([a . a a] equal))
      })
      (!definition proof (d : ([T . T T] {_ list}) -> ([T] list))
        ([x xs] d) ([x xs] pick))
      (def proof example : [x xs .]
        -> ([x xs . x xs x xs] {d pick} equal) = (refl df-d))
    "#;
    let raw = RawTheorySet::from_text(text).unwrap();
    let rendered = raw.to_hexpr_text();
    let allowed = authorize("equal", None);
    let theories = TheorySet::from_text_with_definitions(&rendered, Some(&allowed)).unwrap();
    let syntax = &theories.theories[&TheoryId("syntax".parse().unwrap())];
    let symbol = declaration(syntax, "d");
    assert_eq!(
        symbol.raw.type_maps,
        declaration(syntax, "pick").raw.type_maps
    );
    assert_eq!(symbol.type_maps.0.sources.len(), 1); // sort parameter T
    assert_eq!(symbol.type_maps.0.targets.len(), 2); // the two syntax inputs
    assert_eq!(symbol.type_maps.1.sources.len(), 1);
    assert_eq!(symbol.type_maps.1.targets.len(), 1);
    check_named_with(proof(&theories), "example", &allowed).unwrap();
}

#[test]
fn symbol_port_counts_come_from_interpretation_not_literal_numerals() {
    let theories = load("(!definition proof (d : {1 1} -> {1}) d implies)").unwrap();
    let syntax = &theories.theories[&TheoryId("syntax".parse().unwrap())];
    let symbol = declaration(syntax, "d");
    assert_eq!(symbol.type_maps.0.targets.len(), 2);
    assert_eq!(symbol.type_maps.1.targets.len(), 1);
    // Multiple outputs remain unsupported, including a single sort operation
    // whose output is a tensor. Type maps still need a common domain.
    let base = r#"
      (theory sorts nat { (arr A : 0 -> 1) (arr pair : 0 -> 2) })
      (theory syntax sorts { (arr equal : {A A} -> A) })
      (theory proof syntax {})
    "#;
    for (profile, message) in [
        ("A -> pair", "exactly one output"),
        ("A -> {}", "exactly one output"),
        ("A -> {A A}", "exactly one output"),
        ("A -> missing", "No such operation missing"),
        ("_ -> A", "same domain"),
    ] {
        let text = format!("{base} (!definition proof (d : {profile}) d _)");
        let error = TheorySet::from_text_with_definitions(&text, Some(&authorize("equal", None)))
            .unwrap_err()
            .to_string();
        assert!(error.contains(message), "{profile}: {error}");
    }
}

fn formation_pairs() -> [DefinitionAuthorization; 2] {
    [
        authorize("(iff |-)", Some("wff"))[0].clone(),
        authorize("(= |-)", Some("class"))[0].clone(),
    ]
}

fn load_formation(source: &str) -> Result<TheorySet, Box<dyn std::error::Error>> {
    let raw = RawTheorySet::from_texts([BASE, source])?;
    Ok(TheorySet::from_raw_with_definitions(
        raw,
        Some(&authorize("(iff |-)", Some("wff"))),
    )?)
}

#[test]
fn formula_and_class_formation_are_derived_from_body_proofs() {
    let pairs = formation_pairs();
    let theories = TheorySet::from_text_with_definitions(FORMATION_EXAMPLE, Some(&pairs)).unwrap();
    let theory = proof(&theories);
    for name in [
        "wa",
        "wnonempty",
        "csingleton",
        "dfand",
        "dfnonempty",
        "dfsingleton",
    ] {
        check_named_with(theory, name, &pairs).unwrap();
    }
    for (name, arity, wrapper) in [
        ("and", 1, "wff"),
        ("nonempty", 2, "wff"),
        ("singleton", 1, "class"),
    ] {
        let wf = declaration(theory, &format!("wf-{name}"));
        let df = declaration(theory, &format!("df-{name}"));
        assert_eq!(wf.type_maps.0.targets.len(), arity);
        assert_eq!(wf.type_maps.1.targets.len(), 1);
        assert_eq!(wf.type_maps.0.sources.len(), df.type_maps.0.sources.len());
        assert_eq!(wf.ar, df.ar);
        assert!(wf.definition.is_none());
        let target = &wf.type_maps.1;
        let head = target
            .hypergraph
            .adjacency
            .iter()
            .position(|edge| edge.targets == target.targets)
            .unwrap();
        assert_eq!(target.hypergraph.edges[head].as_str(), wrapper);
    }
    // The first body is shared between formation and independence, while the
    // second body has a distinct binder and shares only the public argument.
    let source = &declaration(theory, "wf-nonempty").type_maps.0;
    let edges = |op: &str| {
        source
            .hypergraph
            .edges
            .iter()
            .zip(&source.hypergraph.adjacency)
            .filter(|(name, _)| name.as_str() == op)
            .map(|(_, edge)| edge)
            .collect::<Vec<_>>()
    };
    let ins = edges("in");
    assert_eq!(ins.len(), 2);
    assert_eq!(ins[0].sources, [source.sources[0], source.sources[2]]);
    assert_eq!(ins[1].sources, [source.sources[1], source.sources[2]]);
    let existentials = edges("exists");
    assert_eq!(edges("wff")[0].sources, existentials[0].targets);
    assert_eq!(
        edges("iff")[0].sources,
        [existentials[0].targets[0], existentials[1].targets[0]]
    );
    // Generated diagnostic hexprs preserve the same incidence when reloaded.
    let syntax = &theories.theories[&TheoryId("syntax".parse().unwrap())];
    for side in [
        &declaration(theory, "wf-nonempty").raw.type_maps.0,
        &declaration(theory, "wf-nonempty").raw.type_maps.1,
    ] {
        let mut term = hexpr::try_interpret(&syntax.local_signature(), side)
            .unwrap()
            .map_nodes(|_| ());
        term.quotient().unwrap();
        assert_eq!(term.sources.len(), 3);
    }
}

#[test]
fn formation_is_optional_and_requires_the_actual_body() {
    let text = "(!definition proof (d : 1 -> 1) d not)";
    assert!(
        proof(&load(text).unwrap())
            .get_arrow(&"wf-d".parse().unwrap())
            .is_none()
    );
    let theories = load_formation(&format!(
        r#"{text}
      (def proof good : (not wff) -> (d wff) = wf-d)
      (def proof wrong-body : wff -> (d wff) = wf-d)
      (theory syntax nat {{ (arr unit : 0 -> 1) }})
      (!definition proof (constant : 0 -> 1) constant unit)
      (def proof empty-context : (unit wff) -> (constant wff) = wf-constant)
    "#
    ))
    .unwrap();
    let allowed = authorize("(iff |-)", Some("wff"));
    check_named_with(proof(&theories), "good", &allowed).unwrap();
    check_named_with(proof(&theories), "empty-context", &allowed).unwrap();
    assert!(check_named_with(proof(&theories), "wrong-body", &allowed).is_err());
}

#[test]
fn formation_wrappers_can_be_composite_hexprs() {
    let text = format!(
        r#"{BASE}

      (!definition proof (d : 1 -> 1) ([v0] d) ([v0] not))
      (def proof good : (not not wff) -> (d not wff) = wf-d)
    "#
    );
    let allowed = authorize("(iff |-)", Some("([v0] not wff)"));
    let theories = TheorySet::from_text_with_definitions(&text, Some(&allowed)).unwrap();
    check_named_with(proof(&theories), "good", &allowed).unwrap();
}

#[test]
fn checking_requires_the_formation_pair_even_through_a_lemma() {
    let pairs = formation_pairs();
    let theories = TheorySet::from_text_with_definitions(FORMATION_EXAMPLE, Some(&pairs)).unwrap();
    let theory = proof(&theories);
    let d = declaration(theory, "wa");
    let wrong = [
        authorize("(iff |-)", Some("class"))[0].clone(),
        pairs[1].clone(),
    ];
    let no_formation = [authorize("(iff |-)", None)[0].clone(), pairs[1].clone()];
    for allowed in [
        None,
        Some(pairs[..1].as_ref()),
        Some(wrong.as_slice()),
        Some(no_formation.as_slice()),
    ] {
        for expression in [
            d.raw.definition.as_ref().unwrap().clone(),
            "wa".parse().unwrap(),
        ] {
            let term = hexpr::try_interpret(&theory.local_signature(), &expression)
                .unwrap()
                .map_nodes(|_| ());
            assert!(matches!(
                check::check(
                    theory,
                    d.type_maps.0.clone(),
                    d.type_maps.1.clone(),
                    &mut term.clone(),
                    allowed
                ),
                Err(check::Error::DefinitionAuthorization)
            ));
            assert!(matches!(
                dv_check(
                    theory,
                    d.type_maps.0.clone(),
                    d.type_maps.1.clone(),
                    d.ar.as_ref(),
                    &mut term.clone(),
                    allowed
                ),
                Err(DvError::Check(check::Error::DefinitionAuthorization))
            ));
        }
    }
    // Ordering and unused permissions do not affect authorization.
    let reordered = [
        pairs[1].clone(),
        authorize("implies", None)[0].clone(),
        pairs[0].clone(),
    ];
    check_named_with(theory, "wa", &reordered).unwrap();
}

#[test]
fn selectors_cannot_choose_an_unauthorized_or_ambiguous_pair() {
    let pairs = formation_pairs();
    for (annotation, message) in [
        ("", "multiple authorizations"),
        ("(judgment (implies |-))", "not authorized"),
        ("(judgment (iff |-)) (judgment (iff |-))", "more than one"),
    ] {
        let text = format!("{BASE}  (!definition proof (d : 1 -> 1) {annotation} d not)");
        assert!(
            TheorySet::from_text_with_definitions(&text, Some(&pairs))
                .unwrap_err()
                .to_string()
                .contains(message)
        );
    }
    let text = format!("{BASE}  (!definition proof (d : 1 -> 1) (judgment (iff |-)) d not)");
    let conflicting = [pairs[0].clone(), authorize("(iff |-)", None)[0].clone()];
    assert!(
        TheorySet::from_text_with_definitions(&text, Some(&conflicting))
            .unwrap_err()
            .to_string()
            .contains("conflicting")
    );
    // Unused pairs need not be defined in this syntax theory.
    TheorySet::from_text_with_definitions(&text, Some(&pairs)).unwrap();
    let duplicates = [pairs[0].clone(), pairs[0].clone()];
    TheorySet::from_text_with_definitions(&text, Some(&duplicates)).unwrap();
    assert!(TheorySet::from_text_with_definitions(&text, Some(&[])).is_err());
}

#[test]
fn formation_requires_existing_acyclic_unary_syntax() {
    let text = format!("{BASE} (!definition proof (d : 1 -> 1) d not)");
    for wrapper in [
        "iff",
        "{not not}",
        "unknown",
        "d",
        "([x] not [x])",
        "[x . y]",
        "([x . x x] {not not} [y y . y])",
    ] {
        assert!(
            TheorySet::from_text_with_definitions(
                &text,
                Some(&authorize("(iff |-)", Some(wrapper)))
            )
            .is_err(),
            "{wrapper}"
        );
    }
    let text = format!("{text} (def syntax wrap : 1 -> 1 = d)");
    assert!(
        TheorySet::from_text_with_definitions(&text, Some(&authorize("(iff |-)", Some("wrap"))))
            .unwrap_err()
            .to_string()
            .contains("depends on a newly defined symbol")
    );
    assert!(
        load_formation(
            "(theory proof syntax { (arr wf-d : _ -> _) }) (!definition proof (d : 1 -> 1) d not)"
        )
        .unwrap_err()
        .to_string()
        .contains("wf-d already declared")
    );
}

#[test]
fn formation_cannot_discharge_hidden_independence_by_reflexivity() {
    let allowed = authorize("(iff |-)", Some("wff"));
    for annotation in ["", "(dv (del sel))", "(dv _)"] {
        let theories = load_formation(&format!(
            r#"
          (!definition proof (bad : 1 -> 1) {annotation}
            ([x A . A] bad) ([x A] in))
          (def proof exploit (dv (del sel))
            : (in wff) -> ([x A . A] bad wff)
            = ({{_ biid}} wf-bad))
        "#
        ))
        .unwrap();
        assert!(
            matches!(
                check_named_with(proof(&theories), "exploit", &allowed),
                Err(DvError::ForbiddenReachability { .. })
            ),
            "{annotation}"
        );
    }
    let text = FORMATION_EXAMPLE.replace("(def wnonempty (dv (del sel))", "(def wnonempty");
    let theories = TheorySet::from_text_with_definitions(&text, Some(&formation_pairs())).unwrap();
    assert!(matches!(
        check_named_with(proof(&theories), "wnonempty", &formation_pairs()),
        Err(DvError::BoundaryBareness { .. })
    ));
}

#[test]
fn both_rules_retain_user_permissions_and_multiple_auxiliary_variables() {
    for (annotation, application, body) in [
        ("(dv _)", "([x A] d)", "in"),
        ("(dv (del sel))", "([x A] d)", "in"),
        ("(dv {del del})", "([x y .] d)", "in"),
    ] {
        let arity = if application.contains(".]") { 0 } else { 2 };
        let theories = load_formation(&format!(
            "(!definition proof (d : {arity} -> 1) {annotation} {application} {body})"
        ))
        .unwrap();
        let theory = proof(&theories);
        let wf = declaration(theory, "wf-d");
        let df = declaration(theory, "df-d");
        assert_eq!(wf.ar, df.ar);
        assert_eq!(wf.type_maps.0.sources.len(), df.type_maps.0.sources.len());
        let ar = FiniteRelation::from_term(wf.ar.as_ref().unwrap()).unwrap();
        if arity == 0 {
            assert_eq!(ar.source(), 4);
            assert_eq!(ar.target(), 0);
            assert_eq!(wf.type_maps.0.targets.len(), 2);
        } else {
            assert_eq!(ar.contains(0, 0), annotation == "(dv _)");
        }
    }
}
