use hexpr::Hexpr;
use metacat::check::{self, CheckResult};
use metacat::dv::{DvError, dv_check};
use metacat::finrel::FiniteRelation;
use metacat::theory::{LoadError, RawTheorySet, Theory, TheoryArrow, TheoryId, TheorySet};

const EXAMPLE: &str = include_str!("../../examples/syntactic-definitions.hex");
const BASE: &str = r#"
(theory syntax nat {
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

fn judgment() -> Hexpr {
    "(iff |-)".parse().unwrap()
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
    let d = declaration(theory, name);
    dv_check(
        theory,
        d.type_maps.0.clone(),
        d.type_maps.1.clone(),
        d.ar.as_ref(),
        &mut d.definition.clone().unwrap(),
        Some(&judgment()),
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
    for authorization in [None, Some("iff".parse().unwrap())] {
        assert!(matches!(
            check::check(
                theory,
                d.type_maps.0.clone(),
                d.type_maps.1.clone(),
                &mut d.definition.clone().unwrap(),
                authorization.as_ref()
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
    let original: Hexpr = "(!definition proof (d : 1 -> 2) d _)".parse().unwrap();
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
            TheorySet::from_text_with_definitions(&source, Some(&j.parse().unwrap())).is_err(),
            "{j}"
        );
    }
    let source = format!("{source}\n(def syntax wrapper : 2 -> 1 = d)");
    assert!(
        TheorySet::from_text_with_definitions(&source, Some(&"(wrapper |-)".parse().unwrap()))
            .unwrap_err()
            .to_string()
            .contains("judgment depends")
    );
}
