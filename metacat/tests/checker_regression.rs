use metacat::check::{CheckResult, Error, check};
use metacat::theory::{Theory, TheoryId, TheorySet};

fn assert_identity_substitution(result: &CheckResult) {
    assert_eq!(result.generator_metavariables.len(), 1);
    let mapping = &result.generator_metavariables[0].mapping.table.0;
    assert_eq!(mapping.len(), result.phi.sources.len());
    for (&internal, boundary) in mapping.iter().zip(&result.phi.sources) {
        assert_eq!(
            result.saturation.table.0[internal], result.saturation.table.0[boundary.0],
            "the generator's argument must match the corresponding boundary variable"
        );
    }
}

#[test]
fn typed_wire_identity_checks() -> Result<(), Box<dyn std::error::Error>> {
    let theories = TheorySet::from_text(
        r#"
        (theory typed.syntax nat {
          (arr carrier : ^One -> ^One)
        })

        (theory typed.proof typed.syntax {
          (arr typed-id : ^A -> ^A)
          (def typed-id-proof : ^A -> ^A = [x^A])
        })
        "#,
    )?;

    let proof_id = TheoryId("typed.proof".parse()?);
    let proof_theory = theories.theories.get(&proof_id).unwrap();
    let Theory::Theory { arrows, .. } = proof_theory else {
        panic!("expected proof theory");
    };
    let proof = arrows.get(&"typed-id-proof".parse()?).unwrap();
    let mut definition = proof.definition.clone().unwrap();

    let result = check(
        proof_theory,
        proof.type_maps.0.clone(),
        proof.type_maps.1.clone(),
        &mut definition,
        None,
    );
    assert!(
        result.is_ok(),
        "typed-wire identity should check: {result:?}"
    );
    assert!(result.unwrap().proof_classes().is_injective());

    Ok(())
}

#[test]
fn self_typed_generator_checks() -> Result<(), Box<dyn std::error::Error>> {
    let theories = TheorySet::from_text(
        r#"
        (theory syntax nat {
          (arr wff : 1 -> 1)
          (arr -. : 1 -> 1)
        })

        (theory proof syntax {
          (arr wn : wff -> (-. wff))
          (def wn-self : wff -> (-. wff) = wn)
        })
        "#,
    )?;

    let proof_id = TheoryId("proof".parse()?);
    let proof_theory = theories.theories.get(&proof_id).unwrap();
    let Theory::Theory { arrows, .. } = proof_theory else {
        panic!("expected proof theory");
    };
    let proof = arrows.get(&"wn-self".parse()?).unwrap();
    let mut definition = proof.definition.clone().unwrap();

    let result = check(
        proof_theory,
        proof.type_maps.0.clone(),
        proof.type_maps.1.clone(),
        &mut definition,
        None,
    )?;
    assert!(result.proof_classes().is_injective());

    Ok(())
}

// Appendix B: a generator is valid at its own declared type even when that
// type retains only the first output of a multi-output syntax operation.
// See metacategories/paper/appendix-discussion.tex; the substitution is identity.
#[test]
fn projected_output_generator_checks_its_own_type() -> Result<(), Box<dyn std::error::Error>> {
    let theories = TheorySet::from_text(
        r#"
        (theory syntax nat {
          (arr f : 1 -> 2)
        })

        (theory proof syntax {
          (arr g
            : [x.]
            -> ([x] f [a b.a]))

          (def counterexample
            : [x.]
            -> ([x] f [a b.a])
            = g)
        })
        "#,
    )?;
    let proof_id = TheoryId("proof".parse()?);
    let proof_theory = theories.theories.get(&proof_id).unwrap();
    let proof = proof_theory.get_arrow(&"counterexample".parse()?).unwrap();
    let mut definition = proof.definition.clone().unwrap();

    let result = check(
        proof_theory,
        proof.type_maps.0.clone(),
        proof.type_maps.1.clone(),
        &mut definition,
        None,
    );
    assert!(
        result.is_ok(),
        "a generator must check at its own declared type with a projected syntax output: {result:?}"
    );
    assert_identity_substitution(&result.unwrap());

    Ok(())
}

#[test]
fn later_projected_output_recovers_every_argument() -> Result<(), Box<dyn std::error::Error>> {
    let theories = TheorySet::from_text(
        r#"
        (theory syntax nat {
          (arr f : 3 -> 3)
        })
        (theory proof syntax {
          (arr g : [x y z.] -> ([x y z] f [a b c.c]))
          (def projected : [x y z.] -> ([x y z] f [a b c.c]) = g)
        })
        "#,
    )?;
    let theory = &theories.theories[&TheoryId("proof".parse()?)];
    let proof = theory.get_arrow(&"projected".parse()?).unwrap();
    let result = check(
        theory,
        proof.type_maps.0.clone(),
        proof.type_maps.1.clone(),
        &mut proof.definition.clone().unwrap(),
        None,
    )?;
    assert_identity_substitution(&result);
    Ok(())
}

#[test]
fn projected_output_merges_preserve_rejection_checks() -> Result<(), Box<dyn std::error::Error>> {
    let theories = TheorySet::from_text(
        r#"
        (theory syntax nat {
          (arr f : 1 -> 2)
          (arr h : 1 -> 1)
          (arr constant : 0 -> 1)
        })
        (theory proof syntax {
          (def boundary-collision
            : ([x y.x] f [a b.a]) -> ([x y.y] f [a b.a]) = _)
          (def headed-boundary
            : ([x] f [a b.a]) -> ([x.] constant f [a b.a]) = _)
          (def occurs-cycle
            : ([x] f [a b.a]) -> ([x] h f [a b.a]) = _)
          (def constructor-clash
            : ([x] h f [a b.a]) -> ([x.] constant f [a b.a]) = _)
          (def different-output-positions
            : ([x y.x] f [a b.a]) -> ([x y.y] f [a b.b]) = _)
        })
        "#,
    )?;
    let theory = &theories.theories[&TheoryId("proof".parse()?)];
    for name in [
        "boundary-collision",
        "headed-boundary",
        "occurs-cycle",
        "constructor-clash",
        "different-output-positions",
    ] {
        let proof = theory.get_arrow(&name.parse()?).unwrap();
        let error = check(
            theory,
            proof.type_maps.0.clone(),
            proof.type_maps.1.clone(),
            &mut proof.definition.clone().unwrap(),
            None,
        )
        .expect_err(name);
        assert!(
            matches!(
                (name, &error),
                ("boundary-collision", Error::BoundaryCollision { .. })
                    | ("headed-boundary", Error::HeadedBoundary { .. })
                    | ("occurs-cycle", Error::OccursCheck { .. })
                    | ("constructor-clash", Error::DefinitionClash { .. })
                    | ("different-output-positions", Error::DefinitionClash { .. })
            ),
            "{name}: {error:?}"
        );
    }
    Ok(())
}

#[test]
fn zero_output_syntax_preserves_distinct_boundary_inputs() -> Result<(), Box<dyn std::error::Error>>
{
    let theories = TheorySet::from_text(
        r#"
        (theory syntax nat {
          (arr sink : 1 -> 0)
        })
        (theory proof syntax {
          (def sink-components : ([x y] {sink sink}) -> [x y.] = {})
        })
        "#,
    )?;
    let theory = &theories.theories[&TheoryId("proof".parse()?)];
    let proof = theory.get_arrow(&"sink-components".parse()?).unwrap();
    check(
        theory,
        proof.type_maps.0.clone(),
        proof.type_maps.1.clone(),
        &mut proof.definition.clone().unwrap(),
        None,
    )?;
    Ok(())
}
