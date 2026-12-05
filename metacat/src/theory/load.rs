//! Loader for the multi-theory syntax.
//!
//! This module performs the second phase after parsing:
//! - resolve each theory's syntax-category dependency;
//! - reject unknown bases and dependency cycles;
//! - interpret arrow type maps in the appropriate syntax category;
//! - interpret definitions against the completed local theory signature.
//!
//! The result is a resolved [`super::model::TheorySet`] whose theories are ready for
//! downstream checking and tooling.

use super::ast::{ExtensionsError, ParseRawError, RawTheoryArrow, RawTheorySet};
use super::graph::{GraphError, syntax_dependency_graph, topological_order};
use super::model::{
    DefinitionAuthorization, SignatureError, Term, Theory, TheoryArrow, TheoryId, TheorySet,
};
use super::nat::{NAT_THEORY_NAME, NatKey, NatObj};
use super::syntactic_definitions::{self, SyntacticDefinitionError};
use crate::finrel::{FinRelSignature, FinRelSignatureError, FinRelTerm};
use hexpr::{Hexpr, Operation, Signature, try_interpret};
use open_hypergraphs::category::Arrow;
use open_hypergraphs::lax::OpenHypergraph;
use std::collections::BTreeMap;
use std::path::PathBuf;

#[derive(Debug, thiserror::Error)]
pub enum LoadError {
    #[error(transparent)]
    SyntacticDefinition(#[from] SyntacticDefinitionError),
    #[error(transparent)]
    ParseRaw(#[from] ParseRawError),
    #[error(transparent)]
    Extensions(#[from] ExtensionsError),
    #[error(transparent)]
    Graph(#[from] GraphError),
    #[error("Failed to interpret nat syntax map for theory {theory}, arrow {arrow}: {source}")]
    NatInterpret {
        theory: TheoryId,
        arrow: Operation,
        #[source]
        source: hexpr::interpret::Error<std::num::ParseIntError>,
    },
    #[error("Failed to interpret syntax map for theory {theory}, arrow {arrow}: {source}")]
    SyntaxInterpret {
        theory: TheoryId,
        arrow: Operation,
        #[source]
        source: hexpr::interpret::Error<SignatureError>,
    },
    #[error("Failed to interpret definition for theory {theory}, arrow {arrow}: {source}")]
    DefinitionInterpret {
        theory: TheoryId,
        arrow: Operation,
        #[source]
        source: hexpr::interpret::Error<SignatureError>,
    },
    #[error("Arrow {arrow} in theory {theory} has more than one `dv` annotation")]
    DuplicateDvAnnotation { theory: TheoryId, arrow: Operation },
    #[error(
        "Failed to interpret admissible reachability for theory {theory}, arrow {arrow}: {source}"
    )]
    AdmissibleReachabilityInterpret {
        theory: TheoryId,
        arrow: Operation,
        #[source]
        source: hexpr::interpret::Error<FinRelSignatureError>,
    },
    #[error("Arrow {arrow} in theory {theory}: source and target maps must have same domain")]
    InvalidTypeMapDomain { theory: TheoryId, arrow: Operation },
}

impl TheorySet {
    /// Resolve a parsed raw theory set into a checked, interpreted [`TheorySet`].
    ///
    /// This is the entrypoint to use after running any source-to-source or raw
    /// AST elaboration passes.
    pub fn from_raw(raw: RawTheorySet) -> Result<Self, LoadError> {
        Self::from_raw_with_definitions(raw, None)
    }

    /// Resolve declarations with trusted judgment/formation pairs for `!definition`.
    /// Pass the used pairs to `check` or `dv_check` when checking these theories.
    pub fn from_raw_with_definitions(
        raw: RawTheorySet,
        allow_defs: Option<&[DefinitionAuthorization]>,
    ) -> Result<Self, LoadError> {
        resolve_raw_theory_set(raw, allow_defs)
    }

    /// Parse and resolve text with an optional authorization for `!definition`.
    pub fn from_text_with_definitions(
        text: &str,
        allow_defs: Option<&[DefinitionAuthorization]>,
    ) -> Result<Self, LoadError> {
        Self::from_raw_with_definitions(RawTheorySet::from_text(text)?, allow_defs)
    }

    /// Merge files before elaborating their syntactic definitions and resolving types.
    pub fn from_files_with_definitions<I>(
        paths: I,
        allow_defs: Option<&[DefinitionAuthorization]>,
    ) -> Result<Self, LoadError>
    where
        I: IntoIterator<Item = PathBuf>,
    {
        Self::from_raw_with_definitions(RawTheorySet::from_files(paths)?, allow_defs)
    }

    pub fn from_text(text: &str) -> Result<Self, LoadError> {
        let raw = RawTheorySet::from_text(text)?;
        Self::from_raw(raw)
    }

    pub fn from_file(path: PathBuf) -> Result<Self, LoadError> {
        let raw = RawTheorySet::from_file(path)?;
        Self::from_raw(raw)
    }

    /// Parse and merge multiple source strings before resolving theory references.
    ///
    /// This allows theories in one source string to refer to theories declared
    /// in another, as long as the merged raw theory set has no conflicts.
    pub fn from_texts<'a, I>(texts: I) -> Result<Self, LoadError>
    where
        I: IntoIterator<Item = &'a str>,
    {
        let raw = RawTheorySet::from_texts(texts)?;
        Self::from_raw(raw)
    }

    /// Parse and merge multiple files before resolving theory references.
    ///
    /// This allows theories in one file to refer to theories declared in
    /// another, as long as the merged raw theory set has no conflicts.
    pub fn from_files<I>(paths: I) -> Result<Self, LoadError>
    where
        I: IntoIterator<Item = PathBuf>,
    {
        let raw = RawTheorySet::from_files(paths)?;
        Self::from_raw(raw)
    }
}

fn resolve_raw_theory_set(
    raw: RawTheorySet,
    allow_defs: Option<&[DefinitionAuthorization]>,
) -> Result<TheorySet, LoadError> {
    let mut raw = raw.with_extensions()?;
    let syntactic_definitions = syntactic_definitions::declare_symbols(&mut raw, allow_defs)?;

    let syntax_bases = syntax_dependency_graph(&raw)?;
    let order = topological_order(&syntax_bases)?;
    let mut theories = BTreeMap::new();

    for theory_id in order {
        // Each theory is loaded only after its syntax theory has already been
        // inserted into `theories`, so user syntax maps can be interpreted
        // against the previously resolved base.
        let syntax = syntax_bases
            .get(&theory_id)
            .expect("resolved syntax base missing")
            .clone();

        let Some(raw_theory) = raw.theories.remove(&theory_id.0) else {
            // The builtin `nat` theory is injected into the environment but has
            // no raw source declaration and no finite arrow table.
            theories.insert(theory_id.clone(), Theory::Nat);
            continue;
        };

        // Retain only the definition names for the second pass, not another AST.
        let definitions: Vec<_> = raw_theory
            .arrows
            .values()
            .filter(|arrow| arrow.definition.is_some())
            .map(|arrow| arrow.name.clone())
            .collect();
        let mut arrows = BTreeMap::new();
        for raw_arrow in raw_theory.arrows.into_values() {
            let ar = interpret_admissible_reachability(&theory_id, &raw_arrow)?;
            let type_maps = interpret_type_maps(
                &theory_id,
                &raw_arrow.name,
                &syntax,
                &raw_arrow.type_maps,
                &theories,
            )?;
            arrows.insert(
                raw_arrow.name.clone(),
                TheoryArrow {
                    name: raw_arrow.name.clone(),
                    raw: raw_arrow,
                    type_maps,
                    ar,
                    definition: None,
                },
            );
        }

        let definition_authorizations =
            if let Some(definitions) = syntactic_definitions.get(&theory_id.0) {
                syntactic_definitions::elaborate_rules(
                    &mut arrows,
                    &theories[&syntax],
                    definitions,
                    allow_defs.unwrap_or_default(),
                )?
            } else {
                Vec::new()
            };

        let mut theory = Theory::Theory {
            syntax,
            arrows,
            definition_authorizations,
        };

        for name in definitions {
            let raw_arrow = &theory.get_arrow(&name).expect("missing local arrow").raw;
            if let Some(definition) = &raw_arrow.definition {
                let body = try_interpret(&theory.local_signature(), definition)
                    .map(|term| forget_labels(term))
                    .map_err(|source| LoadError::DefinitionInterpret {
                        theory: theory_id.clone(),
                        arrow: name.clone(),
                        source,
                    })?;
                theory
                    .arrows_mut()
                    .expect("user theory should have arrows")
                    .get_mut(&name)
                    .expect("missing local arrow")
                    .definition = Some(body);
            }
        }

        theories.insert(theory_id, theory);
    }

    let result = TheorySet { theories };
    syntactic_definitions::validate_dependencies(&result, &syntactic_definitions, allow_defs)?;
    Ok(result)
}

fn interpret_admissible_reachability(
    theory: &TheoryId,
    arrow: &RawTheoryArrow,
) -> Result<Option<FinRelTerm>, LoadError> {
    let mut annotations = arrow
        .annotations
        .iter()
        .filter_map(|(kind, value)| match kind {
            Hexpr::Operation(operation) if operation.as_str() == "dv" => Some(value),
            _ => None,
        });
    let Some(annotation) = annotations.next() else {
        return Ok(None);
    };
    if annotations.next().is_some() {
        return Err(LoadError::DuplicateDvAnnotation {
            theory: theory.clone(),
            arrow: arrow.name.clone(),
        });
    }

    try_interpret(&FinRelSignature, annotation)
        .map(forget_labels)
        .map(Some)
        .map_err(|source| LoadError::AdmissibleReachabilityInterpret {
            theory: theory.clone(),
            arrow: arrow.name.clone(),
            source,
        })
}

fn interpret_type_maps(
    theory: &TheoryId,
    arrow: &Operation,
    syntax: &TheoryId,
    type_maps: &(hexpr::Hexpr, hexpr::Hexpr),
    theories: &BTreeMap<TheoryId, Theory>,
) -> Result<(Term, Term), LoadError> {
    if is_builtin_nat(syntax) {
        // Normalize builtin nat notation before interpretation:
        // each numeral `n` is treated as shorthand for the n-fold tensor
        // `{1 ..n.. 1}`.
        // More precisely: Nat is assumed to have a definition `n` for each natural number n, which
        // is auto-expanded at interpretation time.
        let normalized = (
            normalize_nat_hexpr(&type_maps.0),
            normalize_nat_hexpr(&type_maps.1),
        );
        interpret_type_maps_with(
            &NatObj,
            &normalized,
            nat_key_to_operation,
            |source| LoadError::NatInterpret {
                theory: theory.clone(),
                arrow: arrow.clone(),
                source,
            },
            || LoadError::InvalidTypeMapDomain {
                theory: theory.clone(),
                arrow: arrow.clone(),
            },
        )
    } else {
        let base_theory = theories
            .get(syntax)
            .expect("base theory should be resolved first");
        let signature = base_theory.local_signature();
        interpret_type_maps_with(
            &signature,
            type_maps,
            std::convert::identity,
            |source| LoadError::SyntaxInterpret {
                theory: theory.clone(),
                arrow: arrow.clone(),
                source,
            },
            || LoadError::InvalidTypeMapDomain {
                theory: theory.clone(),
                arrow: arrow.clone(),
            },
        )
    }
}

fn normalize_nat_hexpr(hexpr: &Hexpr) -> Hexpr {
    match hexpr {
        Hexpr::Composition(parts) => {
            Hexpr::Composition(parts.iter().map(normalize_nat_hexpr).collect())
        }
        Hexpr::Tensor(parts) => Hexpr::Tensor(
            parts
                .iter()
                .flat_map(|part| match normalize_nat_hexpr(part) {
                    Hexpr::Tensor(inner) => inner,
                    other => vec![other],
                })
                .collect(),
        ),
        Hexpr::Frobenius { sources, targets } => Hexpr::Frobenius {
            sources: sources.clone(),
            targets: targets.clone(),
        },
        // Object annotations are not nat arrow expressions.
        Hexpr::Hole | Hexpr::Wire(_) => hexpr.clone(),
        Hexpr::Operation(op) => normalize_nat_operation(op),
    }
}

fn normalize_nat_operation(op: &Operation) -> Hexpr {
    match op.as_str().parse::<usize>() {
        Ok(0) => Hexpr::Tensor(vec![]),
        Ok(n) => Hexpr::Tensor((0..n).map(|_| nat_one_hexpr()).collect()),
        Err(_) => Hexpr::Operation(op.clone()),
    }
}

fn nat_one_hexpr() -> Hexpr {
    Hexpr::Operation(
        "1".parse()
            .expect("builtin nat numeral should parse as operation"),
    )
}

fn interpret_type_maps_with<S, F, E, I>(
    signature: &S,
    type_maps: &(hexpr::Hexpr, hexpr::Hexpr),
    map_edge: F,
    map_error: E,
    invalid_domain: I,
) -> Result<(Term, Term), LoadError>
where
    S: Signature<Obj = ()>,
    F: Fn(S::Arr) -> Operation + Copy,
    E: Fn(hexpr::interpret::Error<S::Error>) -> LoadError + Copy,
    I: Fn() -> LoadError + Copy,
{
    let source = try_interpret(signature, &type_maps.0)
        .map(forget_labels)
        .map(|term| term.map_edges(map_edge))
        .map_err(map_error)?;
    let target = try_interpret(signature, &type_maps.1)
        .map(forget_labels)
        .map(|term| term.map_edges(map_edge))
        .map_err(map_error)?;
    if source.source() != target.source() {
        return Err(invalid_domain());
    }
    Ok((source, target))
}

fn forget_labels<T, A>(f: OpenHypergraph<T, A>) -> OpenHypergraph<(), A> {
    f.map_nodes(|_| ())
}

fn is_builtin_nat(theory: &TheoryId) -> bool {
    theory.0.as_str() == NAT_THEORY_NAME
}

fn nat_key_to_operation(key: NatKey) -> Operation {
    key.0
        .to_string()
        .parse()
        .expect("decimal numeral should parse as hexpr operation")
}

impl Theory {
    fn arrows_mut(&mut self) -> Option<&mut BTreeMap<Operation, TheoryArrow>> {
        match self {
            Theory::Nat => None,
            Theory::Theory { arrows, .. } => Some(arrows),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::finrel::FinRelOp;

    #[test]
    fn loads_multiple_theories() -> Result<(), Box<dyn std::error::Error>> {
        let file = TheorySet::from_text(
            r#"
            (theory fol.syntax nat {
              (arr wff : 1 -> 1)
              (arr -> : 2 -> 1)
              (arr -. : 1 -> 1)
            })

            (theory fol.proof fol.syntax {
              (arr wn : wff -> (-. wff))
              (arr wi : {wff wff} -> (-> wff))
              (def win : {wff wff} -> (-> -. wff) = (wi wn))
            })
            "#,
        )?;

        let nat_id = TheoryId("nat".parse()?);
        let syntax_id = TheoryId("fol.syntax".parse()?);
        let proof_id = TheoryId("fol.proof".parse()?);

        let nat = file.theories.get(&nat_id).unwrap();
        let syntax = file.theories.get(&syntax_id).unwrap();
        let proof = file.theories.get(&proof_id).unwrap();

        assert!(matches!(nat, Theory::Nat));
        assert!(
            matches!(syntax, Theory::Theory { syntax: id, arrows, .. } if *id == nat_id && arrows.len() == 3)
        );
        assert!(
            matches!(proof, Theory::Theory { syntax: id, arrows, .. } if *id == syntax_id && arrows.len() == 3)
        );
        assert!(
            matches!(proof, Theory::Theory { arrows, .. } if arrows.values().any(|arrow| arrow.definition.is_some()))
        );
        Ok(())
    }

    #[test]
    fn moves_raw_definitions_and_resolves_forward_references()
    -> Result<(), Box<dyn std::error::Error>> {
        let raw = RawTheorySet::from_text(
            r#"
            (theory syntax nat {
              (arr wff : 1 -> 1)
            })
            (theory proof syntax {
              (def first (metadata :) : wff -> wff = later)
              (arr identity : wff -> wff)
            })
            (def proof later : wff -> wff = identity)
            "#,
        )?;
        let proof_name = "proof".parse()?;
        let first_name = "first".parse()?;
        let first = &raw.theories[&proof_name].arrows[&first_name];
        let Hexpr::Operation(definition) = first.definition.as_ref().unwrap() else {
            panic!("expected operation");
        };
        // A surviving name allocation demonstrates that loading moved the AST.
        let name_ptr = definition.as_str().as_ptr();
        let expected = first.clone();
        let loaded = TheorySet::from_raw(raw)?;
        let proof = &loaded.theories[&TheoryId(proof_name)];
        let first = proof.get_arrow(&first_name).unwrap();
        assert_eq!(first.raw.annotations, expected.annotations);
        assert_eq!(first.raw.type_maps, expected.type_maps);
        assert_eq!(first.raw.definition, expected.definition);
        let Hexpr::Operation(definition) = first.raw.definition.as_ref().unwrap() else {
            panic!("expected operation");
        };
        assert_eq!(definition.as_str().as_ptr(), name_ptr);
        assert_eq!(
            first.definition.as_ref().unwrap().hypergraph.edges,
            vec!["later".parse()?]
        );
        let later = proof.get_arrow(&"later".parse()?).unwrap();
        assert_eq!(
            later.definition.as_ref().unwrap().hypergraph.edges,
            vec!["identity".parse()?]
        );
        Ok(())
    }

    #[test]
    fn interprets_dv_annotations() -> Result<(), Box<dyn std::error::Error>> {
        let file = TheorySet::from_text(
            r#"
            (theory annotated nat {
              (arr constrained (metadata :) (dv (del sel)) : 1 -> 1)
              (arr plain : 1 -> 1)
            })
            "#,
        )?;

        let theory_id = TheoryId("annotated".parse()?);
        let Theory::Theory { arrows, .. } = file.theories.get(&theory_id).unwrap() else {
            panic!("expected user theory");
        };
        let constrained = &arrows[&"constrained".parse()?];
        let ar = constrained.ar.as_ref().unwrap();

        assert_eq!(ar.sources.len(), 1);
        assert_eq!(ar.targets.len(), 1);
        assert_eq!(ar.hypergraph.edges, vec![FinRelOp::Del, FinRelOp::Sel]);
        assert_eq!(constrained.raw.annotations.len(), 2);
        assert!(arrows[&"plain".parse()?].ar.is_none());
        Ok(())
    }

    #[test]
    fn rejects_invalid_dv_annotations() -> Result<(), Box<dyn std::error::Error>> {
        let error = TheorySet::from_text(
            r#"
            (theory invalid nat {
              (arr bad (dv unknown) : 1 -> 1)
            })
            "#,
        )
        .unwrap_err();

        assert!(matches!(
            error,
            LoadError::AdmissibleReachabilityInterpret { .. }
        ));
        Ok(())
    }

    #[test]
    fn rejects_duplicate_dv_annotations() -> Result<(), Box<dyn std::error::Error>> {
        let error = TheorySet::from_text(
            r#"
            (theory invalid nat {
              (arr bad (dv del) (dv sel) : 1 -> 1)
            })
            "#,
        )
        .unwrap_err();

        assert!(matches!(error, LoadError::DuplicateDvAnnotation { .. }));
        Ok(())
    }

    #[test]
    fn loads_from_multiple_texts() -> Result<(), Box<dyn std::error::Error>> {
        let file = TheorySet::from_texts([
            r#"
            (theory fol.syntax nat {
              (arr wff : 1 -> 1)
              (arr -> : 2 -> 1)
            })
            "#,
            r#"
            (theory fol.proof fol.syntax {
              (arr wi : {wff wff} -> (-> wff))
            })
            "#,
        ])?;

        let syntax_id = TheoryId("fol.syntax".parse()?);
        let proof_id = TheoryId("fol.proof".parse()?);
        assert!(matches!(
            file.theories.get(&proof_id),
            Some(Theory::Theory { syntax, arrows, .. }) if *syntax == syntax_id && arrows.len() == 1
        ));
        Ok(())
    }

    #[test]
    fn expands_nat_numerals_to_tensors_of_one() -> Result<(), Box<dyn std::error::Error>> {
        let file = TheorySet::from_text(
            r#"
            (theory smol.syntax nat {
              (arr -> : 2 -> 1)
            })
            "#,
        )?;

        let theory_id = TheoryId("smol.syntax".parse()?);
        let Theory::Theory { arrows, .. } = file.theories.get(&theory_id).unwrap() else {
            panic!("expected user theory");
        };
        let arrow = arrows.get(&"->".parse()?).unwrap();

        assert_eq!(
            arrow.type_maps.0.hypergraph.edges,
            vec!["1".parse()?, "1".parse()?]
        );
        assert_eq!(arrow.type_maps.1.hypergraph.edges, vec!["1".parse()?]);

        Ok(())
    }

    #[test]
    fn rejects_dependency_cycles() -> Result<(), Box<dyn std::error::Error>> {
        let err = TheorySet::from_text(
            r#"
            (theory a b {
              (arr f : 1 -> 1)
            })
            (theory b a {
              (arr g : f -> f)
            })
            "#,
        )
        .unwrap_err();

        assert!(matches!(err, LoadError::Graph(GraphError::SyntaxCycle(_))));
        Ok(())
    }

    #[test]
    fn rejects_unknown_syntax_base() -> Result<(), Box<dyn std::error::Error>> {
        let err = TheorySet::from_text(
            r#"
            (theory a missing {
              (arr f : 1 -> 1)
            })
            "#,
        )
        .unwrap_err();

        assert!(matches!(
            err,
            LoadError::Graph(GraphError::UnknownSyntaxCategory { .. })
        ));
        Ok(())
    }
}
