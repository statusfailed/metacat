//! Elaborate `!definition` into a syntax generator and authorized proof rules.
//!
//! The application is validated as a projection followed by the new generator.
//! Two copies of the body share public inputs and have separate hidden inputs;
//! the authorized judgment turns them into the rule's justification premise.
//! An optional formation wrapper also yields a rule from formation of the body
//! to formation of the application, retaining the premise for hidden inputs.
//! This module does not prove that premise or choose a logical equivalence.

use super::ast::{RawSyntacticDefinition, RawTheoryArrow, RawTheorySet};
use super::{DefinitionAuthorization, Term, Theory, TheoryArrow, TheoryId, TheorySet};
use crate::finrel::{FinRelSignature, FinRelTerm, FiniteRelation};
use hexpr::{Hexpr, LVar, Operation, try_interpret};
use open_hypergraphs::lax::NodeId;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, thiserror::Error)]
#[error("Syntactic definition {definition}: {reason}")]
pub struct SyntacticDefinitionError {
    pub definition: Operation,
    pub reason: String,
}

type Definitions = BTreeMap<Operation, Vec<RawSyntacticDefinition>>;

fn error(name: &Operation, reason: impl Into<String>) -> SyntacticDefinitionError {
    SyntacticDefinitionError {
        definition: name.clone(),
        reason: reason.into(),
    }
}

/// Select a trusted pair by its judgment annotation; a unique pair is implicit.
fn authorization<'a>(
    definition: &RawSyntacticDefinition,
    allowed: &'a [DefinitionAuthorization],
) -> Result<&'a DefinitionAuthorization, SyntacticDefinitionError> {
    let name = &definition.name;
    if allowed.is_empty() {
        return Err(error(
            name,
            "requires an authorized judgment hexpr (--allow-defs)",
        ));
    }
    let mut selectors = definition
        .annotations
        .iter()
        .filter(|(kind, _)| *kind == op("judgment"));
    let selector = selectors.next().map(|(_, value)| value);
    if selectors.next().is_some() {
        return Err(error(name, "more than one `judgment` annotation"));
    }
    let mut candidates = allowed
        .iter()
        .filter(|pair| selector.is_none_or(|j| j == &pair.judgment));
    let selected = candidates
        .next()
        .ok_or_else(|| error(name, "judgment is not authorized"))?;
    if candidates.any(|pair| pair != selected) {
        return Err(error(
            name,
            if selector.is_none() {
                "multiple authorizations: select one with (judgment <hexpr>)"
            } else {
                "judgment has conflicting authorized formation wrappers"
            },
        ));
    }
    Ok(selected)
}

/// Register all syntax generators before interpreting any theory's type maps.
pub(super) fn declare_symbols(
    raw: &mut RawTheorySet,
    allowed: Option<&[DefinitionAuthorization]>,
) -> Result<Definitions, SyntacticDefinitionError> {
    let definitions: Definitions = raw
        .theories
        .iter_mut()
        .filter_map(|(name, theory)| {
            (!theory.syntactic_definitions.is_empty()).then(|| {
                (
                    name.clone(),
                    std::mem::take(&mut theory.syntactic_definitions),
                )
            })
        })
        .collect();
    for (theory, declarations) in &definitions {
        let syntax = raw.theories[theory].syntax_category.clone();
        for declaration in declarations {
            authorization(declaration, allowed.unwrap_or_default())?;
            let base = raw
                .theories
                .get_mut(&syntax)
                .ok_or_else(|| error(&declaration.name, "requires a declared syntax theory"))?;
            if base.arrows.contains_key(&declaration.name) {
                return Err(error(
                    &declaration.name,
                    format!("symbol already declared in {syntax}"),
                ));
            }
            base.arrows.insert(
                declaration.name.clone(),
                RawTheoryArrow {
                    name: declaration.name.clone(),
                    annotations: Vec::new(),
                    type_maps: declaration.type_maps.clone(),
                    definition: None,
                },
            );
        }
    }
    Ok(definitions)
}

/// Build both rules from the same validated graphs, context, and DV conditions.
pub(super) fn elaborate_rules(
    arrows: &mut BTreeMap<Operation, TheoryArrow>,
    syntax: &Theory,
    definitions: &[RawSyntacticDefinition],
    allowed: &[DefinitionAuthorization],
) -> Result<Vec<DefinitionAuthorization>, SyntacticDefinitionError> {
    let mut used = Vec::new();
    for definition in definitions {
        let name = &definition.name;
        // Profiles are maps in the syntax theory's base, which need not be nat.
        // The resolved target boundaries determine the symbol's port counts.
        let symbol = syntax
            .get_arrow(name)
            .expect("registered definition symbol");
        if symbol.type_maps.1.targets.len() != 1 {
            return Err(error(name, "declared symbol must have exactly one output"));
        }
        let arity = symbol.type_maps.0.targets.len();
        let selected = authorization(definition, allowed)?;
        let j = interpret(syntax, &selected.judgment, name)?;
        if j.sources.len() != 2 || j.targets.len() != 1 {
            return Err(error(name, "authorized judgment must have shape 2 -> 1"));
        }
        validate_term(&j, name)?;
        let formation = selected
            .formation
            .as_ref()
            .map(|expression| {
                let w = interpret(syntax, expression, name)?;
                if w.sources.len() != 1 || w.targets.len() != 1 {
                    return Err(error(name, "authorized formation must have shape 1 -> 1"));
                }
                validate_term(&w, name)?;
                Ok(w)
            })
            .transpose()?;
        let application = interpret(syntax, &definition.application, name)?;
        let public = projection(&application, definition, arity)?;
        let body = interpret(syntax, &definition.body, name)?;
        let n = application.sources.len();
        if body.sources.len() != n || body.targets.len() != 1 {
            return Err(error(
                name,
                "application and body must both have shape n -> 1 with the same n",
            ));
        }
        validate_term(&body, name)?;

        let hidden: Vec<_> = (0..n).filter(|i| !public.contains(i)).collect();
        let (bare, annotation) = admissible_reachability(definition, n, hidden.len())?;
        // Original bare inputs, then fresh auxiliary inputs, then original
        // compound inputs. Only the auxiliary copies are unconditionally bare.
        let context = n + hidden.len();
        let first: Vec<_> = (0..n)
            .map(|i| if i < bare { i } else { i + hidden.len() })
            .collect();
        let mut second = first.clone();
        for (i, &input) in hidden.iter().enumerate() {
            second[input] = bare + i;
        }
        let premise = pair(context, &first, &second, &body, &body, &j);
        let conclusion = pair(context, &first, &first, &application, &body, &j);
        let mut rules = vec![(format!("df-{name}"), (premise, conclusion))];
        if let Some(w) = formation {
            let target = in_context(context, &first, &application)
                .lax_compose(&w)
                .unwrap();
            let source = if hidden.is_empty() {
                in_context(context, &first, &body).lax_compose(&w).unwrap()
            } else {
                // The first body's output feeds both W and J; the auxiliary
                // body feeds only J. Build this sharing in the graph itself.
                let mut wiring = Term::identity(vec![(); 2]);
                wiring.targets = vec![NodeId(0), NodeId(0), NodeId(1)];
                let wrappers = wiring.lax_compose(&w.tensor(&j)).unwrap();
                pair(context, &first, &second, &body, &body, &wrappers)
            };
            rules.push((format!("wf-{name}"), (source, target)));
        }
        // Reject all name collisions before installing either generated rule.
        for (rule, _) in &rules {
            if arrows.contains_key(&rule.parse::<Operation>().expect("prefixed operation name")) {
                return Err(error(
                    name,
                    format!("generated rule {rule} already declared"),
                ));
            }
        }
        let mut annotations: Vec<_> = definition
            .annotations
            .iter()
            .filter(|(kind, _)| *kind != op("dv") && *kind != op("judgment"))
            .cloned()
            .collect();
        let ar = annotation.map(|(expression, term)| {
            annotations.push((op("dv"), expression));
            term
        });
        for (rule, (mut source, mut target)) in rules {
            source.quotient().expect("generated type map");
            target.quotient().expect("generated type map");
            let rule: Operation = rule.parse().expect("prefixed operation name");
            arrows.insert(
                rule.clone(),
                TheoryArrow {
                    raw: RawTheoryArrow {
                        name: rule.clone(),
                        annotations: annotations.clone(),
                        type_maps: (render_term(&source), render_term(&target)),
                        definition: None,
                    },
                    name: rule,
                    type_maps: (source, target),
                    ar: ar.clone(),
                    definition: None,
                },
            );
        }
        if !used.contains(selected) {
            used.push(selected.clone());
        }
    }
    Ok(used)
}

/// Lift the user's permissions and intersect with auxiliary-variable freshness.
/// In B + H' + C order, this keeps the original rows and adds zero rows for H'.
fn admissible_reachability(
    definition: &RawSyntacticDefinition,
    context: usize,
    hidden: usize,
) -> Result<(usize, Option<(Hexpr, FinRelTerm)>), SyntacticDefinitionError> {
    let mut annotations = definition
        .annotations
        .iter()
        .filter(|(kind, _)| *kind == op("dv"));
    let annotation = annotations.next();
    if annotations.next().is_some() {
        return Err(error(&definition.name, "more than one `dv` annotation"));
    }
    let user = if let Some((_, expression)) = annotation {
        let term = try_interpret(&FinRelSignature, expression)
            .map_err(|e| error(&definition.name, e.to_string()))?
            .map_nodes(|_| ());
        if term.sources.len() + term.targets.len() != context {
            return Err(error(
                &definition.name,
                "DV annotation's arity plus coarity must equal the original context size",
            ));
        }
        FiniteRelation::from_term(&term).map_err(|e| error(&definition.name, e.to_string()))?
    } else {
        if hidden == 0 {
            return Ok((0, None));
        }
        FiniteRelation::empty(0, context)
    };
    let mut combined = FiniteRelation::empty(user.source() + hidden, user.target());
    for (i, row) in user.rows().iter().enumerate() {
        for (j, &allowed) in row.iter().enumerate() {
            if allowed {
                combined.insert(i, j);
            }
        }
    }
    let expression = relation_hexpr(&combined);
    let term = try_interpret(&FinRelSignature, &expression)
        .expect("generated FinRel expression")
        .map_nodes(|_| ());
    Ok((user.source(), Some((expression, term))))
}

/// Express each relation column as a merge of its permitted source wires.
fn relation_hexpr(relation: &FiniteRelation) -> Hexpr {
    let variables = variables(relation.source());
    let mut parts = vec![Hexpr::Frobenius {
        sources: variables.clone(),
        targets: Vec::new(),
    }];
    for j in 0..relation.target() {
        let inputs: Vec<_> = (0..relation.source())
            .filter(|&i| relation.contains(i, j))
            .map(|i| variables[i].clone())
            .collect();
        parts.push(Hexpr::Composition(vec![
            Hexpr::Frobenius {
                sources: Vec::new(),
                targets: inputs.clone(),
            },
            merge(inputs.len()),
        ]));
    }
    Hexpr::Tensor(parts)
}

fn merge(n: usize) -> Hexpr {
    match n {
        0 => op("sel"),
        1 => Hexpr::Hole,
        _ => Hexpr::Composition(vec![
            Hexpr::Tensor(vec![merge(n / 2), merge(n - n / 2)]),
            op("sup"),
        ]),
    }
}

fn interpret(
    syntax: &Theory,
    expression: &Hexpr,
    name: &Operation,
) -> Result<Term, SyntacticDefinitionError> {
    let mut term = try_interpret(&syntax.local_signature(), expression)
        .map_err(|e| error(name, e.to_string()))?
        .map_nodes(|_| ());
    term.quotient()
        .map_err(|_| error(name, "invalid graph quotient"))?;
    Ok(term)
}

/// Read argument positions from graph incidence, independently of bracket names.
fn projection(
    application: &Term,
    definition: &RawSyntacticDefinition,
    arity: usize,
) -> Result<Vec<usize>, SyntacticDefinitionError> {
    let invalid = || {
        error(
            &definition.name,
            "application must be a projection selecting distinct context inputs, followed by the declared symbol",
        )
    };
    if application.hypergraph.edges != [definition.name.clone()]
        || application.targets.len() != 1
        || application.hypergraph.nodes.len() != application.sources.len() + 1
    {
        return Err(invalid());
    }
    let edge = &application.hypergraph.adjacency[0];
    if edge.sources.len() != arity
        || edge.targets != application.targets
        || application.sources.contains(&application.targets[0])
    {
        return Err(invalid());
    }
    let distinct: BTreeSet<_> = application.sources.iter().map(|node| node.0).collect();
    if distinct.len() != application.sources.len() {
        return Err(invalid());
    }
    let public: Vec<_> = edge
        .sources
        .iter()
        .map(|node| {
            application
                .sources
                .iter()
                .position(|input| input == node)
                .ok_or_else(invalid)
        })
        .collect::<Result<_, _>>()?;
    if public.iter().collect::<BTreeSet<_>>().len() != public.len() {
        return Err(invalid());
    }
    Ok(public)
}

/// Terms may share outputs, but every node has exactly one origin and no cycles.
fn validate_term(term: &Term, name: &Operation) -> Result<(), SyntacticDefinitionError> {
    let mut origins = vec![0usize; term.hypergraph.nodes.len()];
    for node in term.sources.iter().chain(
        term.hypergraph
            .adjacency
            .iter()
            .flat_map(|edge| &edge.targets),
    ) {
        origins[node.0] += 1;
    }
    if origins.iter().any(|&count| count != 1) || !term.clone().to_strict().is_acyclic() {
        return Err(error(
            name,
            "body, judgment and formation must be acyclic term graphs: each node originates at one input or constructor output",
        ));
    }
    Ok(())
}

/// Wire two graphs into the same context without conflating their internal nodes.
fn pair(
    context: usize,
    left_inputs: &[usize],
    right_inputs: &[usize],
    left: &Term,
    right: &Term,
    judgment: &Term,
) -> Term {
    // Compose interpreted graphs, never raw hexprs: bracket names are scoped to
    // an entire hexpr, so textual copies would identify their hidden nodes.
    let inputs: Vec<_> = left_inputs.iter().chain(right_inputs).copied().collect();
    let mut graph = in_context(context, &inputs, &left.tensor(right))
        .lax_compose(judgment)
        .unwrap();
    graph.quotient().expect("composition of valid term graphs");
    graph
}

/// Embed a term's inputs at specified positions in the generated context.
fn in_context(context: usize, inputs: &[usize], term: &Term) -> Term {
    let mut wiring = Term::identity(vec![(); context]);
    wiring.targets = inputs.iter().map(|&i| NodeId(i)).collect();
    wiring
        .lax_compose(term)
        .expect("context wiring matches term inputs")
}

/// Render graph incidence for diagnostics; names are only local node indices.
fn render_term(term: &Term) -> Hexpr {
    let variables = variables(term.hypergraph.nodes.len());
    let wire = |sources: &[NodeId], targets: &[NodeId]| Hexpr::Frobenius {
        sources: sources.iter().map(|n| variables[n.0].clone()).collect(),
        targets: targets.iter().map(|n| variables[n.0].clone()).collect(),
    };
    let mut parts = vec![wire(&term.sources, &[])];
    for (op, edge) in term.hypergraph.edges.iter().zip(&term.hypergraph.adjacency) {
        parts.push(Hexpr::Composition(vec![
            wire(&[], &edge.sources),
            Hexpr::Operation(op.clone()),
            wire(&edge.targets, &[]),
        ]));
    }
    parts.push(wire(&[], &term.targets));
    Hexpr::Tensor(parts)
}

fn variables(count: usize) -> Vec<LVar> {
    (0..count)
        .map(|i| format!("v{i}").parse().expect("positional wiring label"))
        .collect()
}

fn op(name: &str) -> Hexpr {
    Hexpr::Operation(name.parse().expect("operation name"))
}

/// Include both ordinary syntax definitions and macro bodies in the dependency DAG.
/// Trusted judgments and formation wrappers may not depend on new macro symbols.
pub(super) fn validate_dependencies(
    theories: &TheorySet,
    definitions: &Definitions,
    allowed: Option<&[DefinitionAuthorization]>,
) -> Result<(), SyntacticDefinitionError> {
    let mut by_syntax: BTreeMap<&TheoryId, Vec<&RawSyntacticDefinition>> = BTreeMap::new();
    for (proof, declarations) in definitions {
        let Theory::Theory { syntax, .. } = &theories.theories[&TheoryId(proof.clone())] else {
            unreachable!()
        };
        by_syntax.entry(syntax).or_default().extend(declarations);
    }
    for (syntax_id, declarations) in by_syntax {
        let syntax = &theories.theories[syntax_id];
        let Theory::Theory { arrows, .. } = syntax else {
            unreachable!()
        };
        let mut dependencies: BTreeMap<_, BTreeSet<_>> = arrows
            .iter()
            .map(|(name, arrow)| {
                (
                    name.clone(),
                    arrow
                        .definition
                        .iter()
                        .flat_map(|body| body.hypergraph.edges.iter().cloned())
                        .collect(),
                )
            })
            .collect();
        let defined: BTreeSet<_> = declarations.iter().map(|d| d.name.clone()).collect();
        for declaration in &declarations {
            dependencies.insert(
                declaration.name.clone(),
                interpret(syntax, &declaration.body, &declaration.name)?
                    .hypergraph
                    .edges
                    .into_iter()
                    .collect(),
            );
        }
        let mut pending = Vec::new();
        for declaration in &declarations {
            let selected = authorization(declaration, allowed.unwrap_or_default())?;
            for wrapper in std::iter::once(&selected.judgment).chain(selected.formation.iter()) {
                pending.extend(
                    interpret(syntax, wrapper, &declaration.name)?
                        .hypergraph
                        .edges,
                );
            }
        }
        let mut seen = BTreeSet::new();
        while let Some(op) = pending.pop() {
            if !seen.insert(op.clone()) {
                continue;
            }
            if defined.contains(&op) {
                return Err(error(
                    &op,
                    "authorized judgment or formation depends on a newly defined symbol",
                ));
            }
            if let Some(next) = dependencies.get(&op) {
                pending.extend(next.iter().cloned());
            }
        }
        // Kahn's algorithm also catches cycles through an ordinary syntax def.
        let mut reverse: BTreeMap<Operation, Vec<Operation>> = BTreeMap::new();
        let mut counts = BTreeMap::new();
        for (name, deps) in &dependencies {
            counts.insert(name.clone(), deps.len());
            for dep in deps {
                reverse.entry(dep.clone()).or_default().push(name.clone());
            }
        }
        let mut ready: Vec<_> = counts
            .iter()
            .filter(|(_, n)| **n == 0)
            .map(|(name, _)| name.clone())
            .collect();
        while let Some(op) = ready.pop() {
            if let Some(users) = reverse.get(&op) {
                for user in users {
                    let count = counts.get_mut(user).expect("known dependent");
                    *count -= 1;
                    if *count == 0 {
                        ready.push(user.clone());
                    }
                }
            }
        }
        if let Some((name, _)) = counts.iter().find(|(_, n)| **n != 0) {
            return Err(error(name, "cyclic syntax-definition dependency"));
        }
    }
    Ok(())
}
