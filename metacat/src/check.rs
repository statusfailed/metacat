use crate::definition_cycles::validate_definition_cycles;
use crate::path::{GeneratorMetavariables, PathFunctor};
use crate::saturation::{SaturationError, wire_saturation};
use crate::theory::{DefinitionAuthorization, Term, Theory};
use crate::union_find::UnionFind;
use hexpr::Operation;
use open_hypergraphs::array::vec::VecArray;
use open_hypergraphs::category::{Arrow, Spider};
use open_hypergraphs::lax::OpenHypergraph;
use open_hypergraphs::strict::vec::FiniteFunction;
use thiserror::Error;

pub use crate::path::CheckGraph;

/// The graph and node maps computed for `Φ(path(p; s, t))` while checking a
/// derivation.
#[derive(Debug, Clone, PartialEq)]
pub struct CheckResult {
    /// The graph representing `Φ(path(p; s, t))`.
    pub phi: CheckGraph,
    /// The quotient `V(Φ(path(p; s, t))) → V(Φ(path(p; s, t)))/σ`.
    pub saturation: FiniteFunction,
    /// The witness from proof nodes to vertices of `Φ(path(p; s, t))`.
    pub proof_nodes: FiniteFunction,
    /// Each generator occurrence's map `M_g → V(Φ(path(p; s, t)))`.
    pub generator_metavariables: Vec<GeneratorMetavariables>,
}

impl CheckResult {
    /// Map each node of the checked proof to its wire-saturation class.
    pub fn proof_classes(&self) -> FiniteFunction {
        self.proof_nodes
            .compose(&self.saturation)
            .expect("a check result's node maps have compatible boundaries")
    }
}

#[derive(Debug, Error)]
pub enum Error {
    #[error("Syntactic definitions require the judgment/formation pairs used during loading")]
    DefinitionAuthorization,
    #[error("Type maps had invalid arity/coarity")]
    InvalidTypeMaps,
    #[error("Unable to quotient graph {0:?}")]
    InvalidQuotient(FiniteFunction),
    #[error("Proof graph is not monogamous")]
    NonMonogamousProof,
    #[error("Proof graph contains a directed cycle")]
    CyclicProof,
    #[error("Definition dependency cycle involving {operation}")]
    CyclicDefinition { operation: Operation },
    #[error("Path morphism has different source and target boundary arities")]
    BoundaryArityMismatch,
    #[error("Boundary position {boundary} has unequal source and target images")]
    BoundaryMismatch { boundary: usize },
    #[error("Boundary metavariables {first} and {second} were identified")]
    BoundaryCollision { first: usize, second: usize },
    #[error("Boundary metavariable {boundary} has a constructor definition")]
    HeadedBoundary { boundary: usize },
    #[error("Node class {class} contains inconsistent node labels")]
    InconsistentNodeLabels { class: usize },
    #[error("Node class {class} has conflicting constructor definitions")]
    DefinitionClash { class: usize },
    #[error("Node class {class} fails the occurs check")]
    OccursCheck { class: usize },
}

impl From<SaturationError> for Error {
    /// Expose malformed saturation input through the checker's type-map error.
    fn from(_: SaturationError) -> Self {
        Self::InvalidTypeMaps
    }
}

/// Check a first-order derivation and return its saturated path witness.
///
/// The proof graph must be monogamous and acyclic. This restriction does not
/// apply to its syntax/type maps, which may share nodes.
/// Transitively referenced definitions must also have acyclic dependencies.
/// `allow_defs` must include each judgment/formation pair used during loading.
/// As with other rules, their DV conditions are enforced by `dv_check`.
///
/// [`CheckResult::proof_classes`] transports wire saturation back to the nodes
/// of `arrow`, allowing callers to enforce application-specific restrictions
/// on which proof nodes may be identified.
pub fn check(
    theory: &Theory,
    source: Term,
    target: Term,
    arrow: &mut Term,
    allow_defs: Option<&[DefinitionAuthorization]>,
) -> Result<CheckResult, Error> {
    if let Theory::Theory {
        definition_authorizations,
        ..
    } = theory
        && !definition_authorizations
            .iter()
            .all(|used| allow_defs.unwrap_or_default().contains(used))
    {
        return Err(Error::DefinitionAuthorization);
    }
    arrow.quotient().map_err(Error::InvalidQuotient)?;
    validate_proof_shapes(theory, arrow)?;
    validate_proof_structure(arrow)?;
    validate_definition_cycles(theory, arrow)?;
    let mapped = PathFunctor::new(theory)
        .map_arrow_with_metavariables(arrow)
        .ok_or(Error::InvalidTypeMaps)?;
    let (path, path_quotient, mapped_proof_offset) = compose_path(source, target, mapped.graph)?;
    let mut arrow_nodes =
        transport_mapping(&mapped.proof_nodes, mapped_proof_offset, &path_quotient)?;

    let (phi, closure_quotient) = frobenius_closure(path)?;
    transport_nodes(&mut arrow_nodes, &closure_quotient)?;
    let mut generator_metavariables = mapped.generator_metavariables;
    for generator in &mut generator_metavariables {
        let mut nodes = transport_mapping(&generator.mapping, mapped_proof_offset, &path_quotient)?;
        transport_nodes(&mut nodes, &closure_quotient)?;
        generator.mapping = FiniteFunction::new(VecArray(nodes), phi.hypergraph.nodes.len())
            .expect("transported metavariables should belong to Φ(path(p; s, t))");
    }

    let mut relation = wire_saturation(&phi)?;
    let saturation = quotient_mapping(&mut relation, phi.hypergraph.nodes.len());
    validate(&phi, &saturation)?;
    let proof_nodes = FiniteFunction::new(VecArray(arrow_nodes), phi.hypergraph.nodes.len())
        .expect("transported proof nodes should belong to Φ(path(p; s, t))");

    Ok(CheckResult {
        phi,
        saturation,
        proof_nodes,
        generator_metavariables,
    })
}

/// Require an acyclic monogamous proof before applying `Path`, which forgets
/// proof-edge direction and cannot detect invalid proof wiring afterwards.
fn validate_proof_structure(arrow: &Term) -> Result<(), Error> {
    let proof = arrow.clone().to_strict();
    if !proof.is_monogamous() {
        return Err(Error::NonMonogamousProof);
    }
    if !proof.is_acyclic() {
        return Err(Error::CyclicProof);
    }
    Ok(())
}

/// Fallible, validating wrapper that applies `PathFunctor` to a proof term.
pub fn map_proof(theory: &Theory, mut arrow: Term) -> Result<CheckGraph, Error> {
    arrow.quotient().map_err(Error::InvalidQuotient)?;
    validate_proof_shapes(theory, &arrow)?;
    PathFunctor::new(theory)
        .map_arrow_with_metavariables(&arrow)
        .map(|image| image.graph)
        .ok_or(Error::InvalidTypeMaps)
}

/// Defensive preflight before applying `Path`: check each proof edge's arity
/// and coarity against its declaration, and ensure the type legs share an apex.
fn validate_proof_shapes(theory: &Theory, arrow: &Term) -> Result<(), Error> {
    for (operation, edge) in arrow
        .hypergraph
        .edges
        .iter()
        .zip(&arrow.hypergraph.adjacency)
    {
        let Some(declaration) = theory.get_arrow(operation) else {
            return Err(Error::InvalidTypeMaps);
        };
        let (source_map, target_map) = &declaration.type_maps;
        if edge.sources.len() != source_map.targets.len()
            || edge.targets.len() != target_map.targets.len()
            || source_map.sources.len() != target_map.sources.len()
        {
            return Err(Error::InvalidTypeMaps);
        }
    }
    Ok(())
}

/// Construct `path(p; s, t) = s ; Path(p) ; t†`.
pub fn path(theory: &Theory, source: Term, target: Term, arrow: Term) -> Result<CheckGraph, Error> {
    let mapped_proof = map_proof(theory, arrow)?;
    compose_path(source, target, mapped_proof).map(|(path, _, _)| path)
}

/// Construct the graph representing `Φ(path(p; s, t))`.
pub fn check_graph(
    theory: &Theory,
    source: Term,
    target: Term,
    arrow: Term,
) -> Result<CheckGraph, Error> {
    frobenius_closure(path(theory, source, target, arrow)?).map(|(graph, _)| graph)
}

/// Form `s ; Path(p) ; t†`, retaining the quotient and proof offset needed to
/// transport proof-node witnesses into the resulting path.
fn compose_path(
    mut source: Term,
    mut target: Term,
    mapped_proof: CheckGraph,
) -> Result<(CheckGraph, FiniteFunction, usize), Error> {
    source.quotient().map_err(Error::InvalidQuotient)?;
    target.quotient().map_err(Error::InvalidQuotient)?;

    let mapped_proof_offset = source.hypergraph.nodes.len();
    let mut path = source
        .lax_compose(&mapped_proof)
        .and_then(|path| path.lax_compose(&target.dagger()))
        .ok_or(Error::InvalidTypeMaps)?;
    let quotient = path.quotient().map_err(Error::InvalidQuotient)?;
    Ok((path, quotient, mapped_proof_offset))
}

/// In a hypergraph category, `delta ; (f tensor id) ; mu` is represented by
/// identifying corresponding source and target interface nodes of `f`.
fn frobenius_closure(mut path: CheckGraph) -> Result<(CheckGraph, FiniteFunction), Error> {
    if path.sources.len() != path.targets.len() {
        return Err(Error::BoundaryArityMismatch);
    }

    for (source, target) in path.sources.clone().into_iter().zip(path.targets.clone()) {
        path.unify(source, target);
    }
    let quotient = path.quotient().map_err(Error::InvalidQuotient)?;
    Ok((path, quotient))
}

/// Shift a mapped-proof node map into `path(p; s, t)`, then transport it
/// through the path's structural quotient.
fn transport_mapping(
    mapping: &FiniteFunction,
    mapped_proof_offset: usize,
    quotient: &FiniteFunction,
) -> Result<Vec<usize>, Error> {
    let mut nodes = Vec::with_capacity(mapping.table.0.len());
    for &mapped_node in &mapping.table.0 {
        let composed_node = mapped_proof_offset + mapped_node;
        let Some(&quotiented_node) = quotient.table.0.get(composed_node) else {
            return Err(Error::InvalidTypeMaps);
        };
        nodes.push(quotiented_node);
    }
    Ok(nodes)
}

/// Transport already-located nodes through a subsequent graph quotient.
fn transport_nodes(nodes: &mut [usize], quotient: &FiniteFunction) -> Result<(), Error> {
    for node in nodes {
        let Some(&image) = quotient.table.0.get(*node) else {
            return Err(Error::InvalidTypeMaps);
        };
        *node = image;
    }
    Ok(())
}

/// Convert union-find representatives into a compact quotient map.
fn quotient_mapping(relation: &mut UnionFind, node_count: usize) -> FiniteFunction {
    // Representatives are node indices. Assign compact class numbers on first
    // encounter, without searching the classes already seen for every node.
    let mut classes = vec![usize::MAX; node_count];
    let mut class_count = 0;
    let table = (0..node_count)
        .map(|node| {
            let representative = relation.find(node);
            if classes[representative] == usize::MAX {
                classes[representative] = class_count;
                class_count += 1;
            }
            classes[representative]
        })
        .collect();

    FiniteFunction::new(VecArray(table), class_count)
        .expect("induced wire saturation should be a finite function")
}

#[derive(Clone, Copy)]
struct DefinitionWitness {
    edge: usize,
    output: usize,
}

/// Check that each saturated class has at most one constructor definition,
/// recording only whether the class is headed for the boundary condition.
fn check_consistency<O: Eq>(
    graph: &OpenHypergraph<O, Operation>,
    saturation: &FiniteFunction,
) -> Result<Vec<bool>, Error> {
    let mut labels: Vec<Option<&O>> = (0..saturation.target).map(|_| None).collect();
    for (node, label) in graph.hypergraph.nodes.iter().enumerate() {
        let class = saturation.table.0[node];
        match labels[class] {
            Some(known) if known != label => {
                return Err(Error::InconsistentNodeLabels { class });
            }
            Some(_) => {}
            None => labels[class] = Some(label),
        }
    }

    let mut witnesses = vec![None; saturation.target];
    for (edge, adjacency) in graph.hypergraph.adjacency.iter().enumerate() {
        for (output, node) in adjacency.targets.iter().enumerate() {
            let class = saturation.table.0[node.0];
            let candidate = DefinitionWitness { edge, output };
            match witnesses[class] {
                None => witnesses[class] = Some(candidate),
                Some(known) if same_definition(known, candidate, graph, saturation) => {}
                Some(_) => return Err(Error::DefinitionClash { class }),
            }
        }
    }

    Ok(witnesses
        .into_iter()
        .map(|witness| witness.is_some())
        .collect())
}

/// Compare constructor definitions through their saturated argument classes.
fn same_definition<O>(
    left: DefinitionWitness,
    right: DefinitionWitness,
    graph: &OpenHypergraph<O, Operation>,
    saturation: &FiniteFunction,
) -> bool {
    let left_edge = &graph.hypergraph.adjacency[left.edge];
    let right_edge = &graph.hypergraph.adjacency[right.edge];
    graph.hypergraph.edges[left.edge] == graph.hypergraph.edges[right.edge]
        && left.output == right.output
        && left_edge.targets.len() == right_edge.targets.len()
        && left_edge.sources.len() == right_edge.sources.len()
        && left_edge
            .sources
            .iter()
            .zip(&right_edge.sources)
            .all(|(left_source, right_source)| {
                saturation.table.0[left_source.0] == saturation.table.0[right_source.0]
            })
}

/// Check the saturated graph's consistency, well-foundedness, and the three
/// boundary conditions characterizing an identity morphism.
fn validate(graph: &CheckGraph, saturation: &FiniteFunction) -> Result<(), Error> {
    if graph.sources.len() != graph.targets.len() {
        return Err(Error::BoundaryArityMismatch);
    }

    let headed = check_consistency(graph, saturation)?;
    check_well_founded(graph, saturation)?;

    let mut boundary_classes = Vec::with_capacity(graph.sources.len());
    for (boundary, (source, target)) in graph.sources.iter().zip(&graph.targets).enumerate() {
        let source_class = saturation.table.0[source.0];
        let target_class = saturation.table.0[target.0];
        if source_class != target_class {
            return Err(Error::BoundaryMismatch { boundary });
        }
        if let Some(first) = boundary_classes
            .iter()
            .position(|other| *other == source_class)
        {
            return Err(Error::BoundaryCollision {
                first,
                second: boundary,
            });
        }
        if headed[source_class] {
            return Err(Error::HeadedBoundary { boundary });
        }
        boundary_classes.push(source_class);
    }

    Ok(())
}

/// Perform the occurs check by requiring the saturated classes' directed
/// constructor-dependency graph to be acyclic.
fn check_well_founded(graph: &CheckGraph, saturation: &FiniteFunction) -> Result<(), Error> {
    let class_count = saturation.target;
    let mut adjacency = vec![Vec::new(); class_count];
    let mut indegree = vec![0usize; class_count];

    for edge in &graph.hypergraph.adjacency {
        for source in &edge.sources {
            let source_class = saturation.table.0[source.0];
            for target in &edge.targets {
                let target_class = saturation.table.0[target.0];
                adjacency[source_class].push(target_class);
                indegree[target_class] += 1;
            }
        }
    }

    let mut stack: Vec<usize> = indegree
        .iter()
        .enumerate()
        .filter_map(|(class, degree)| (*degree == 0).then_some(class))
        .collect();
    let mut visited = 0;

    while let Some(class) = stack.pop() {
        visited += 1;
        for &target in &adjacency[class] {
            indegree[target] -= 1;
            if indegree[target] == 0 {
                stack.push(target);
            }
        }
    }

    if visited != class_count {
        // Every class left by Kahn's algorithm has an incoming edge from
        // another remaining class. Following those predecessors must enter a
        // cycle, so the reported class really does satisfy reach(C, C), rather
        // than merely lying downstream of a cycle.
        let is_remaining = |class: usize| indegree[class] > 0;
        let mut predecessor = vec![None; class_count];
        for source in (0..class_count).filter(|&class| is_remaining(class)) {
            for &target in &adjacency[source] {
                if is_remaining(target) {
                    predecessor[target] = Some(source);
                }
            }
        }

        let mut class = (0..class_count)
            .find(|&class| is_remaining(class))
            .expect("an unvisited class should remain after detecting a cycle");
        for _ in 0..class_count {
            class = predecessor[class]
                .expect("every remaining class should have a remaining predecessor");
        }
        return Err(Error::OccursCheck { class });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::theory::{TheoryId, TheorySet};
    use open_hypergraphs::lax::NodeId;
    use open_hypergraphs::lax::functor::Functor;

    fn operation(name: &str) -> Operation {
        name.parse().expect("valid operation")
    }

    fn node(graph: &mut CheckGraph) -> NodeId {
        graph.new_node(())
    }

    fn saturation_of(graph: &CheckGraph) -> FiniteFunction {
        let mut relation = wire_saturation(graph).expect("valid saturation");
        quotient_mapping(&mut relation, graph.hypergraph.nodes.len())
    }

    #[test]
    fn consistency_allows_repeated_definitions() {
        let mut graph = CheckGraph::empty();
        let input = node(&mut graph);
        let output = node(&mut graph);
        graph.new_edge(operation("f"), ([input], [output]));
        graph.new_edge(operation("f"), ([input], [output]));
        let saturation = saturation_of(&graph);

        check_consistency(&graph, &saturation).expect("repeated definitions are consistent");
    }

    #[test]
    fn consistency_waits_for_projected_output_arguments_to_saturate() {
        let mut graph = CheckGraph::empty();
        let left_input = node(&mut graph);
        let right_input = node(&mut graph);
        let shared_output = node(&mut graph);
        let left_output = node(&mut graph);
        let right_output = node(&mut graph);
        graph.new_edge(operation("f"), ([left_input], [shared_output, left_output]));
        graph.new_edge(
            operation("f"),
            ([right_input], [shared_output, right_output]),
        );
        let size = graph.hypergraph.nodes.len();
        let unsaturated = FiniteFunction::new(VecArray((0..size).collect()), size).unwrap();
        assert!(matches!(
            check_consistency(&graph, &unsaturated),
            Err(Error::DefinitionClash { .. })
        ));
        let saturation = saturation_of(&graph);
        assert_eq!(
            saturation.table.0[left_input.0],
            saturation.table.0[right_input.0]
        );
        check_consistency(&graph, &saturation).expect("saturation resolves the argument mismatch");
    }

    #[test]
    fn consistency_rejects_conflicting_heads() {
        let mut graph = CheckGraph::empty();
        let input = node(&mut graph);
        let output = node(&mut graph);
        graph.new_edge(operation("f"), ([input], [output]));
        graph.new_edge(operation("g"), ([input], [output]));
        let saturation = saturation_of(&graph);

        assert!(matches!(
            check_consistency(&graph, &saturation),
            Err(Error::DefinitionClash { .. })
        ));
    }

    #[test]
    fn consistency_rejects_distinct_node_labels() {
        let mut graph = OpenHypergraph::<&str, Operation>::empty();
        graph.new_node("left");
        graph.new_node("right");
        let saturation = FiniteFunction::new(VecArray(vec![0, 0]), 1).unwrap();

        assert!(matches!(
            check_consistency(&graph, &saturation),
            Err(Error::InconsistentNodeLabels { .. })
        ));
    }

    #[test]
    fn backward_merges_expose_node_label_clashes() {
        let mut graph = OpenHypergraph::<&str, Operation>::empty();
        let left = graph.new_node("left");
        let right = graph.new_node("right");
        let shared = graph.new_node("output");
        let other_left = graph.new_node("output");
        let other_right = graph.new_node("output");
        graph.new_edge(operation("f"), ([left], [shared, other_left]));
        graph.new_edge(operation("f"), ([right], [shared, other_right]));
        let mut relation = wire_saturation(&graph).unwrap();
        let saturation = quotient_mapping(&mut relation, graph.hypergraph.nodes.len());

        assert!(matches!(
            check_consistency(&graph, &saturation),
            Err(Error::InconsistentNodeLabels { .. })
        ));
    }

    #[test]
    fn compact_dagger_only_swaps_interfaces() {
        let mut graph = CheckGraph::empty();
        let source = node(&mut graph);
        let target = node(&mut graph);
        graph.new_edge(operation("f"), ([source], [target]));
        graph.sources = vec![source];
        graph.targets = vec![target];

        let dagger = graph.dagger();

        assert_eq!(dagger.sources, vec![target]);
        assert_eq!(dagger.targets, vec![source]);
        assert_eq!(dagger.hypergraph, graph.hypergraph);
    }

    #[test]
    fn path_functor_maps_a_generator_to_its_span_path() {
        let theories = TheorySet::from_text(
            r#"
            (theory syntax nat {
              (arr wff : 1 -> 1)
              (arr -. : 1 -> 1)
            })

            (theory proof syntax {
              (arr wn : wff -> (-. wff))
            })
            "#,
        )
        .unwrap();
        let proof = theories
            .theories
            .get(&TheoryId(operation("proof")))
            .unwrap();
        let generator = proof.get_arrow(&operation("wn")).unwrap();

        let mapped = PathFunctor::new(proof).map_operation(&operation("wn"), &[()], &[()]);
        let expected = generator
            .type_maps
            .0
            .dagger()
            .compose(&generator.type_maps.1)
            .unwrap();

        assert_eq!(mapped, expected);
    }

    #[test]
    fn malformed_proof_edge_shape_returns_an_error() {
        let theories = TheorySet::from_text(
            r#"
            (theory syntax nat {
              (arr wff : 1 -> 1)
            })

            (theory proof syntax {
              (arr g : wff -> wff)
            })
            "#,
        )
        .unwrap();
        let proof = theories
            .theories
            .get(&TheoryId(operation("proof")))
            .unwrap();
        let malformed = Term::singleton(operation("g"), vec![], vec![()]);

        assert!(matches!(
            map_proof(proof, malformed),
            Err(Error::InvalidTypeMaps)
        ));
    }

    #[test]
    fn frobenius_closure_identifies_corresponding_boundaries() {
        let mut graph = CheckGraph::empty();
        let source = node(&mut graph);
        let target = node(&mut graph);
        graph.sources = vec![source];
        graph.targets = vec![target];

        let (phi, quotient) = frobenius_closure(graph).expect("valid closure");

        assert_eq!(phi.sources, phi.targets);
        assert_eq!(quotient.table.0[source.0], quotient.table.0[target.0]);
    }

    #[test]
    fn frobenius_closure_matches_the_explicit_spider_composite() {
        let path = CheckGraph::singleton(operation("f"), vec![()], vec![()]);
        let split = CheckGraph::spider(
            FiniteFunction::new(VecArray(vec![0]), 1).unwrap(),
            FiniteFunction::new(VecArray(vec![0, 0]), 1).unwrap(),
            vec![()],
        )
        .unwrap();
        let merge = CheckGraph::spider(
            FiniteFunction::new(VecArray(vec![0, 0]), 1).unwrap(),
            FiniteFunction::new(VecArray(vec![0]), 1).unwrap(),
            vec![()],
        )
        .unwrap();
        let identity = CheckGraph::identity(vec![()]);
        let mut explicit = split
            .compose(&path.tensor(&identity))
            .and_then(|graph| graph.compose(&merge))
            .unwrap();
        explicit.quotient().unwrap();

        let (implicit, _) = frobenius_closure(path).expect("valid closure");

        assert_eq!(implicit, explicit);
    }

    #[test]
    fn occurs_check_rejects_a_self_loop() {
        let mut graph = CheckGraph::empty();
        let cyclic = node(&mut graph);
        graph.new_edge(operation("f"), ([cyclic], [cyclic]));
        let saturation = saturation_of(&graph);

        assert!(matches!(
            check_well_founded(&graph, &saturation),
            Err(Error::OccursCheck { .. })
        ));
    }

    #[test]
    fn occurs_check_rejects_a_longer_cycle() {
        let mut graph = CheckGraph::empty();
        let first = node(&mut graph);
        let second = node(&mut graph);
        graph.new_edge(operation("f"), ([first], [second]));
        graph.new_edge(operation("g"), ([second], [first]));
        let saturation = saturation_of(&graph);

        assert!(matches!(
            check_well_founded(&graph, &saturation),
            Err(Error::OccursCheck { .. })
        ));
    }

    #[test]
    fn occurs_check_reports_a_class_on_the_cycle() {
        let mut graph = CheckGraph::empty();
        let downstream = node(&mut graph);
        let first = node(&mut graph);
        let second = node(&mut graph);
        graph.new_edge(operation("f"), ([first], [second]));
        graph.new_edge(operation("g"), ([second], [first]));
        graph.new_edge(operation("h"), ([second], [downstream]));
        let saturation = saturation_of(&graph);

        let Err(Error::OccursCheck { class }) = check_well_founded(&graph, &saturation) else {
            panic!("expected an occurs-check failure");
        };
        assert!(class == first.0 || class == second.0);
    }

    #[test]
    fn boundary_must_be_head_free() {
        let mut graph = CheckGraph::empty();
        let input = node(&mut graph);
        let boundary = node(&mut graph);
        graph.new_edge(operation("f"), ([input], [boundary]));
        graph.sources = vec![boundary];
        graph.targets = vec![boundary];
        let saturation = saturation_of(&graph);

        assert!(matches!(
            validate(&graph, &saturation),
            Err(Error::HeadedBoundary { .. })
        ));
    }

    #[test]
    fn boundary_images_must_be_equal() {
        let mut graph = CheckGraph::empty();
        let source = node(&mut graph);
        let target = node(&mut graph);
        graph.sources = vec![source];
        graph.targets = vec![target];
        let saturation = saturation_of(&graph);

        assert!(matches!(
            validate(&graph, &saturation),
            Err(Error::BoundaryMismatch { .. })
        ));
    }

    #[test]
    fn boundary_map_must_be_injective() {
        let mut graph = CheckGraph::empty();
        let boundary = node(&mut graph);
        graph.sources = vec![boundary, boundary];
        graph.targets = vec![boundary, boundary];
        let saturation = saturation_of(&graph);

        assert!(matches!(
            validate(&graph, &saturation),
            Err(Error::BoundaryCollision {
                first: 0,
                second: 1
            })
        ));
    }

    #[test]
    fn quotient_mapping_compacts_union_find_classes() {
        let mut relation = UnionFind::new(4);
        relation.union(0, 2);

        let mapping = quotient_mapping(&mut relation, 4);

        assert_eq!(mapping.table.0, vec![0, 1, 0, 2]);
        assert_eq!(mapping.target, 3);
    }
}
