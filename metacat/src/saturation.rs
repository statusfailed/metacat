//! Fixed-point computation of the wire-saturation relation.
//!
//! Equally labelled edges propagate node equivalence in both directions:
//! equal source tuples identify target tuples; one equal corresponding output
//! identifies the entire source tuples. Output positions remain distinct.

use crate::union_find::UnionFind;
use hexpr::Operation;
use open_hypergraphs::lax::OpenHypergraph;
use std::collections::{BTreeMap, btree_map::Entry};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SaturationError {
    InconsistentEdgeShape,
}

/// Compute the wire-saturation relation
pub(crate) fn wire_saturation<O>(
    graph: &OpenHypergraph<O, Operation>,
) -> Result<UnionFind, SaturationError> {
    validate_edge_shapes(graph)?;
    // Intern labels once so each propagation pass compares integers, not strings.
    let operation_ids: Vec<usize> = {
        let mut ids = BTreeMap::new();
        graph
            .hypergraph
            .edges
            .iter()
            .map(|operation| {
                let next_id = ids.len();
                *ids.entry(operation).or_insert(next_id)
            })
            .collect()
    };
    let mut relation = UnionFind::new(graph.hypergraph.nodes.len());

    loop {
        let mut changed = propagate_equal_sources(graph, &operation_ids, &mut relation);
        changed |= propagate_equal_outputs(graph, &operation_ids, &mut relation);
        if !changed {
            return Ok(relation);
        }
    }
}

fn validate_edge_shapes<O>(graph: &OpenHypergraph<O, Operation>) -> Result<(), SaturationError> {
    let mut shapes: BTreeMap<&Operation, (usize, usize)> = BTreeMap::new();
    for (operation, edge) in graph
        .hypergraph
        .edges
        .iter()
        .zip(&graph.hypergraph.adjacency)
    {
        let shape = (edge.sources.len(), edge.targets.len());
        if shapes
            .insert(operation, shape)
            .is_some_and(|known| known != shape)
        {
            return Err(SaturationError::InconsistentEdgeShape);
        }
    }
    Ok(())
}

fn propagate_equal_sources<O>(
    graph: &OpenHypergraph<O, Operation>,
    operation_ids: &[usize],
    relation: &mut UnionFind,
) -> bool {
    let mut groups: BTreeMap<(usize, Vec<usize>), usize> = BTreeMap::new();
    let mut changed = false;

    for (edge_id, &operation_id) in operation_ids.iter().enumerate() {
        let edge = &graph.hypergraph.adjacency[edge_id];
        let signature = edge
            .sources
            .iter()
            .map(|node| relation.find(node.0))
            .collect();
        match groups.entry((operation_id, signature)) {
            Entry::Occupied(entry) => {
                let representative = &graph.hypergraph.adjacency[*entry.get()];
                for (left, right) in representative.targets.iter().zip(&edge.targets) {
                    changed |= relation.union(left.0, right.0);
                }
            }
            Entry::Vacant(entry) => {
                entry.insert(edge_id);
            }
        }
    }

    changed
}

/// Treat each (generator, output position) as an injective constructor head.
/// Rebuild groups each round because unions may change their target classes.
fn propagate_equal_outputs<O>(
    graph: &OpenHypergraph<O, Operation>,
    operation_ids: &[usize],
    relation: &mut UnionFind,
) -> bool {
    let mut groups: BTreeMap<(usize, usize, usize), usize> = BTreeMap::new();
    let mut changed = false;

    for (edge_id, &operation_id) in operation_ids.iter().enumerate() {
        let edge = &graph.hypergraph.adjacency[edge_id];
        for (output, target) in edge.targets.iter().enumerate() {
            let key = (operation_id, output, relation.find(target.0));
            match groups.entry(key) {
                Entry::Occupied(entry) => {
                    let representative = &graph.hypergraph.adjacency[*entry.get()];
                    for (left, right) in representative.sources.iter().zip(&edge.sources) {
                        changed |= relation.union(left.0, right.0);
                    }
                }
                Entry::Vacant(entry) => {
                    entry.insert(edge_id);
                }
            }
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use open_hypergraphs::lax::NodeId;

    type TestGraph = OpenHypergraph<(), Operation>;

    fn operation(name: &str) -> Operation {
        name.parse().expect("valid operation")
    }

    fn node(graph: &mut TestGraph) -> NodeId {
        graph.new_node(())
    }

    fn relation_matrix(relation: &mut UnionFind, len: usize) -> Vec<Vec<bool>> {
        (0..len)
            .map(|left| {
                (0..len)
                    .map(|right| relation.equivalent(left, right))
                    .collect()
            })
            .collect()
    }

    fn reference_wire_saturation(graph: &TestGraph) -> Result<UnionFind, SaturationError> {
        validate_edge_shapes(graph)?;
        let mut relation = UnionFind::new(graph.hypergraph.nodes.len());
        loop {
            let mut changed = false;
            for left_id in 0..graph.hypergraph.edges.len() {
                for right_id in left_id + 1..graph.hypergraph.edges.len() {
                    if graph.hypergraph.edges[left_id] != graph.hypergraph.edges[right_id] {
                        continue;
                    }
                    let left = &graph.hypergraph.adjacency[left_id];
                    let right = &graph.hypergraph.adjacency[right_id];
                    if left
                        .sources
                        .iter()
                        .zip(&right.sources)
                        .all(|(left, right)| relation.equivalent(left.0, right.0))
                    {
                        for (left, right) in left.targets.iter().zip(&right.targets) {
                            changed |= relation.union(left.0, right.0);
                        }
                    }
                    if left
                        .targets
                        .iter()
                        .zip(&right.targets)
                        .any(|(left, right)| relation.equivalent(left.0, right.0))
                    {
                        for (left, right) in left.sources.iter().zip(&right.sources) {
                            changed |= relation.union(left.0, right.0);
                        }
                    }
                }
            }
            if !changed {
                return Ok(relation);
            }
        }
    }

    #[test]
    fn saturates_from_sources_to_targets() {
        let mut graph = TestGraph::empty();
        let shared = node(&mut graph);
        let left = node(&mut graph);
        let right = node(&mut graph);
        graph.new_edge(operation("f"), ([shared], [left]));
        graph.new_edge(operation("f"), ([shared], [right]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(left.0, right.0));
    }

    #[test]
    fn saturates_from_targets_to_sources() {
        let mut graph = TestGraph::empty();
        let left = node(&mut graph);
        let right = node(&mut graph);
        let shared = node(&mut graph);
        graph.new_edge(operation("f"), ([left], [shared]));
        graph.new_edge(operation("f"), ([right], [shared]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(left.0, right.0));
    }

    #[test]
    fn saturation_requires_every_premise_port() {
        let mut graph = TestGraph::empty();
        let shared = node(&mut graph);
        let left_input = node(&mut graph);
        let right_input = node(&mut graph);
        let left_output = node(&mut graph);
        let right_output = node(&mut graph);
        graph.new_edge(operation("f"), ([shared, left_input], [left_output]));
        graph.new_edge(operation("f"), ([shared, right_input], [right_output]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(!relation.equivalent(left_output.0, right_output.0));
    }

    #[test]
    fn backward_saturation_uses_one_corresponding_target_port() {
        let mut graph = TestGraph::empty();
        let left_input = node(&mut graph);
        let right_input = node(&mut graph);
        let shared = node(&mut graph);
        let left_output = node(&mut graph);
        let right_output = node(&mut graph);
        graph.new_edge(operation("f"), ([left_input], [shared, left_output]));
        graph.new_edge(operation("f"), ([right_input], [shared, right_output]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(left_input.0, right_input.0));
        assert!(relation.equivalent(left_output.0, right_output.0));
    }

    #[test]
    fn later_output_match_unifies_all_inputs_and_then_remaining_outputs() {
        let mut graph = TestGraph::empty();
        let left_inputs: Vec<_> = (0..3).map(|_| node(&mut graph)).collect();
        let right_inputs: Vec<_> = (0..3).map(|_| node(&mut graph)).collect();
        let left_outputs: Vec<_> = (0..2).map(|_| node(&mut graph)).collect();
        let right_outputs: Vec<_> = (0..2).map(|_| node(&mut graph)).collect();
        let shared = node(&mut graph);
        graph.new_edge(
            operation("f"),
            (
                left_inputs.clone(),
                [left_outputs[0], left_outputs[1], shared],
            ),
        );
        graph.new_edge(
            operation("f"),
            (
                right_inputs.clone(),
                [right_outputs[0], right_outputs[1], shared],
            ),
        );

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        for (left, right) in left_inputs.iter().zip(&right_inputs) {
            assert!(relation.equivalent(left.0, right.0));
        }
        for (left, right) in left_outputs.iter().zip(&right_outputs) {
            assert!(relation.equivalent(left.0, right.0));
        }
        assert!(!relation.equivalent(left_inputs[0].0, left_inputs[1].0));
    }

    #[test]
    fn backward_saturation_requires_the_same_output_position() {
        let mut graph = TestGraph::empty();
        let left = node(&mut graph);
        let right = node(&mut graph);
        let shared = node(&mut graph);
        let other_left = node(&mut graph);
        let other_right = node(&mut graph);
        graph.new_edge(operation("f"), ([left], [shared, other_left]));
        graph.new_edge(operation("f"), ([right], [other_right, shared]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(!relation.equivalent(left.0, right.0));
        assert!(!relation.equivalent(other_left.0, other_right.0));
    }

    #[test]
    fn backward_saturation_requires_the_same_generator() {
        let mut graph = TestGraph::empty();
        let left = node(&mut graph);
        let right = node(&mut graph);
        let shared = node(&mut graph);
        graph.new_edge(operation("f"), ([left], [shared]));
        graph.new_edge(operation("g"), ([right], [shared]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(!relation.equivalent(left.0, right.0));
    }

    #[test]
    fn saturation_unifies_every_conclusion_port() {
        let mut graph = TestGraph::empty();
        let shared = node(&mut graph);
        let left_first = node(&mut graph);
        let left_second = node(&mut graph);
        let right_first = node(&mut graph);
        let right_second = node(&mut graph);
        graph.new_edge(operation("f"), ([shared], [left_first, left_second]));
        graph.new_edge(operation("f"), ([shared], [right_first, right_second]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(left_first.0, right_first.0));
        assert!(relation.equivalent(left_second.0, right_second.0));
    }

    #[test]
    fn saturation_runs_to_a_fixed_point() {
        let mut graph = TestGraph::empty();
        let shared = node(&mut graph);
        let middle_left = node(&mut graph);
        let middle_right = node(&mut graph);
        let output_left = node(&mut graph);
        let output_right = node(&mut graph);
        graph.new_edge(operation("f"), ([shared], [middle_left]));
        graph.new_edge(operation("f"), ([shared], [middle_right]));
        graph.new_edge(operation("g"), ([middle_left], [output_left]));
        graph.new_edge(operation("g"), ([middle_right], [output_right]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(output_left.0, output_right.0));
    }

    #[test]
    fn nullary_edges_with_the_same_label_saturate() {
        let mut graph = TestGraph::empty();
        let left = node(&mut graph);
        let right = node(&mut graph);
        graph.new_edge(operation("constant"), ([], [left]));
        graph.new_edge(operation("constant"), ([], [right]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(left.0, right.0));
    }

    #[test]
    fn zero_coarity_edges_do_not_saturate_their_sources() {
        let mut graph = TestGraph::empty();
        let left = node(&mut graph);
        let right = node(&mut graph);
        graph.new_edge(operation("sink"), ([left], []));
        graph.new_edge(operation("sink"), ([right], []));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(!relation.equivalent(left.0, right.0));
    }

    #[test]
    fn equal_labels_must_have_equal_shapes() {
        let mut graph = TestGraph::empty();
        let first = node(&mut graph);
        let second = node(&mut graph);
        graph.new_edge(operation("f"), ([], [first]));
        graph.new_edge(operation("f"), ([first], [second]));

        assert!(matches!(
            wire_saturation(&graph),
            Err(SaturationError::InconsistentEdgeShape)
        ));
    }

    #[test]
    fn different_edge_labels_do_not_saturate() {
        let mut graph = TestGraph::empty();
        let shared = node(&mut graph);
        let left = node(&mut graph);
        let right = node(&mut graph);
        graph.new_edge(operation("f"), ([shared], [left]));
        graph.new_edge(operation("g"), ([shared], [right]));

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(!relation.equivalent(left.0, right.0));
    }

    #[test]
    fn repeated_labels_reuse_ids_across_interleaved_edges() {
        let mut graph = TestGraph::empty();
        let shared = node(&mut graph);
        let outputs: Vec<_> = (0..4).map(|_| node(&mut graph)).collect();
        for (label, output) in ["z", "a", "z", "a"].into_iter().zip(&outputs) {
            graph.new_edge(operation(label), ([shared], [*output]));
        }

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(relation.equivalent(outputs[0].0, outputs[2].0));
        assert!(relation.equivalent(outputs[1].0, outputs[3].0));
        assert!(!relation.equivalent(outputs[0].0, outputs[1].0));
    }

    #[test]
    fn edgeless_graph_preserves_distinct_nodes() {
        let mut graph = TestGraph::empty();
        let left = node(&mut graph);
        let right = node(&mut graph);

        let mut relation = wire_saturation(&graph).expect("valid saturation");
        assert!(!relation.equivalent(left.0, right.0));
    }

    #[test]
    fn grouped_saturation_matches_reference() {
        for (arity, coarity) in [(0, 0), (0, 1), (1, 0), (1, 1), (2, 3), (3, 2)] {
            for seed in 0..64usize {
                let mut graph = TestGraph::empty();
                let nodes: Vec<NodeId> = (0..7).map(|_| node(&mut graph)).collect();
                let mut state = seed + 1;
                let mut next_node = || {
                    state = state.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                    nodes[state % nodes.len()]
                };
                for edge in 0..8 {
                    let sources: Vec<_> = (0..arity).map(|_| next_node()).collect();
                    let targets: Vec<_> = (0..coarity).map(|_| next_node()).collect();
                    let label = if edge % 2 == 0 { "f" } else { "g" };
                    graph.new_edge(operation(label), (sources, targets));
                }

                let mut expected = reference_wire_saturation(&graph).expect("valid reference");
                let mut actual = wire_saturation(&graph).expect("valid saturation");
                assert_eq!(
                    relation_matrix(&mut actual, nodes.len()),
                    relation_matrix(&mut expected, nodes.len()),
                    "profile {arity} -> {coarity}, seed {seed}"
                );
            }
        }
    }
}
