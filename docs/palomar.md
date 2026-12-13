# Palomar packages

## Edge unfolding on topologically convex surfaces

| Item | Path or value |
| --- | --- |
| Statements | [Palomar/Edge/TopologicallyConvex/Challenge.lean](../Palomar/Edge/TopologicallyConvex/Challenge.lean) |
| Proof entry point | [Palomar/Edge/TopologicallyConvex/Solution.lean](../Palomar/Edge/TopologicallyConvex/Solution.lean) |
| Comparator configuration | [Palomar/Edge/TopologicallyConvex/comparator.json](../Palomar/Edge/TopologicallyConvex/comparator.json) |
| Submission metadata | [Palomar/Edge/TopologicallyConvex/formalization.yaml](../Palomar/Edge/TopologicallyConvex/formalization.yaml) |
| Lean | `v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, release `v4.36.0` |

The submissions selected in the Comparator configuration are
`UnunfoldabilityChallenge.edgeCounterexample` and
`UnunfoldabilityChallenge.family_edgeCounterexample`. Both use the explicit
rigid edge-tree model for the concave quadrangular pyramid. The Challenge's
definitions match the library, and the Solution obtains its proofs from the
edge library. [Verification commands](verification.md) · [Scope](definitions.md)

The dispatchable [preflight workflow](../.github/workflows/palomar_preflight.yml)
supplies both package paths to the pinned verifier. Palomar submission uses a
public GitHub repository and an immutable commit. [Registry policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

## Vertex unfolding on topologically convex surfaces

| Item | Path |
| --- | --- |
| Statements | [Palomar/Vertex/TopologicallyConvex/Challenge.lean](../Palomar/Vertex/TopologicallyConvex/Challenge.lean) |
| Proof entry point | [Palomar/Vertex/TopologicallyConvex/Solution.lean](../Palomar/Vertex/TopologicallyConvex/Solution.lean) |
| Comparator configuration | [Palomar/Vertex/TopologicallyConvex/comparator.json](../Palomar/Vertex/TopologicallyConvex/comparator.json) |
| Submission metadata | [Palomar/Vertex/TopologicallyConvex/formalization.yaml](../Palomar/Vertex/TopologicallyConvex/formalization.yaml) |
| Preflight workflow | [.github/workflows/palomar_preflight_vertex.yml](../.github/workflows/palomar_preflight_vertex.yml) |

The Vertex package compares `smallSurfaceVertexUnfolding` for surfaces with
at most nine vertices, `sharpMinima` for the least obstruction sizes,
`sharpExample` for a surface attaining the bounds, and `cubicEqualityCase`
for obstructions attaining the edge or face bound. The statements use the
embedded polyhedral-sphere model described in the Challenge. The proof entry
point imports the [minimum theorem](../Ununfoldability/Vertex/Minimum.lean).
