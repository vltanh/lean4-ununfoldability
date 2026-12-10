# Palomar package

| Item | Path or value |
| --- | --- |
| Statements | [Palomar/Challenge.lean](../Palomar/Challenge.lean) |
| Proof entry point | [Palomar/Solution.lean](../Palomar/Solution.lean) |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Submission metadata | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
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

## Separate vertex-minimum draft

[Palomar/VertexSolution.lean](../Palomar/VertexSolution.lean) now exports
`UnunfoldabilityVertexChallenge.smallSurfaceVertexUnfolding`, the three
minimum statements, `sharpMinima`, and the matching `sharpExample`. Their
proofs come from the full actual-surface theorem in
[Ununfoldability/Vertex/Minimum.lean](../Ununfoldability/Vertex/Minimum.lean).

This is an **uncompiled draft**, with no admitted proof or custom axiom in
the vertex library. It has not undergone Lean elaboration, kernel checking,
comparator execution, or registry review. The existing edge comparator and
submission metadata remain the edge package; they are not evidence of
verification of the new vertex entry points.
[Exact vertex formalization status](proof/vertex/lean-formalization.md).
