# Proofs of the unfolding results

[Manuscript](../paper/main.pdf) · [Definitions](../definitions.md) · [Results by assumption](../results.md)

## Edge unfolding

- [The five-face pyramid](edge/pyramid.pdf) proves the obstruction, sharp size bounds, perturbation stability, and longitudinal family. [LaTeX](edge/pyramid.tex)
- [Lean geometry](../../Ununfoldability/Edge/RigidPlacement) proves the relation between free rigid placements and the canonical development. [Interval and tree proofs](../../Ununfoldability/Edge) and [certificate data](../../Ununfoldability/Edge/Data) give the real parameter obstruction.
- [Convex-faced minima: current status](edge/convex-faced-minima.md) records the corrected nine-face literature baseline and the unresolved geometric classification.
- [Known nine-face obstruction, exact replay](edge/convex-faced-nine.md) gives explicit rational coordinates and checks all 1,815 dual trees.
- [At most five convex faces unfold](edge/five-face-convex-lower-bound.md) gives the structural lower bound, including flat subdivisions.
- [Every triangular bipyramid unfolds](edge/triangular-bipyramid-unfolding.md) gives a complete two-fan construction among 27 specified cut trees, closing all cases with at most five vertices.
- [Convexity with at most one nontrivalent vertex](edge/one-exception-convexity.md) handles flat subdivisions and closes sixteen additional dome families.
- [Limit of the supported-cap extension](edge/four-face-cap-support-obstruction.md) gives an exact eight-tree counterexample to the proposed stronger support lemma; it is not an unfolding obstruction.

## Vertex unfolding

- [Pyramids unfold at vertices](vertex/unfolding.md) proves the general supporting-line strip construction.
- [Seven faces are sufficient](vertex/seven-face-construction.pdf) gives the compact obstruction, the full mixed-hinge argument, and a continuous family. [Coordinates and hinges](vertex/seven-faces.md) · [Geometry](vertex/strengthen-geometry.md) · [LaTeX](vertex/seven-face-construction.tex)
- [Six faces are insufficient](vertex/six-face-lower-bound.pdf) classifies the incidence types and gives the strip and path certificates. [Classification and proof map](vertex/minimum-faces.md) · [Small cases](vertex/small-cases.md) · [Six-face path tables](vertex/strengthen-lower.md) · [Twice-truncated tetrahedron](vertex/double-truncation.md) · [LaTeX](vertex/six-face-lower-bound.tex)
- [The chain requires exactly $k+1$ pieces](vertex/components.md) gives the preserved-hinge argument and the layouts attaining the bound. [Repeated block](vertex/eight-face-block.pdf) · [Block coordinates](vertex/counterexample.md)

The vertex proofs use the geometric arguments and finite tables printed in the proof documents. [Optional exact checks](../verification.md#vertex-proofs)
