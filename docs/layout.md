# Layout

[Back to the README](../README.md)

## Lean library and Palomar

| Path | Content |
| --- | --- |
| [Ununfoldability.lean](../Ununfoldability.lean) | Public library entry point |
| [Ununfoldability/Edge.lean](../Ununfoldability/Edge.lean) | Integer pyramid, normalized real family, and stretch parameterization |
| [Edge/Definitions.lean](../Ununfoldability/Edge/Definitions.lean) | Coordinates, original faces, hinges, and rigid tree model shared by the Challenge |
| [Edge/RigidPlacement](../Ununfoldability/Edge/RigidPlacement) | Euclidean interpretation, existence and uniqueness of the child placement with prescribed hinge lengths, and reduction from free placements to canonical development |
| [Edge/Combinatorics.lean](../Ununfoldability/Edge/Combinatorics.lean) | Rooted dual-tree enumeration |
| [Edge/Interval.lean](../Ununfoldability/Edge/Interval.lean), [Development.lean](../Ununfoldability/Edge/Development.lean), [Certificate.lean](../Ununfoldability/Edge/Certificate.lean), [Cover.lean](../Ununfoldability/Edge/Cover.lean), [Cells.lean](../Ununfoldability/Edge/Cells.lean) | Rational interval arithmetic, real development enclosures, overlap witnesses, and coverage |
| [Edge/Data](../Ununfoldability/Edge/Data) and [Data.lean](../Ununfoldability/Edge/Data.lean) | Per-cell certificate modules and their aggregation |
| [Palomar](../Palomar) | Standalone Challenge, matching Solution, Comparator configuration, and submission metadata |

The Lean library formalizes the rigid edge-tree obstruction for the explicit pyramid family. See [definitions](definitions.md) for its geometric interpretation and [results](results.md) for the manuscript claims.

## Documents

- [Manuscript](paper/README.md) has the main PDF, build instructions, and section sources.
- [Proof index](proof/README.md) leads to the edge construction and to the vertex proofs by case.
- [Prior work](prior-work.md) records external results, claims, and open questions.
- [Figures](figures) contains the illustrations and their drawing scripts. [Counterexamples](figures/counterexamples.py) draws the cover from the given coordinates with Pillow.

## Checks and inputs

- [scripts/edge](../scripts/edge) contains the edge-certificate generator, exporter, and exact replays. [data/edge](../data/edge) contains their rational inputs and outputs.
- [scripts/vertex](../scripts/vertex) checks the explicit vertex coordinates and the finite tables printed in the vertex proof.
- [Audit.lean](../scripts/Audit.lean) checks the permitted axioms. [sync_challenge_defs.py](../scripts/sync_challenge_defs.py) checks or copies the Challenge definitions. [Verification](verification.md)


## Vertex-obstruction count minima

- [GeometricModel.lean](../Ununfoldability/Vertex/Minima/GeometricModel.lean) selects actual supported models, preserves local hull omissions, and transfers them through affine face charts.
- [AntipodalCrossing.lean](../Ununfoldability/Vertex/AntipodalCrossing.lean) and [CyclicSupport.lean](../Ununfoldability/Vertex/CyclicSupport.lean) connect actual support functionals and boundary-ordered diagonal intersections to the four-port models.
- [ResidualRealization.lean](../Ununfoldability/Vertex/Minima/ResidualRealization.lean) derives residual height alternatives from spatial equations and turns zero coefficients into actual support completions.
- [VertexCopies.lean](../Ununfoldability/Vertex/VertexCopies.lean) constructs the exact hinge quotient, relates it to checked transitions, and places its copies in the plane.
- [GeometricPlacement.lean](../Ununfoldability/Vertex/Minima/GeometricPlacement.lean) composes geometry and checked coverage, retaining the precise unresolved cubic-corner and residual branches.
- The full geometric minimum theorem is assembled in `Ununfoldability/Vertex/Minimum.lean` as an [uncompiled draft](proof/vertex/lean-formalization.md), with separate vertex proof entry points in `Palomar/VertexSolution.lean`.
- [Complete proof](proof/vertex/count-minima.md), with separate catalogue, lower-bound tables, geometric residuals, and audit notes.
- [Exact finite certificates](../data/vertex/minima) are compact JSON or deterministic gzip files.
- [Independent standard-library replays](../scripts/vertex/minima) verify incidence coverage and all support-model completions. Run `python3 scripts/vertex/minima/verify_minima.py`.
