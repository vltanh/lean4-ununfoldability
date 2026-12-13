# Results

[Back to the README](../README.md) · [Manuscript](paper/main.pdf) · [Proofs](proof/README.md)

Each statement uses intact original faces. The three convexity assumptions and their implications are in [Definitions](definitions.md).

## Results of this project

| Result | Assumptions | Proof |
| --- | --- | --- |
| Edge obstruction for the integer pyramid and every longitudinal scale factor $n\ge1$ | Embedded topologically convex pyramid with a concave quadrilateral base | [Direct geometric proof](proof/edge/pyramid.pdf) · [Lean rigid tree model](../Palomar/Edge/TopologicallyConvex/Solution.lean) |
| Sharp edge-obstruction minima $V_{\min}=5$, $E_{\min}=8$, $F_{\min}=5$ | Embedded topologically convex surface, concave faces permitted | [Pyramid and tetrahedral lower bound](proof/edge/pyramid.pdf) |
| Stability of the pyramid obstruction | Small perturbations within planar simple bases and off-plane apices | [Geometric proof](proof/edge/pyramid.pdf) |
| Vertex unfoldability of polygonal pyramids | Simple polygonal base and off-plane apex | [Strip proof](proof/vertex/unfolding.md) |
| Sharp vertex-obstruction minima $V_{\min}=10$, $E_{\min}=15$, $F_{\min}=7$ | Embedded topologically convex surface, concave faces and flat corners permitted | [Lean minimum theorem](../Ununfoldability/Vertex/Minimum.lean) · [Count-minima research note](proof/vertex/count-minima.md) · [Seven-face obstruction](proof/vertex/seven-face-construction.pdf) · [Informal six-face proof](proof/vertex/six-face-lower-bound.pdf) |
| Exactly $k+1$ vertex unfolding pieces for every integer $k\ge1$ | Explicit embedded topologically convex chain with $6k+2$ maximal planar faces | [Component proof](proof/vertex/components.md) |

The count-minima research note combines exact certificate replays with geometric arguments for the residual cases. The Lean minimum theorem proves the sharp bounds and their simultaneous attainment. Every seven-face or fifteen-edge vertex obstruction has ten vertices of degree three. [Lean verification status](proof/vertex/lean-formalization.md).

The Palomar Edge package concerns the rigid edge-tree model for a fixed pyramid and its parameter family. The Vertex package compares the nine-vertex unfolding theorem, sharp minima, attaining example, and cubic equality case in the embedded polyhedral-sphere model. [Edge statement fidelity](definitions.md#conventional-unfoldings) · [Vertex package](palomar.md#vertex-unfolding-on-topologically-convex-surfaces)

## Open questions

| Assumptions | Question |
| --- | --- |
| Topologically convex, all faces convex | Determine the sharp size minima for an edge obstruction. Decide whether a vertex obstruction exists with convex original faces. |
| Geometrically convex | Determine the sharp size minima for an edge obstruction. Decide whether all geometrically convex polyhedra admit a vertex unfolding preserving their original polygonal facets. |

A convex-faced vertex obstruction cannot have all triangular faces, by the published simplicial theorem. Even a negative answer for the convex-faced class would leave the geometrically convex case open unless the obstruction also bounds a convex solid. [Prior work](prior-work.md)
