# Results

[Back to the README](../README.md) · [Manuscript](paper/main.pdf) · [Proofs](proof/README.md)

Each statement uses intact original faces. The three convexity assumptions and their implications are in [Definitions](definitions.md).

## Results of this project

| Result | Assumptions | Proof |
| --- | --- | --- |
| Edge obstruction for the integer pyramid and every longitudinal scale factor $n\ge1$ | Embedded topologically convex pyramid with a concave quadrilateral base | [Direct geometric proof](proof/edge/pyramid.pdf) · [Lean rigid tree model](../Palomar/Solution.lean) |
| Sharp edge-obstruction minima $V_{\min}=5$, $E_{\min}=8$, $F_{\min}=5$ | Embedded topologically convex surface, concave faces permitted | [Pyramid and tetrahedral lower bound](proof/edge/pyramid.pdf) |
| Stability of the pyramid obstruction | Small perturbations within planar simple bases and off-plane apices | [Geometric proof](proof/edge/pyramid.pdf) |
| Vertex unfoldability of polygonal pyramids | Simple polygonal base and off-plane apex | [Strip proof](proof/vertex/unfolding.md) |
| Sharp vertex-obstruction minima $V_{\min}=10$, $E_{\min}=15$, $F_{\min}=7$ | Embedded topologically convex surface, concave faces and flat corners permitted | [Complete count-minima proof and exact finite certificates](proof/vertex/count-minima.md) · [Seven-face obstruction](proof/vertex/seven-face-construction.pdf) · [Six-face lower bound](proof/vertex/six-face-lower-bound.pdf) |
| Exactly $k+1$ vertex unfolding pieces for every integer $k\ge1$ | Explicit embedded topologically convex chain with $6k+2$ maximal planar faces | [Component proof](proof/vertex/components.md) |
| Explicit exact replay of the known `(8,15,9)` edge obstruction | Convex original faces; nonconvex but star-shaped solid | [Rational coordinates and exact certificate](proof/edge/convex-faced-nine.md); existence is due to Lubiw–Lucier |
| Every eligible convex-faced surface with at most five faces edge-unfolds | Flat original subdivisions permitted; mathematical proof using the convex-dome theorem | [Five-face lower bound](proof/edge/five-face-convex-lower-bound.md) |
| Every triangular bipyramid edge-unfolds; 27 prescribed cut trees suffice | All six triangular faces nondegenerate; convex, nonconvex, nested, and flat-apex cases permitted | [Two-supported-fans proof](proof/edge/triangular-bipyramid-unfolding.md); arithmetic, graph, and half-plane gluing components have uncompiled Lean drafts |
| At most one vertex of degree greater than three forces convexity; a dominating original face then gives an edge unfolding | Convex-faced embedded sphere, including coplanar faces and flat corners | [Convexity and dome proof](proof/edge/one-exception-convexity.md); sixteen additional incidence families closed |

The vertex count-minima proof is computer-assisted and has no remaining source-level cases in its stated class. The assembled Lean draft includes a complete 2,907-cell-map census, the support constructions, all residual geometry, and the actual sharp example. Every seven-face or fifteen-edge vertex obstruction must have ten cubic vertices in that draft. **No successful Lean elaboration or kernel acceptance is claimed:** the complete theorem remains uncompiled. [Exact formalization status](proof/vertex/lean-formalization.md).

The convex-faced edge problem is a separate unfinished classification. The current bounds are **`6 ≤ V_min ≤ 8`, `10 ≤ E_min ≤ 15`, and `6 ≤ F_min ≤ 9`**. The census now has **31 closed types and 283 open types**. Matching vertex, edge, and face lower bounds have not been proved. [Current research note](proof/edge/convex-faced-minima.md).

The Palomar claims concern the rigid edge-tree model for a fixed pyramid and its parameter family. The links in the proof column give the proof level for each result. [Lean statement fidelity](definitions.md#conventional-unfoldings)

## Open questions

| Assumptions | Question |
| --- | --- |
| Topologically convex, all faces convex | Determine the sharp size minima for an edge obstruction. Decide whether a vertex obstruction exists with convex original faces. |
| Geometrically convex | Determine the sharp size minima for an edge obstruction. Decide whether all geometrically convex polyhedra admit a vertex unfolding preserving their original polygonal facets. |

A convex-faced vertex obstruction cannot have all triangular faces, by the published simplicial theorem. Even a negative answer for the convex-faced class would leave the geometrically convex case open unless the obstruction also bounds a convex solid. [Prior work](prior-work.md)

