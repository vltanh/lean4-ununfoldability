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
| Every convex-faced surface with at most seven faces vertex-unfolds | Embedded topologically convex sphere; flat marked corners permitted | [Complete hand proof](proof/vertex/convex-faced-seven-faces.md), elementary dual classification, contraction transfer, and 32 printed paths |
| Every convex-faced surface with at most eight faces vertex-unfolds | Same class, including every noncubic incidence | [Exact computer-assisted extension](proof/vertex/convex-faced-eight-faces.md): proved geometric models and fourteen-type classification; 163 paths cover 21,583,641 conservative assignments |
| Every convex-faced combinatorial prism vertex-unfolds | Any number of cap sides; cap planes need not be parallel | [Direct parity-and-support proof](proof/vertex/convex-faced-prisms.md) |
| At most three convex nontriangular faces always vertex-unfold | Arbitrarily many remaining triangular faces; every incidence pattern, including ring and common-vertex contacts | [Complete pen-and-paper proof](proof/vertex/convex-faced-three-exceptions.md) |
| The entire `(7,13,8)` edge-obstruction family vertex-unfolds | Every eligible convex-faced realization of that incidence, including all `t >= 32` | [Explicit eight-face chain](proof/vertex/convex-faced-edge-family.md) |
| Three regular `n`-gons cannot form a prescribed chain through adjacent middle corners when `n >= 13` | Congruent polygons; every leaf corner, rotation, and reflection allowed; prescribed hinges only | [Hand proof, including the more general condition `n > 6(k+1)`](proof/vertex/regular-polygon-hinge-obstruction.md); an integer 13-gon also has 338 exact continuous-rotation certificates |
| Narrow guarded ports remain obstructed as their base shrinks, and tolerate sufficiently small relay components | Flared convex trapezoids with the same base parameter and arbitrary flare widths at least four; designated port conditions | [Uniform port proof](proof/vertex/uniform-convex-port-obstruction.md) and [shrinking-base and relay theorem](proof/vertex/small-relay-obstruction.md); conditional local result, not a closed sphere |
| Explicit exact replay of the known `(8,15,9)` edge obstruction | Convex original faces; nonconvex but star-shaped solid | [Rational coordinates and exact certificate](proof/edge/convex-faced-nine.md); existence is due to Lubiw–Lucier |
| Integer convex-faced edge obstruction with `(V,E,F)=(7,13,8)` | Embedded, star-shaped sphere; six strictly convex triangles and two strictly convex quadrilaterals; no coplanar adjacent faces | [Seven local constraints force a cut cycle](proof/edge/convex-faced-seven-vertices.md); independent exact replay of all 585 trees |
| Explicit `(7,13,8)` obstruction family for every real `t ≥ 32` | Same geometric class; all seven obstructing corner sectors have angle greater than `2π + π/8` | [Complete pen-and-paper proof](proof/edge/convex-faced-seven-vertex-family.md), with no tree enumeration or numerical angle evaluation |
| Symmetric integer edge obstruction with `(V,E,F)=(8,14,8)` | Embedded, star-shaped sphere; four triangles and four trapezoids | [Four forced detours around a square](proof/edge/convex-faced-eight.md); independent exact replay of all 1,176 trees |
| Sharp minima for unavoidable 1-local overlap: `V = 7`, `E = 13`, `F = 8` | Convex-faced, topologically convex sphere; same minima in the star-shaped subclass | [Universal local lower bound](proof/edge/local-overlap-minima.md), covering all 46 smaller incidence types with exact integer certificates; attained by the seven-vertex construction |
| Every eligible convex-faced surface with at most five faces edge-unfolds | Flat original subdivisions permitted; mathematical proof using the convex-dome theorem | [Five-face lower bound](proof/edge/five-face-convex-lower-bound.md) |
| Every triangular bipyramid edge-unfolds; 27 prescribed cut trees suffice | All six triangular faces nondegenerate; convex, nonconvex, nested, and flat-apex cases permitted | [Two-supported-fans proof](proof/edge/triangular-bipyramid-unfolding.md); arithmetic, graph, and half-plane gluing components have uncompiled Lean drafts |
| At most one vertex of degree greater than three forces convexity; a dominating original face then gives an edge unfolding | Convex-faced embedded sphere, including coplanar faces and flat corners | [Convexity and dome proof](proof/edge/one-exception-convexity.md); sixteen additional incidence families closed |

The vertex count-minima proof is computer-assisted and has no remaining source-level cases in its stated class. The assembled Lean draft includes a complete 2,907-cell-map census, the support constructions, all residual geometry, and the actual sharp example. Every seven-face or fifteen-edge vertex obstruction must have ten cubic vertices in that draft. **No successful Lean elaboration or kernel acceptance is claimed:** the complete theorem remains uncompiled. [Exact formalization status](proof/vertex/lean-formalization.md).

The convex-faced edge global minimum is a separate unfinished classification.
The current bounds are **`6 ≤ V_min ≤ 7`, `10 ≤ E_min ≤ 13`, and
`6 ≤ F_min ≤ 8`**. Its active census has **46 types: 15 proved unfoldable
and 31 open**. The historical 314-type envelope retains 31 universal
unfolding closures and the two explicit obstruction witnesses. Matching
global lower bounds have not been proved.
[Current research note](proof/edge/convex-faced-minima.md).

The local minimum theorem rules out all smaller obstructions based solely
on excessive angle at a connected vertex sector. A smaller global obstruction
would therefore have to defeat every locally valid cut tree through an
intersection between different sectors or between distant faces.

The Palomar claims concern the rigid edge-tree model for a fixed pyramid and its parameter family. The links in the proof column give the proof level for each result. [Lean statement fidelity](definitions.md#conventional-unfoldings)

## Open questions

| Assumptions | Question |
| --- | --- |
| Topologically convex, all faces convex | Determine the sharp size minima for an edge obstruction. Decide whether a vertex obstruction exists with convex original faces. |
| Geometrically convex | Determine the sharp size minima for an edge obstruction. Decide whether all geometrically convex polyhedra admit a vertex unfolding preserving their original polygonal facets. |

A convex-faced vertex obstruction would need at least nine faces by the
eight-face extension. Together with the separate existing nine-vertex theorem,
the bounds are `V >= 10`, `E >= 17`, `F >= 9`. The complete
three-exception theorem also requires **at least four nontriangular faces**.
No convex-faced vertex obstruction has been established here. Even a negative
answer for this class would leave the geometrically convex case open unless
the obstruction also bounds a convex solid. [Research frontier](proof/vertex/convex-faced-frontier.md)

The [focused counterexample search](proof/vertex/counterexample-search.md)
found positive unfolding certificates for all 1,287 valid geometric inputs.
The new exact local obstructions and transitive global conflict model do
not close the existence question: a valid spatial sphere forcing a
certified conflict in every connected layout remains missing.

