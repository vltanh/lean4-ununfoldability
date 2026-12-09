# Statement fidelity and the Euclidean bridge

**Status: uncompiled Lean draft.** The declarations discussed below have been
written, but Lean elaboration, kernel checking, Comparator, and CI have not been
run. A proof script without an admission is not evidence that it compiles.

The statement of record is the declaration selected by
[`comparator.json`](../comparator.json), with its definitions in
[`Challenge.lean`](../Challenge.lean). The mathematical scope must be read from
that declaration and its definitions, rather than inferred from the repository
title. The distinction between free geometric placements and a deterministic
coordinate algorithm is especially important here.

## Geometric object and parameter

The unscaled vertices are

\[
A=(0,0,0),\quad B=(35,0,0),\quad C=(29,1,0),\quad
D=(100,7,0),\quad P=(37,1,3).
\]

The original faces are the single concave quadrilateral `ABCD` and the four
triangles `PAB`, `PBC`, `PCD`, and `PDA`. The compatible boundary orientations
used in the code are `ABCD`, `BAP`, `CBP`, `DCP`, and `ADP`.

For a positive real parameter `t`, `vertex3 t` gives the vertices `(x,t*y,t*z)`.
The certificate uses `r=t²` and normalized planar coordinates `(X,Y)`;
`physicalPoint t` sends them to the physical point `(X,t*Y)`. Accordingly,

\[
\operatorname{metricSq}_r(a,b)=(b_x-a_x)^2+r(b_y-a_y)^2.
\]

The physical range is `0 < r ≤ 1`. Uniformly rescaling the original longitudinal
stretch by `1/n` gives `t=1/n`, so this range represents every finite real
stretch factor `n ≥ 1`. The auxiliary arithmetic at `r=0` is a limiting
coordinate calculation; it is not a nondegenerate polyhedron or an additional
geometric counterexample.

## Two different predicates

| Predicate | What is quantified over |
| --- | --- |
| `EdgeUnfoldable r` | A valid parent tree whose canonical radical development has no certified face-interior intersection |
| `RigidEdgeUnfoldable r` | A valid parent tree and arbitrary real planar coordinates for every face, satisfying the independent rigidity, hinge, and side conditions below, with disjoint tested interiors |

The rigid predicate does **not** assume the canonical coordinate formula. An
`IsRigidTreeNet r p net` supplies:

1. The base face in its fixed reference position.
2. The equality of each child's two shared vertices with its parent's copies.
3. The three squared lengths of each triangular child, computed from the
   original spatial coordinates.
4. The child's third vertex on the strict right side of the oriented parent
   hinge.
5. Zero values for the unused vertex slots outside each face. This last
   convention concerns the function encoding only; it places no restriction on
   any point belonging to the face.

All face coordinates in this predicate range over the real numbers. They are
not restricted to rational, radical, sampled, or interval-endpoint values.

The outward side condition expresses compatible orientation of the face
copies. It is independent of whether distant faces overlap: many valid rigid
tree nets overlap, and the theorem excludes all of their nonoverlapping cases.
In particular, the condition does not insert the desired ununfoldability
conclusion into the assumptions.

## Written geometric bridge

The following proof scripts in
[`Ununfoldability/Geometry.lean`](../Ununfoldability/Geometry.lean) connect the
coordinate calculations to ordinary Euclidean geometry.

| Declaration | Content |
| --- | --- |
| `EuclideanBridge.vertex3_metricSq` | `lenSq (t²)` is the ordinary squared spatial distance between the supplied vertices |
| `EuclideanBridge.metricSq_physical` | The weighted normalized metric becomes ordinary squared planar distance under `(X,Y) ↦ (X,tY)` |
| `EuclideanBridge.strictTriangle_physical_iff` | Positive vertical rescaling preserves the strict triangle tests in both directions |
| `EuclideanBridge.strictTriangle_barycentric` | The strict side tests produce positive barycentric coordinates |
| `EuclideanBridge.strictTriangle_mem_interior` | A strict test point is in the topological interior of the filled triangle of convex combinations |
| `EuclideanBridge.strictTriangle_mem_polygon_interior` | A triangle witness remains an interior witness for any polygon containing that filled triangle |
| `EuclideanBridge.rigid_triangle_unique` | Two fixed distinct hinge endpoints, two distances, and the same strict side uniquely determine the third vertex, for `r > 0` |
| `EuclideanBridge.hinge_gram_identity` | The spatial length polynomials satisfy the Gram identity required by the radical formula |
| `EuclideanBridge.childPoint_metric` | The radical child actually has its prescribed lengths and the required strict side |
| `EuclideanBridge.childPoint_unique` | An independently specified rigid child equals that radical child |

The uniqueness proof uses the weighted inner product and the identity

\[
|b-a|_r^2|z-a|_r^2
=\langle b-a,z-a\rangle_r^2+r\det(b-a,z-a)^2.
\]

Equal distances give equal inner products and equal squared determinants.
Their common strict sign fixes the determinant, and the two resulting linear
equations fix the point. Thus the positive square-root branch is justified
geometrically.

[`Ununfoldability/Bridge.lean`](../Ununfoldability/Bridge.lean) then propagates
this result through the retained tree:

- `rigidTreeNet_face_eq_extend` proves the canonical formula for a freely
  specified child.
- `rigidTreeNet_eq_develop_of_reaches_root` inducts on the number of parent
  steps to the root.
- `rigidTreeNet_eq_develop` identifies every free rigid tree net with the
  four-step development, using the root-reachability clause in `TreeValid`.
- `rigidEdgeUnfoldable_implies_edgeUnfoldable` and
  `not_rigidEdgeUnfoldable_of_not_edgeUnfoldable` transfer the canonical
  obstruction to arbitrary rigid tree placements in this model.

Only this direction of the correspondence is required for the obstruction.
The proof does not need to assume, or independently establish, the converse
that every canonical development satisfies every rigid-net condition.

## Relationship to arbitrary connected edge unfoldings

The rigid predicate is a concrete coordinate presentation of oriented rigid
face copies joined along a retained dual tree. The usual formulation can start
with an arbitrary connected set of retained edges and an arbitrary global
position. Its identification with this presentation uses three standard
reductions:

1. **Retain a spanning tree.** A connected face-adjacency graph has a spanning
   tree. Cutting its other retained edges does not move any face and does not
   create an overlap. Rooting the tree at the quadrilateral assigns each of
   the other four faces its parent; every face reaches the root in at most
   four steps.
2. **Fix the root by a global isometry.** Compose all planar face placements
   with the inverse isometry of the base face. The base then equals its
   reference polygon. A global reflection can fix its orientation, and the
   positive coordinate rescaling gives the normalized metric above.
3. **Choose the outward side.** At an interior point of an uncut edge, each
   incident polygon contains a small half-neighborhood on its local interior
   side. If the two polygons occupy the same side after flattening, these
   neighborhoods overlap. Nonoverlap therefore places them on opposite
   sides. The compatible face-boundary orientations then give the strict
   right-side condition used in `IsRigidTreeNet`.

These reductions explain why the normalization and side conditions do not
discard a conventional nonoverlapping edge unfolding. **The repository does
not yet contain a generic Lean definition of an embedded polyhedral sphere,
nor a Lean theorem extracting this coordinate presentation from every such
abstract object.** The formalized bridge starts with the explicit free rigid
tree-net predicate. The three reductions above are the documented
model-to-literature interpretation; they must not be reported as additional
kernel-checked declarations.

## Original faces, overlap, and the auxiliary diagonal

The base is tested using `ABC` and `ACD`, both contained in the same original
face `ABCD`. Their common owner is face `0`. `NetNonOverlapping` compares only
triangles with different owners, and the dual graph has exactly the eight
original polyhedron edges. There is no hinge, cut choice, or additional face
along `AC`.

For the obstruction, the necessary direction is enough: a point strictly
inside either test triangle is strictly inside the base polygon, so a strict
intersection with a different face proves positive-area face overlap. This
does not require interpreting points on the auxiliary diagonal as cuts or
asserting that the two open test triangles exhaust every base-interior point.

The finite certificate ranges over all valid rooted dual trees. Its rational
intervals enclose real radical coordinates, and strictly positive orientation
bounds certify the particular overlaps. Python generates candidate data; the
draft's Lean proof scripts are responsible for checking the data and its
soundness. Executing the generator is not a substitute for a successful Lean
check.

## Claims that require separate declarations

The informal paper also discusses embeddedness, topological convexity, the
sharp minima of five vertices, eight edges, and five faces, and stability under
small admissible perturbations. Those claims must not be inferred solely from
a declaration excluding `RigidEdgeUnfoldable`. Likewise, a general affine
deformation does not preserve unfoldability; the family requires its own
parameter-wide obstruction.

The relevant external target is Conjecture 9 of Akitaya, Demaine, Eppstein,
Tachi, and Uehara,
[Ununfoldable polyhedra with 6 vertices or 6 faces](https://doi.org/10.1016/j.comgeo.2021.101857)
(2022). Its class permits nonconvex faces. The present base is concave, so this
is not a counterexample to the convex Dürer/Shephard unfolding conjecture.
Vertex unfolding, which permits connection only through vertices, is a
different notion and is discussed separately in
[`VERTEX_UNFOLDING.md`](VERTEX_UNFOLDING.md).

No novelty, publication priority, human expert review, successful compilation,
or registry acceptance follows from this statement audit.
