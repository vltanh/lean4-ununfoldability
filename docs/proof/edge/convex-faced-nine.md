# An explicit exact replay of the known nine-face obstruction

## Result and attribution

Lubiw and Lucier constructed a star-shaped polyhedron with nine convex faces;
Lucier's 2006 thesis gives its proof and removes coplanar adjacent faces.
The existence result is prior work, not a new minimum theorem. This note gives
a small rational realization and an independently reproducible exact check.

In the convention used here an edge unfolding is a rigid placement of every
intact original face, connected through retained whole original edges, with
disjoint face interiors. Boundary contacts are permitted. The obstruction
therefore also excludes the stricter simple-polygon convention.

**Theorem, with an exact computational certificate.** The following polyhedral
sphere is star-shaped, has eight vertices, fifteen edges, and nine strictly
convex faces, and has no edge unfolding. Adjacent faces are not coplanar.

| Label | Coordinates |
|---:|---|
| 0 | `(12, 5, -7/250)` |
| 1 | `(0, -13, -1/40)` |
| 2 | `(-12, 5, -7/250)` |
| 3 | `(3/4, -1/2, 0)` |
| 4 | `(-3/4, -1/2, 0)` |
| 5 | `(0, 1, 0)` |
| 6 | `(0, 0, 1/10)` |
| 7 | `(0, 0, 1/1000)` |

The nine original face cycles, in the order used by the certificate, are

```
[6,5,0]  [6,0,3]  [6,3,1]  [6,1,4]  [6,4,2]  [6,2,5]
[7,5,0,3]  [7,3,1,4]  [7,4,2,5]
```

Multiplication by 1000 gives integer coordinates, with absolute value at most
13000. No diagonal inside one of the three quadrilaterals is an allowed cut.

## Actual geometry

Project onto the horizontal plane. The six boundary vertices occur in the
clockwise order `0,3,1,4,2,5`. Their polygon is simple and star-shaped about the
origin. Consecutive radius vectors have strictly negative determinants.
The six projected upper triangles partition this polygon into a radial fan.
The three projected lower quadrilaterals partition it into pairs of these
triangles, with the radial diagonal to a spike tip used only for analysis.

The upper and lower surfaces are graphs of continuous piecewise affine height
functions over this same planar polygon. On each radial triangle their height
difference is

\[
  \lambda_0\left(\frac1{10}-\frac1{1000}\right),
\]

where \(\lambda_0\) is the barycentric coordinate of the projected center.
It is positive in the interior and vanishes exactly on the outer boundary.
Thus the two disks intersect only in their common boundary. Their double is
an embedded sphere, with exactly the stated common face cells. The sphere
conclusion uses this disk argument, not Euler's numerical identity alone.

Exact determinants check planarity, positive area, and strict convexity of
all nine faces. Distinct adjacent faces have distinct planes. The point
\(K=(0,0,101/2000)\) lies strictly on the inward side of every oriented face
plane. It is between the two graphs and is a star center: a ray from an
interior point in all the inward half-spaces cannot re-enter the solid after
its first exit, since re-entry would put the point on the outward side of
the entering face. Rays through edges follow by continuity. The checker
also verifies three-connectivity of the original graph directly.

## Why checking dual spanning trees is exhaustive

From any connected edge layout, choose a spanning tree of its retained
face-adjacency graph. Cut every other hinge and leave every face placement
unchanged. Connectivity and disjoint interiors persist. This argument also
handles layouts whose planar image has holes; it does not assume an
injective outer boundary.

At a retained edge, two positive-area convex faces must lie on opposite
sides of the edge's supporting line. Otherwise their interiors overlap in
a neighborhood of a point inside that edge. Fixing a root face therefore
determines every other rigid face placement uniquely along the tree.
A global reflection makes no difference to overlap.

The checker independently enumerates all eight-edge subsets of the
fifteen-edge dual graph and retains precisely the trees. There are **1815**.
The count was also independently checked by a matrix-tree determinant.

## Canonical development and exact arithmetic

Let an already placed hinge have spatial endpoints \(a,b\) and planar
endpoints \(A,B\). For a child-face vertex \(c\), put

\[
 L=\lVert b-a\rVert^2,\qquad
 \alpha=\frac{L+\lVert c-a\rVert^2-\lVert c-b\rVert^2}{2L},\qquad
 q=\frac{\lVert c-a\rVert^2}{L}-\alpha^2.
\]

The placed vertex is

\[
 C=A+\alpha(B-A)\mathbin{\pm}\sqrt q\,R(B-A),
\]

where \(R\) is a quarter-turn and the sign puts the child opposite its parent.
All coefficients and radicands are exact rationals. Convexity ensures that
every other vertex of a child face uses the same side. Planarity ensures
that this is the restriction of one rigid isometry of the entire face.

The implementation encloses coordinates in intervals with denominator
\(2^{100}\). Addition is exact; products and rational scaling round outward
using integer division. For each rational square root an integer square
root supplies endpoints, and their squared inequalities are checked using
integers. There is no floating-point arithmetic in this verifier.

For every tree the certificate names two **distinct** original faces. On
every edge-normal axis of either convex polygon it exhibits strict overlap
of their projection intervals in both directions. The separating-axis
theorem then gives intersection of their interiors. Every lower bound is
strictly positive; the minimum certified unnormalized determinant gap is

\[
\frac{13835734656809148545955622369}
     {1267650600228229401496703205376} > \frac1{10000}.
\]

This quantity has units of squared length. It is not an overlap area or a
Euclidean penetration distance. Strictness gives a positive-area overlap
and makes the result stable under sufficiently small compatible perturbations.

## Reproduce

From the repository root:

```bash
python scripts/edge/convex_faced_nine_certificate.py
```

The standard-library verifier checks the supplied geometry, re-enumerates
all trees, reconstructs each development, and independently checks every
overlap. To regenerate the same certificate:

```bash
python scripts/edge/convex_faced_nine_certificate.py --write
```

Data: [convex_faced_nine_certificate.json.gz](../../../data/edge/convex_faced_nine_certificate.json.gz).
Python optimization flags are rejected because assertions are part of this
standalone verifier's checks.

Two independent implementations also reproduced all overlaps, one using
outward-rounded numerical intervals. Those discovery checks are not needed
by the standard-library exact replay.

**Formalization status:** the new generic edge-layout and tree-reduction
module is an uncompiled Lean draft. This nine-face geometric construction
and its full exact checker have not been connected to a Lean theorem about
an actual `PolyhedralSurface`. No Lean, Lake, compilation, build, or kernel
check was run. This certificate establishes an upper bound; it does not
prove any matching minimum.

## Primary sources

- Anna Lubiw and Brendan Lucier, *Local Overlaps in Unfoldings of Polyhedra*,
  workshop abstract, 2005/2006:
  https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf
- Brendan Lucier, *Unfolding and Reconstructing Polyhedra*, M.Math. thesis,
  University of Waterloo, 2006, Section 4.4:
  https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/a6fcf674-1587-4f72-a74f-ca50ece1d230/content
