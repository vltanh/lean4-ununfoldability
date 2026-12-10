# A convex-faced sphere with at most five faces edge-unfolds

## Statement and conventions

Let `S` be an embedded polyhedral sphere with a simple three-connected
original edge graph. Its faces are positive-area convex planar polygons,
and distinct faces meet only in their common original cells. Allow an
original polygon corner to have angle pi; allow adjacent original faces to
be coplanar. Original vertices are distinct, and the carrier spans three
dimensions. Then, if `S` has at most five original faces, it has a connected
edge unfolding with disjoint face interiors.

In particular, an edge-ununfoldable surface in this class needs at least
six faces. This establishes a lower bound; it does not establish that six,
seven, or eight convex faces suffice for an obstruction.

This is a mathematical proof using the established convex-dome unfolding
theorem. It is not a claim that this proof has been formalized or compiled.

The same argument proves two families without any size bound: a convex-faced
polygonal pyramid unfolds, and a convex-faced cubic surface having a face
adjacent to every other face unfolds. The census below recognizes these
families using explicit base-face witnesses.

## 1. Only three combinatorial types occur

The dual graph is a simple three-connected planar graph with at most five
vertices. There are exactly three possibilities:

| Original type | V | E | F | Dual graph |
| --- | ---: | ---: | ---: | --- |
| Tetrahedron | 4 | 6 | 4 | `K4` |
| Quadrangular pyramid | 5 | 8 | 5 | `K5` minus two disjoint edges |
| Triangular prism | 6 | 9 | 5 | `K5` minus one edge |

Here is a direct classification, rather than an enumeration assumption.
A simple three-connected graph has minimum degree at least three. On four
vertices it must be `K4`. On five vertices, its edge count lies between
eight and nine by the degree bound and planar Euler bound. With eight
edges, the two missing edges of `K5` must be disjoint, since otherwise their
common endpoint would have degree two. With nine edges exactly one edge
is missing. Dualizing gives the table. The given spherical embedding fixes
the face structure.

## 2. Cubic convex-faced surfaces remain convex when flat cells are allowed

We use the following geometric lemma.

**Lemma.** An embedded connected closed polyhedral surface whose original
graph is cubic and whose faces are convex bounds a convex solid, provided
it spans three dimensions. Coplanar adjacent faces and marked flat polygon
corners are permitted.

The familiar noncoplanar version is stated, for example, by Schulte and
Wills, Section 3, citing Brehm and Wills [1]. The following argument explains
why the flat cases permitted here cause no exception.

### 2.1 Merge only an entire coplanar component

Fix a maximal collection of faces in one plane connected through shared
edges, and let `Q` be their union. It is compact and connected. We claim
that it is locally convex as a subset of that plane.

Away from original vertices, this is immediate: an interior point has a
disk neighborhood, and a boundary-edge point has a half-disk neighborhood.
At an original vertex there are only three incident faces:

* If one belongs to `Q`, the local region is its convex corner.
* If exactly two belong to `Q`, their two boundary edges meet the third
  face. These edges lie on the intersection line of the two distinct face
  planes. Their rays are opposite: otherwise two distinct original edges
  would overlap on a segment. The two coplanar faces consequently fill a
  half-plane neighborhood. In particular their combined boundary angle is
  pi, including the case where the third face has a marked flat corner.
* If all three belong to `Q`, the local spherical link and embedded
  manifold condition imply that they fill a planar disk neighborhood.

Thus `Q` is locally convex. A compact connected locally convex subset of a
Euclidean space is convex. One elementary proof joins two points by a
shortest path in the set: local convexity makes this path locally a straight
segment, so it is globally a straight segment. Existence follows from
compactness after starting with any finite polygonal path; connectedness
and local convexity guarantee such a path exists.

Therefore each entire coplanar component is a convex polygon. This step
does **not** assume that the union of an arbitrary pair of coplanar faces
is convex. That assertion would fail at some flat vertices.

Replace each component by its union, and suppress collinear boundary
markers. No new carrier point or vertex is introduced. Every remaining
vertex has precisely three distinct incident facet planes. A vertex that
previously had only two planes lies in the interior of a straight crease
and has been suppressed; a one-plane vertex lies inside a merged facet.

### 2.2 The resulting genuine cubic surface is convex

At a remaining vertex the three edge directions are linearly independent.
The three convex face corners bound a trihedral cone. The bounded solid
lies locally either inside that convex cone or on the complementary side.
In the first case all three incident edges have convex interior dihedral
angles; in the second all three have reflex interior dihedral angles.
There is no mixture at a trihedral vertex.

An edge has the same dihedral sign at both endpoints. Since the graph is
connected, the sign propagates to all its edges. At a vertex exposed by a
generic supporting plane of the carrier's convex hull, the complementary
trihedral possibility is impossible. Thus every edge has the convex sign.

The bounded solid is consequently locally convex everywhere: at facet
interiors, at edges, at the trihedral vertices, and at interior points.
It is compact and connected. The same local-to-global convexity argument
shows that it is convex. This proves the lemma, including its flat cases.

## 3. The three original types bound convex solids

For the tetrahedral and triangular-prism types all vertices have degree
three, so the preceding lemma applies directly.

For the quadrangular-pyramid type, let `B` be its convex quadrangular face
and let `p` be its apex. All original vertices except `p` lie in the plane
of `B`. Full three-dimensional span places `p` outside that plane. The
four triangular side faces are exactly the cones from `p` to the four
boundary edges of `B`. Their union with `B` is the boundary of
`conv(B union {p})`. It is therefore a convex pyramid. If `B` has a flat
corner, the two corresponding side triangles are a coplanar subdivision
of one genuine facet; the convexity assertion is unchanged.

In all cases the original carrier is the boundary of a convex polytope
`K`, with at most five genuine facets. A genuine facet is the union of its
original coplanar faces, and each genuine edge is a union of original edges.
There are no hidden cuts across original faces in this passage.

## 4. A genuine convex polytope with at most five facets is a dome

Apply the same elementary dual-graph classification to `K` after
discarding flat subdivisions. It is a tetrahedron, quadrangular pyramid,
or triangular prism. Each has a facet adjacent along edges to every other
facet:

* any facet of a tetrahedron;
* the quadrangular base of a quadrangular pyramid;
* any quadrangular facet of a triangular prism.

A convex polyhedron with such a distinguished facet is a *dome*. The dome
unfolding theorem says that keeping every other facet hinged to this base
facet, and cutting the other edges, gives a nonoverlapping petal unfolding.
O'Rourke's survey gives the theorem and the face-pair separation proof
[2, pp. 4-5]; his 2013 paper explicitly identifies it as the dome result and
states the stronger edge-neighborhood theorem [3, p. 1].

Apply this theorem to `K`.

## 5. Lift the facet unfolding to all original faces

Use on each original face the rigid placement of the genuine facet that
contains it. Retain original edges inside a genuine facet. Across genuine
facet edges, retain precisely the original subedges belonging to retained
hinges of the dome unfolding; cut every original subedge of a cut genuine
edge.

Each original face remains intact and is moved rigidly. The subdivision
of a genuine facet is connected through its internal original edges; the
base-to-petal hinges connect all the genuine facets. Hence the original
face quotient is connected. Original face interiors in the same genuine
facet are disjoint by embeddedness, and those in different genuine facets
are disjoint by the dome theorem. Marked flat corners and all original
vertex labels are retained. This is an edge unfolding in the original
face model, proving the stated lower bound.

## 6. Two complete proof families in the minimum census

The convex-base pyramid argument in Section 3 works with any number of base
vertices. The cubic lemma in Section 2 also has no size bound. If such a cubic
surface has an original face adjacent along an edge to every other original
face, its merged genuine base facet retains that property: any original
face outside this facet still meets it along its original base edge. Every
other genuine facet contains at least one such original face. The resulting
convex solid is a dome, and Sections 4–5 produce an original-edge unfolding.

Within the 314-type minimum census, these arguments close five pyramid types
and ten cubic-dome types. Only the tetrahedron occurs in both lists. Thus
**14 entire geometric families are closed by these two arguments alone**.
The subsequent [triangular-bipyramid proof](triangular-bipyramid-unfolding.md)
and [one-exception convexity theorem](one-exception-convexity.md) bring the
historical envelope to **31 universally unfoldable families**. The later
[`(7,13,8)` obstruction](convex-faced-seven-vertices.md) changes the active
minimum target to 46 types, of which 15 are closed and 31 remain open.
This is a count of incidence types; every allowed realization of a closed
type is covered by the mathematical argument.

| Original faces | Pyramid types | Cubic-dome types | Distinct closed types |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 1 | 1 |
| 5 | 1 | 1 | 2 |
| 6 | 1 | 1 | 2 |
| 7 | 1 | 3 | 4 |
| 8 | 1 | 4 | 5 |
| Total | 5 | 10 | 14 |

The [census checker](../../../scripts/edge/convex_faced_minima_census.py) verifies
each graph, full face cycle, and base-face witness. Its closure labels refer
to the proof above; the script itself is not a geometric or Lean proof.

## Sources

1. E. Schulte and J. M. Wills, **Convex-Faced Combinatorially Regular
   Polyhedra of Small Genus**, *Symmetry* 4 (2012), 1-14, Section 3.
   https://www.mdpi.com/2073-8994/4/1/1
   The article assumes distinct adjacent facet planes; Section 2 above
   supplies the additional flat-subdivision argument needed here.
2. J. O'Rourke, **Unfolding Polyhedra**, dome discussion and proof,
   pp. 4-5 of the author-hosted PDF.
   https://www.science.smith.edu/~jorourke/Papers/PolyUnf0.pdf
3. J. O'Rourke, **Unfolding Face-Neighborhood Convex Patches:
   Counterexamples and Positive Results**, CCCG 2013, p. 1.
   https://www.science.smith.edu/~jorourke/Papers/PrismatoidsCCCG13Full12Jun13.pdf

The proof deliberately does not invoke the omitted nonconvex lower-bound
argument in the 2019 *Minimal Ununfoldable Polyhedron* abstract. No general
edge-unfoldability assertion for a nonconvex triangular bipyramid is used.
