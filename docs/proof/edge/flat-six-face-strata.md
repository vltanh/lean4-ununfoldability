# The complete flat strata of CF011 and CF045 unfold

This proves a geometric subcase of each incidence family, not closure of
either entire family. It uses the already established flat-safe
one-exception convexity theorem and the convex-dome unfolding theorem.
No Lean is involved.

## Statement

Let S be an eligible embedded convex-faced polyhedral sphere of incidence
CF011 or CF045. Faces have positive area; marked flat polygon corners and
coplanar adjacent faces are permitted; original vertices are distinct; and
the carrier spans three dimensions. If any two adjacent original faces are
coplanar, or any original face has a corner of angle pi, then S admits a
connected edge-tree unfolding of all its intact original faces, with
pairwise disjoint face interiors.

The exact census degree data are:

| Family | V,E,F | Original vertex degrees |
| --- | --- | --- |
| CF011 | 7,11,6 | deg(0)=...=deg(5)=3; deg(6)=4 |
| CF045 | 8,12,6 | deg(0)=...=deg(7)=3 |

CF011 has faces 0132, 016, 2354, 456, 0246, 1356. CF045 has
faces 0132, 0154, 0264, 4576, 2376, 1375. These lists are taken
directly from `data/edge/convex_faced_minima_census.json.gz`.

## Proof

**1. The carrier is convex, including all flat cases.** Both degree lists
satisfy the hypothesis that at most one original vertex has degree greater
than three. The theorem in [one-exception convexity theorem](one-exception-convexity.md)
therefore makes S the boundary of a full-dimensional convex polytope K.
This invocation does not assume that adjacent faces are noncoplanar.

**2. A marked flat corner also forces a coplanar adjacency.** Suppose an
original face has a flat corner at v. The two incident edge rays are
opposite, so v is an interior point of a nontrivial segment of K. Hence v
is not a genuine vertex of K. A boundary point of a three-dimensional
convex polytope that is not a vertex lies either in the relative interior
of a genuine facet or in the relative interior of a genuine edge. In the
first case all original faces incident to v lie in one plane. In the
second they lie in the two planes of the genuine facets incident to that
edge. If no consecutive original faces were coplanar, every original edge
incident to v would lie on the intersection line of these two planes.
There are at least three such edges, but only two ray directions on a
line. Two distinct original edges would then overlap on a positive-length
segment, contrary to the stipulated cell intersections. Thus there is a
coplanar adjacent pair in either case.

**3. Merge complete genuine facets.** Every original face lies in a
supporting plane of K and hence in one genuine facet. The original faces
contained in a fixed genuine facet tile its convex polygon. Their
edge-adjacency graph is connected: a generic polygonal path between two
face-interior points, inside the facet and avoiding the finite original
vertex set, crosses only shared-edge interiors. Consequently merging all
edge-connected coplanar components produces exactly the genuine facets.
No cut across an original face is introduced. By Step 2 and the hypothesis,
at least one merge occurs. Since there were six original faces, K has at
most five genuine facets.

**4. Unfold the genuine facets.** A full-dimensional convex three-polytope
with at most five facets is a tetrahedron, a quadrangular pyramid, or a
triangular prism. Each has a facet adjacent to every other facet: any
tetrahedral facet, the pyramid base, or a quadrangular prism facet,
respectively. Thus K is a convex dome. Its petal unfolding keeps all other
facets hinged to that base and has disjoint facet interiors. This is the
classification and dome result used in
[five-face lower bound](five-face-convex-lower-bound.md).

**5. Lift to the original faces and obtain a tree.** Give each original
face the rigid planar placement of its containing genuine facet. Keep all
original adjacencies within a genuine facet, and all original subedges
along each retained genuine hinge. This is a connected original-face
adjacency graph. Original faces in one genuine facet have disjoint
interiors because they tile that facet; original faces in different
genuine facets have disjoint interiors by the dome unfolding.

Choose any spanning tree of this retained original-face adjacency graph,
and cut its other adjacencies. The placements remain unchanged and
connected, and each original face remains intact. By planar duality on
the original sphere, the complementary original cut edges form a primal
spanning tree. This is the required original-edge tree unfolding.

Therefore the complete flat stratum of either incidence is closed. The
remaining cases have six distinct genuine facets and strictly convex
original face corners. This argument makes no claim about that remaining
strict stratum.
