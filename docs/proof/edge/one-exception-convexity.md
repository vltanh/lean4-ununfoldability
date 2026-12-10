# Convexity with at most one nontrivalent vertex

## Theorem and application

Let `S` be an embedded polyhedral sphere spanning three dimensions. Its
original faces are positive-area convex planar polygons, distinct faces
meet only in their common original cells, and its original edge graph is
simple and three-connected. Flat original corners and coplanar adjacent
faces are allowed.

**Theorem.** If at most one original vertex has degree greater than three,
then `S` bounds a convex solid.

Consequently, if an original face is adjacent along edges to all the other
original faces, `S` admits an edge unfolding of its intact original faces.
This follows from the convex-dome petal theorem, followed by lifting the
unfolding across the original coplanar subdivisions.

The argument below extends the cubic convexity argument used in the
[five-face lower bound](five-face-convex-lower-bound.md). It is a mathematical
proof, not a completed Lean surface theorem. No Lean compilation or kernel
verification is claimed.

## 1. A planar merging lemma

We first need a version of coplanar merging that does not presume that
the merged region is convex at the exceptional vertex.

**Lemma.** Let `Q` be a finite union of positive-area convex polygons in a
plane, connected through shared positive-length edges. Suppose that `Q` is
locally convex at every point except possibly one point `v`. Then `Q` is
a closed polygonal disk. Its boundary is a simple polygon and every
boundary corner other than `v` is convex. If `v` is absent from `Q`, the
whole region is convex. If `v` belongs to `Q`, the region is star-shaped
about `v`.

**Proof.** Edge connectivity gives connected interior and finite polygonal
paths between any two points of `Q`. For any fixed endpoints, a shortest
path in `Q` exists: take paths of bounded length approaching the infimum,
parameterize them with uniformly bounded speed, use compactness of `Q`,
and pass to a uniformly convergent subsequence. Length is lower
semicontinuous, so the limit minimizes length.

Local convexity forces a shortest path to be straight in a neighborhood
of every interior path point other than `v`. If `v` is absent, a shortest
path between any two endpoints is therefore one straight segment, proving
convexity. If `v` is present, apply this argument to a shortest path from
`v` to an arbitrary `q`. Such a path never revisits `v`, because deleting
the resulting loop would shorten it. It cannot bend anywhere after it
leaves `v`, so it is the segment `[v,q]`. This proves star-shapedness.

It remains to check that the polygonal region has no singular boundary at
`v`. Outside `v`, local convexity and positive-dimensional polygonal
interior give ordinary disk or half-disk neighborhoods. Inside a small
disk centered at `v`, the finite polygonal union is a union of closed
angular sectors. Every ray from `v` meeting `Q` occurs in these local
sectors, by star-shapedness. Their angular directions form a connected
subset of the circle: they are the image of the connected set
`Q` minus `v` under radial projection. That punctured set is connected
because polygon interiors can be joined across shared-edge interior
points, without going through `v`.

Thus the local sectors form either one full disk or one sector with two
distinct boundary rays. They cannot form separate lobes joined only at
`v`. The non-full-circle case has the topology of a half-disk, even if its
angle exceeds pi. The region is therefore a compact planar surface with
boundary. Star-shapedness rules out a hole: the contraction
`q -> (1-t)q + tv` stays in `Q`. A connected compact planar surface with
boundary and no hole is a disk. Its finite polygonal boundary is one
simple cycle. Local convexity outside `v` gives the asserted corner
angles. This proves the lemma.

## 2. Merge coplanar original faces

Choose the exceptional vertex `v`, if it exists. Let `Q` be a maximal
edge-connected collection of original faces in one plane, identified with
their union.

At every original vertex `w != v`, exactly three original faces meet.
The same elementary local argument as in the cubic case proves local
convexity of `Q` at `w`:

- If one face belongs to `Q`, it supplies a convex corner.
- If exactly two belong to `Q`, their boundary edges adjoining the third
  face lie on the intersection of two distinct planes. Their rays are
  opposite, since distinct original edges cannot overlap on a segment.
  The two coplanar faces fill a half-plane neighborhood.
- If all three belong to `Q`, the embedded manifold condition makes
  their union a disk neighborhood.

At nonvertex points the assertion is immediate. The planar lemma applies.
Each entire coplanar component is a polygonal disk; its only possible
reflex corner is `v`. In particular, the merged faces are not assumed
convex before the sign argument.

Replace each such component by its union, and suppress every collinear
boundary marker with only two incident facet planes. A point with one
incident plane lies in a merged face interior. A nonexceptional vertex
with two incident planes lies on their straight intersection line and
is suppressed. Every remaining vertex other than `v` has three distinct
incident facet planes and three genuine edges. Its three edge rays are
linearly independent: dependence would put all three face planes into
one plane, contrary to their distinctness.

The merged surface has the original carrier. Its faces have simple
boundary cycles, and it is still an embedded sphere. Its graph minus `v`
is connected. To see this directly, join two of its vertices by a path
in the sphere minus `v`, put the path in general position with respect to
the finite cells, and replace each part inside a face by a boundary path.
A simple polygon boundary remains connected after deleting one point,
so these replacements can all avoid `v`. This gives a graph path avoiding
`v`. If `v` disappeared during suppression, the whole merged graph is
connected instead.

## 3. Propagate the dihedral sign

At a nonexceptional remaining vertex, the three convex facet corners
bound a genuine trihedral cone. Locally, the bounded solid is either that
convex cone or its complementary side. All three incident edges
therefore have the same dihedral sign: all convex or all reflex.

The graph after deleting `v` is connected, so this sign is the same at
every nonexceptional remaining vertex. There are no loop edges, and every
edge has a nonexceptional endpoint. Thus every genuine edge has the same
sign, including edges incident to `v`.

The convex hull of the carrier is three dimensional and has at least four
vertices. Choose one distinct from `v`. It survives the coplanar merging
and collinear suppression, and a generic supporting plane exposes it.
The complementary trihedral side cannot lie locally inside the hull's
supporting half-space. The sign there is consequently convex. Hence all
genuine edges have convex interior dihedral angles. Original edges
internal to merged facets have flat dihedral angle pi; original subedges
of genuine edges inherit their convex sign.

Apply the standard edge criterion to the **original convex-faced embedded**
surface, including its flat internal subdivision edges: its bounded solid
is convex if every interior dihedral angle is at most pi.
Equivalently, its spherical vertex links, with their consistently
oriented convex turns, bound convex local cones. The solid is then
locally convex at vertices as well as faces and edges. Compactness,
connectedness, and local convexity imply global convexity by the same
shortest-path argument used above. Embeddedness matters in this
criterion; checking turns on a self-intersecting immersed surface would
not suffice.

This proves the convexity theorem, including all allowed flat cases.

## 4. Original-face dome unfoldings

Suppose an original face `B` shares an original edge with every other
original face. After convexity is established, each genuine facet is a
union of original coplanar faces. The genuine facet containing `B` is
adjacent to every genuine facet outside it: any original face of the
latter retains its original edge with `B`.

The convex-dome theorem therefore unfolds the genuine facets by keeping
the base-to-petal edges. Give each original face its containing facet's
rigid placement. Retain the internal original subdivision edges and the
original subedges of retained genuine hinges. Original face interiors
remain pairwise disjoint, and retained whole original edges connect all
faces. This gives the required original-face edge unfolding.

## 5. Consequences for the finite minimum census

The census checks the exceptional vertex and the complete adjacency list
of a base face; these are incidence witnesses for the theorem, not
coordinate certificates. For a new witness of class
`one_exception_dome`, exactly one original vertex has degree greater
than three. The already recorded cubic domes cover the zero-exception
case.

This closes sixteen additional whole incidence families:

| Faces | Additional type identifiers |
| ---: | --- |
| 6 | `CF010` |
| 7 | `CF047`, `CF099`, `CF100`, `CF103` |
| 8 | `CF121`, `CF188`, `CF212`, `CF221`, `CF262`, `CF263`, `CF265`, `CF266`, `CF269`, `CF287`, `CF289` |

Together with the prior pyramid/cubic-dome families there are thirty
closed dome types. The triangular-bipyramid theorem closes one more
type, for **31 universally unfoldable types** in the historical
314-type census. The later [`(7,13,8)` obstruction](convex-faced-seven-vertices.md)
reduces the active minimum target to 46 types: 15 closed and 31 open.
This does not establish the sharp global minimum.

## 6. The degree threshold is sharp for convexity

Allowing two vertices of degree greater than three can produce a nonconvex
solid even with strictly convex faces and no coplanar adjacent faces.
An exact example has the following six vertices:

| Vertex | Coordinates |
| ---: | --- |
| 0 | `(0,0,0)` |
| 1 | `(0,0,1)` |
| 2 | `(1,0,0)` |
| 3 | `(1,1,0)` |
| 4 | `(0,1,0)` |
| 5 | `(1,0,1/2)` |

Its original face cycles are

```
[0,1,4]  [0,1,5,2]  [0,2,3,4]
[2,3,5]  [3,4,5]    [1,4,5]
```

This is incidence type `CF004` in the checked census, with `(V,E,F)=(6,10,6)`.
Vertices `4,5` have degree four; each of the other four vertices has degree
three. The two quadrilaterals are a square and a strictly convex trapezoid;
the four triangles are nondegenerate. Their planes are, in the displayed
order,

```
x=0,  y=0,  z=0,  x=1,  y+2z=1,  x+2y+2z=2.
```

In particular, adjacent planes are distinct and all original face corners
are strict.

The surface bounds the explicit solid

```
0 <= x <= 1,  0 <= y <= 1,
0 <= z <= max(1-y-x/2, (1-y)/2).
```

The roof is a continuous height graph over the unit square, split into
triangles `145` and `345` along `x+y=1`. Its height is positive for `y<1`
and vanishes on the back edge `34`. The three remaining nonbase faces
are the vertical side walls at `x=0`, `y=0`, and `x=1`.

Here is a direct disk argument that also handles that vanishing back
edge. The two roof triangles form a disk with boundary `1,5,3,4`.
Attach face `014` along edge `14`, then face `0152` along the boundary
arc `0,1,5`, then face `235` along the boundary arc `2,5,3`. Each attachment
is a polygonal disk along a boundary arc; the displayed planes and height
description show that no other intersection is introduced. The resulting
disk has boundary `0,2,3,4`. It meets the base square exactly along that
boundary, so the two disks form an embedded sphere with the stated
original cells.

Finally, vertices `1` and `3` belong to the solid, but their midpoint
`(1/2,1/2,1/2)` does not: the roof height there is only `1/4`. The solid
is therefore nonconvex. This example establishes sharpness of the degree
hypothesis in the convexity theorem; no edge-unfolding obstruction is
asserted.

## Sources and scope

- E. Schulte and J. M. Wills, *Convex-Faced Combinatorially Regular
  Polyhedra of Small Genus*, Symmetry 4 (2012), 1-14, Section 3, records
  the ordinary cubic convexity theorem. Its convention excludes
  coplanar adjacent faces; the planar merging argument above supplies
  the extra step used here.
  https://www.mdpi.com/2073-8994/4/1/1
- J. O'Rourke, *Computational Geometry in C*, second edition, Cambridge
  University Press, 1998, Section 4.1.1, states the local dihedral
  characterization of convex polyhedra.
  https://doi.org/10.1017/CBO9780511804120.005
- J. O'Rourke, *Unfolding Polyhedra* (2008), pp. 4-5, gives the dome
  unfolding theorem and the separating-plane proof for two petals.
  https://www.science.smith.edu/~jorourke/Papers/PolyUnf0.pdf
- J. O'Rourke, *Unfolding Face-Neighborhood Convex Patches:
  Counterexamples and Positive Results*, CCCG 2013, Section 1, explicitly
  states the dome theorem and its edge-neighborhood generalization.
  https://www.science.smith.edu/~jorourke/Papers/PrismatoidsCCCG13Full12Jun13.pdf

No claim that this degree criterion is a new literature result is made.
It is included to make the census closure argument explicit and to cover
the flat subdivisions allowed by the current model.
