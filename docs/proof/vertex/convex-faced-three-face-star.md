# Three convex exceptional faces sharing a vertex

## Theorem

Let an embedded topologically convex polyhedral sphere have exactly three
nontriangular original faces `Q,R,S`, all convex. If the three faces share
an original vertex `v`, the sphere has an original-face vertex unfolding.

This is the common-vertex part of the [complete three-exception theorem](convex-faced-three-exceptions.md). The [ring case](convex-faced-three-face-ring.md) handles empty triple intersection.

We use the existing two-convex-face terminal-block lemma and the
prescribed-endpoint triangulated-disk strip theorem. Every face stays
intact, and boundary contacts are allowed.

## 1. The triangular complement is a disk

Distinct faces intersect in at most one full edge or one vertex. Every
pair among `Q,R,S` meets in a contractible set containing `v`. Their triple
intersection is exactly `v`: a second common vertex would force all three
faces to share the edge between those two vertices, whereas a sphere edge
has only two incident faces.

The union `U=Q∪R∪S` is connected and has Euler characteristic

\[
\chi(U)=3-3+1=1.
\]

A small closed regular neighborhood of this face subcomplex in the sphere
is a connected genus-zero surface retracting onto `U`. Its Euler
characteristic is therefore one, so it is a disk. Its complement is a disk
as well.

Equivalently, remove the three exceptional-face interiors, discard edges
incident only to removed faces, and split boundary vertices into their
remaining triangular sectors. Discard every cell not incident to a remaining
triangle, including the isolated vertex `v` when its only incident faces
are `Q,R,S`. The resulting triangular surface is a disk.
These operations introduce only separate copies of original vertices and
cut original edges. They never divide a triangle.

Every vertex of `U` other than `v` belongs to at most two exceptional
faces. Since a polyhedral vertex has at least three incident faces, it is
on the boundary of the triangular complement. Its appropriate copy is
therefore available as a disk attachment point.

## 2. Some pair meets only at `v`

Relabel so that `Q∩S={v}`. Apply the existing terminal-block lemma to
`Q,R`. If they share an edge, retain that edge and develop the two convex
faces on opposite sides of it. If they meet only at `v`, hinge them at
`v` on opposite sides of supporting lines there.

The lemma supplies a strictly exposed boundary vertex `a∈Q\R` of the
complete two-face layout. Because `v∈R`, we have `a≠v`; because
`Q∩S={v}`, we also have `a∉S`.

Choose an exposed vertex `b` of `S` outside `Q∪R`. Such a vertex exists:
`S∩Q={v}`, and `S∩R` is either `v` or one edge through `v`. Their union
therefore contains at most two hull vertices of `S`, while a positive-area
convex polygon has at least three hull vertices. In particular `a≠b`.

Unfold the triangular disk from its boundary copy of `a` to its boundary
copy of `b` into a vertical strip. Attach the `Q,R` terminal block in the
left outer half-plane at `a`, and attach `S` in the right outer half-plane
at `b`.

The interiors are disjoint by strip separation. The terminal attachments
use the exterior boundary sectors of the disk. At any retained `Q,R`
hinge, the triangular-sector boundary splits prevent a disk transition
from interleaving the terminal connection. Thus this is a connected,
noncrossing original-face vertex unfolding.

## 3. Every pair shares an edge

All three shared edges contain `v`. The three face sectors `Q,R,S` are
pairwise adjacent in the cyclic link of `v`. A cycle can contain three
pairwise adjacent vertices only when it has length three. Thus `v` has
degree three and its only incident faces are `Q,R,S`.

Let the three unit edge rays at `v` be `u1,u2,u3`. Convexity identifies
the three polygon corner angles with the spherical distances

\[
\alpha_{12}=d(u_1,u_2),\quad
\alpha_{23}=d(u_2,u_3),\quad
\alpha_{31}=d(u_3,u_1),
\]

each in `(0,π]`. The spherical triangle inequality gives

\[
\alpha_{12}=d(-u_1,-u_2)
\le d(-u_1,u_3)+d(u_3,-u_2)
=2\pi-\alpha_{31}-\alpha_{23}.
\]

Hence their sum is at most `2π`.

Place the three intact convex faces at a single planar copy of `v`, in
their source cyclic order, with disjoint consecutive corner sectors of
these angles. Their total angle fits within one turn. Convexity puts each
whole face inside its corner sector, so their interiors are disjoint.
Retain their common vertex connection; cut the shared edges as needed.
This produces a connected three-face terminal block with a noncrossing
connection at `v`.

The union has positive area and therefore has a convex hull with at least
three extreme points. At most one is the common image of `v`. Choose a
different extreme point `a`, exposed uniquely by a generic support
direction. Any original face-corner copy at this point has a label
different from `v`; by Section 1 it is a boundary attachment point of the
triangular complement. Incidental coincident boundary copies supply no
extra retained hinge.

Place the entire block in the left half-plane with `a` on its supporting
line. Apply the prescribed-endpoint disk theorem to the triangular
complement, starting at the appropriate copy of `a` and ending at any
other boundary vertex. Put that disk's strip to the right of the line.
The strip meets the terminal block only at `a`.

The retained star at `v` is noncrossing, and its attachment at `a` uses
the original exterior boundary sector of the exceptional-face patch.
All other connections belong to the disk unfolding. This completes the
proof. ∎

## Place in the complete theorem

This proof covers every possible common-vertex configuration, including
flat corners. The [ring proof](convex-faced-three-face-ring.md) covers
pairwise contacts without a common vertex; the remaining contact patterns
are handled in the [main theorem](convex-faced-three-exceptions.md).
No configuration with at most three convex nontriangular original faces
remains open.
