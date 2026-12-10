# At most three convex nontriangular faces always vertex-unfold

## Main theorem

**Theorem.** Every embedded, topologically convex polyhedral sphere with
at most three nontriangular original faces, all convex, admits a
nonoverlapping vertex unfolding preserving every original face.

There is no bound on the number of triangular faces. Flat marked corners
are allowed. The solid need not be geometrically convex. Connections use
original edges or vertices and retain the noncrossing source cyclic order;
face interiors are disjoint, while additional boundary contacts are allowed.

Thus any convex-faced vertex-ununfoldable polyhedron in this class would
need **at least four nontriangular original faces**. This is an unbounded
pen-and-paper theorem, independent of the finite seven- and eight-face
certificates.

### Exhaustion of the possibilities

The [two-exception theorem](lower-bounds.md) handles at most two
nontriangular faces. With exactly three, name them `Q,R,S`. Their incidence
graph joins a pair when they share an original vertex.

| Configuration | Construction and proof |
| --- | --- |
| No pair meets | The published [tight-polyhedron theorem](https://arxiv.org/pdf/1109.0001) |
| One or two pairs meet | A two-face terminal piece, a triangulated strip, and the third terminal face; Section 2 below |
| All pairs meet, but no vertex belongs to all three | The [ring proof](convex-faced-three-face-ring.md): `Q – D0 – R – D1 – S`, where `D0,D1` are the two complementary triangulated disks |
| All three share a vertex, and some pair meets only there | The [common-vertex proof](convex-faced-three-face-star.md): a two-face terminal piece and a single complementary disk |
| Every pair shares an edge through the common vertex | The [common-vertex fan](convex-faced-three-face-star.md): the three convex corner angles sum to at most `2 pi`, giving one terminal piece |

These alternatives are exhaustive. The component proofs use the
[prescribed-endpoint triangulated-disk construction](lower-bounds.md),
based on Demaine, Eppstein, Erickson, Hart, and O'Rourke's disk theorem.
The ring case additionally uses the elementary fact that a convex
polygon's weak support graph is connected. Every limit, contact, and
noncrossing requirement is addressed in those proofs; no enumeration of
realizations or program output is used.

The next two sections give the terminal-piece lemma and the one/two-contact
case. Section 3 records a further useful four-exception application.

## 1. A terminal block made from two convex faces

Let Q,R be distinct convex faces of a polyhedral sphere that meet in an edge
or a vertex. They have a nonoverlapping planar layout retaining their common
edge, respectively one vertex connection, with a strictly exposed boundary
vertex a belonging to Q but not R.

If they share an edge, develop them on opposite sides of its supporting
line. Their interiors are disjoint. If they share only a vertex v, choose
a supporting line through v for each polygon and rotate them into opposite
closed half-planes with v identified. Again their interiors are disjoint.
There is only one retained vertex connection, so it is noncrossing.

In either case let d be the normal pointing into Q's half-plane. The maximum
of d on Q is positive, whereas its maximum on R is nonpositive. A sufficiently
small generic perturbation of d therefore has a unique maximum a on Q,
strictly above every point of R. This a is off the hinge line, hence outside
Q∩R, and belongs to the topological boundary of Q∪R. The argument works
with flat marked corners: a unique generic maximizer is an actual hull
vertex. Additional accidental boundary contacts are permitted by the
repository's unfolding convention.

After a rigid motion, the entire two-face layout consequently lies in
x≤0 and its intersection with x=0 is only a.

## 2. One or two contacts between the exceptional faces

**Theorem.** Let a topologically convex polyhedral sphere have convex
original faces and at most three nontriangular faces. If its three
nontriangular faces are not pairwise incident, it admits a vertex unfolding.

Here incident means sharing at least one original vertex. The at-most-two
case is already established without convexity in
[the two-exception proof](lower-bounds.md). If the three nontriangular faces are
pairwise disjoint, [the tight-polyhedron theorem](https://arxiv.org/pdf/1109.0001) applies. It remains to
treat the case in which some pair meets but the incidence graph is not a
triangle.

Label the three faces Q,R,S so that Q∩R is nonempty and Q∩S is empty.
The preceding lemma supplies a planar terminal block Q∪R and an exposed
vertex a∈Q\R. In particular a does not belong to S. Because S meets R
in at most an edge, S has an exposed hull vertex b outside R; convexity
and positive area give at least three hull vertices, whereas one common
edge has only two endpoints. Thus b is outside Q∪R as well.

Remove the three exceptional-face interiors. Discard any edges whose two
incident faces were both removed, and split a boundary vertex when removed
faces separate the remaining triangular sectors of its cyclic link. These
operations only cut original edges or separate original vertex copies.

The resulting triangular surface is one disk or one annulus:

- If R and S are disjoint, Q∪R is one contractible cluster and S is a
  disjoint disk. The complement, after the indicated boundary splits, is
  an annulus.
- If R and S meet, the three closed polygonal disks have tree incidence
  Q—R—S. Each successive intersection is one vertex or one full edge,
  and Q∩S is empty. Their union has a disk regular neighborhood, and
  the complement after the boundary splits is a disk.

For completeness, the regular-neighborhood statement is elementary: joining
two closed disks along one boundary edge gives a disk, while joining them at
one boundary vertex gives a pinched disk whose two complementary boundary
sectors become a disk boundary when the vertex is split. Add the third disk
at its disjoint attaching cell and repeat. The surface is a sphere, so no
handle is introduced. Equivalently, after the three face interiors are
removed, each shared-edge deletion or shared-vertex sector split increases
the Euler characteristic by one. With `k` pairwise contacts, where
`k=1` or `2`, the normalized triangular surface has
`chi = 2-3+k`. Connectivity follows from the complement of the one or two
disk regular neighborhoods, giving respectively an annulus or disk.
In the annular case cut a simple original-edge path
between the two boundary components to obtain a disk. Copies of a and b
remain on its boundary.

Apply the established prescribed-endpoint triangulated-disk strip theorem
to these boundary copies of a,b. It develops all triangles into a strip
0≤x≤W, with a its unique leftmost point and b its unique rightmost point.
Place the Q,R terminal block in x≤0 with a at the entry, and place S in
x≥W with b at the exit. The interiors of the three blocks are disjoint.
Every original face occurs once, and the two terminal attachments and the
Q,R connection make the layout connected.

The local connections remain noncrossing. At a or b the added terminal
connection uses the exterior sector of a disk boundary. At a shared vertex
of Q and R, their retained connection separates the complementary triangular
sectors; the boundary splitting put these sectors into separate vertex
copies, so no triangular transition interlaces it. A retained common edge
has the usual two adjacent face sectors. All other transitions are those
of the disk theorem. No original polygon is subdivided. ∎

**Completion.** The remaining pairwise-incident configurations are settled
by the [ring](convex-faced-three-face-ring.md) and
[common-vertex](convex-faced-three-face-star.md) proofs. Pairwise incidence
is distinguished from the existence of a common vertex; both possibilities
are included in the main theorem.

## 3. A general two-terminal-patch version

The same construction proves the following useful sufficient condition.
Suppose two vertex-disjoint closed disk patches contain every nontriangular
face. Suppose each patch has a connected planar development of its intact
faces with disjoint interiors and noncrossing original connections, and
has a boundary vertex copy which is the unique exposed point for some
support line. Require this copy to be accessible through the patch's
original exterior boundary sector, without crossing any retained local
connection of the patch. Then the whole sphere vertex-unfolds.

The complement is a triangulated annulus. Cut it to a disk, use the two
specified exposed boundary vertices as strip endpoints, and attach the two
patch developments in the outer half-planes. Noncrossing is preserved
because each attachment is through a patch boundary sector.

In particular, four convex nontriangular faces are harmless when they split
into two vertex-disjoint pairs, each pair sharing an edge. Each pair is a
disk patch, and Section 1 supplies its required terminal development.

