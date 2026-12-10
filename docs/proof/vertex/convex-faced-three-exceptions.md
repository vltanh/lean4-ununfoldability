# Three convex nontriangular faces: an incidence restriction

**Theorem.** If an embedded topologically convex sphere has exactly three
convex nontriangular original faces, and those faces are not pairwise
incident, then it admits an original-face vertex unfolding. In particular,
a counterexample with exactly three nontriangular faces would require
all three pairs to share an original vertex.

This pen-and-paper proof uses the repository's
[prescribed-endpoint triangulated-disk construction](lower-bounds.md),
based on Demaine, Eppstein, Erickson, Hart, and O'Rourke's disk theorem.
Connections retain the original noncrossing cyclic order. Boundary
contacts are allowed, and only face-interior overlaps are forbidden.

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

## 2. Three exceptional faces: a new positive class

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

**Scope.** A convex-faced counterexample with exactly three nontriangular
faces would therefore require those three faces to be pairwise incident.
This theorem does not settle that remaining configuration. In particular,
it does not replace pairwise incidence by a requirement that the three
faces share one common vertex.

## 3. A general two-terminal-patch version

The same construction proves the following useful sufficient condition.
Suppose two vertex-disjoint closed disk patches contain every nontriangular
face. Suppose each patch has a connected planar development of its intact
faces with disjoint interiors and noncrossing original connections, and
has a boundary vertex copy which is the unique exposed point for some
support line. Then the whole sphere vertex-unfolds.

The complement is a triangulated annulus. Cut it to a disk, use the two
specified exposed boundary vertices as strip endpoints, and attach the two
patch developments in the outer half-planes. Noncrossing is preserved
because each attachment is through a patch boundary sector.

In particular, four convex nontriangular faces are harmless when they split
into two vertex-disjoint pairs, each pair sharing an edge. Each pair is a
disk patch, and Section 1 supplies its required terminal development.

