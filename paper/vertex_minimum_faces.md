---
title: "The six-face lower bound: complete classification and unfolding certificates"
author: "Research draft"
date: "9 December 2026"
fontsize: 11pt
documentclass: article
geometry:
  - margin=0.8in
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{amsmath,amssymb,mathtools,microtype,xurl,etoolbox}
  - \setlength{\emergencystretch}{3em}
  - \AtBeginEnvironment{longtable}{\small}
abstract: |
  Every embedded, topologically convex polyhedron with at most six faces admits a nonoverlapping vertex unfolding preserving all original faces, including concave faces and flat corners. Together with the companion seven-face construction, this proves that the minimum number of faces of a vertex-ununfoldable polyhedron in this class is exactly seven. We give an exhaustive classification of the six-face incidence types and complete constructive proofs for every case. The finite certificates consist of explicitly printed support-pair models, face paths, symmetry counts, and decision tables; their verification requires no program or external search result. The remaining minimum-vertex and minimum-edge questions satisfy 7 to 10 vertices and 12 to 15 edges. No Lean formalization is claimed.
---

# The result and the class of polyhedra

A vertex unfolding keeps every original polygonal face intact and uses
selected original vertices or edges to connect isometric planar copies of
the faces. The interiors of the faces must be pairwise disjoint, and the
retained connections must be noncrossing in the cyclic neighborhood of
each original vertex. Arbitrary new contacts do not serve as hinges.

An embedded polyhedral sphere is **topologically convex** if its
vertex-edge-face incidence structure is that of a convex polyhedron.
Its actual faces may be concave, and a face may have a flat corner.
Faces are simple nondegenerate planar polygonal disks; two distinct
closed faces meet only in their common edge, their common vertex, or
the empty set. These are the conventions of [1].

**Theorem.** Every embedded, topologically convex polyhedron with at
most six faces has a vertex unfolding preserving every original face.
Consequently, the construction in [3] gives

\[
\boxed{F_{\min}=7.}
\]

The separate vertex and edge questions remain open, with

\[
\boxed{7\le V_{\min}\le10,\qquad12\le E_{\min}\le15.}
\]

We first classify the incidence types. We then supply the two-exceptional-face
strip theorem, the small-case reduction, and complete constructions for the
four remaining six-face types. The longer tables are part of the proof.

# Exhaustive six-face classification


The small-case proof below covers
\(V\le6\) and \(F\le5\). Consider \(F=6\). The dual is a simple,
3-connected planar graph on six vertices, with nine to twelve edges.

Complete the dual to a maximal planar graph without adding vertices.
There are exactly two such six-vertex triangulations. If there is no
degree-three vertex, the average degree four forces all degrees to be four;
the complement is a perfect matching, giving the octahedron. Otherwise,
deleting a degree-three vertex gives the unique five-vertex triangulation,
the triangular bipyramid. Its faces are equivalent, so reinsertion yields
the unique other type, a tetrahedron stacked twice.

For an explicit deletion check, write the latter as \(K_4\) on \(1,2,3,4\),
with vertex \(5\) adjacent to \(1,2,3\) and vertex \(6\) adjacent to \(1,2,4\).
Its degrees are \(5,5,4,4,3,3\).

For eleven edges, remove one edge while preserving 3-connectivity.
All octahedral edges are equivalent, giving degree sequence
\((4,4,4,4,3,3)\). In the stacked graph, edges incident to \(5\) or \(6\)
cannot be removed. Removing \(12\) gives the octahedral deletion type;
removing any of \(13,14,23,24\) gives type \((5,4,4,3,3,3)\).
Removing \(34\) creates the 2-vertex cut \(\{1,2\}\), so is excluded.

For ten edges, remove one more edge from those valid eleven-edge types.
This is exhaustive because adding an edge cannot destroy 3-connectivity.
From the first type, eligible deletions join degree-four vertices; one
orbit creates a 2-cut and the other gives \((4,4,3,3,3,3)\).
From the stacked graph with \(13\) removed, the eligible edges are \(12,14,24\).
Removing \(14\) gives a pentagonal pyramid; the other two give the same
\((4,4,3,3,3,3)\) type.

That last type is unique. Its two degree-four vertices must be adjacent:
otherwise the other four induce a matching, giving a 2-cut. If they miss
the same remaining vertex, the graph contains \(K_{3,3}\). Otherwise the
other four induce a path of length three, determining the graph uniquely.

For nine edges the graph is cubic. Its complement is a simple 2-regular
graph on six vertices, hence a six-cycle or two triangles. The latter gives
the nonplanar \(K_{3,3}\); the former gives the triangular prism.

Thus there are exactly seven six-face incidence types:

| Vertices | Face sizes | Positive argument |
| --- | --- | --- |
| 5 | \(3,3,3,3,3,3\) | All triangular |
| 6 | \(5,3,3,3,3,3\) | One nontriangular face |
| 6 | \(4,4,3,3,3,3\) | Two nontriangular faces |
| 7 | \(4,4,4,4,3,3\) | Four-quadrilateral strip construction |
| 7 | \(5,4,4,3,3,3\) | Pentagon-terminal strip construction |
| 8 | \(4,4,4,4,4,4\) | Cube strip construction |
| 8 | \(5,5,4,4,3,3\) | Twice-truncated tetrahedron construction |

A putative seven-vertex type with two pentagons and four triangles is
invalid: its dual has two universal vertices whose deletion disconnects
the other four. Equivalently, its pentagons meet in an edge and another vertex.

# At most two nontriangular faces


**Every embedded, topologically convex polyhedral sphere with at most two
nontriangular faces has a nonoverlapping vertex unfolding that preserves every
original face.**

Consequently, a vertex-ununfoldable polyhedron in this class must have **at
least three nontriangular faces**. The theorem includes the earlier result for
polygonal pyramids, but also permits arbitrary triangulated geometry between
the exceptional faces.

Here a vertex unfolding may split copies of original vertices and keep faces
connected only at selected original vertex contacts. No cut through a face
interior is permitted. Topological convexity ensures that two distinct faces
intersect in an edge, a vertex, or the empty set.

The proof is an application of the prescribed-endpoint disk theorem in
Demaine, Eppstein, Erickson, Hart, and O'Rourke,
*Vertex-Unfoldings of Simplicial Polyhedra* [4],
18 July 2001, Theorem 1, with the strip construction in Section 2. The
two-exceptional-face consequence is derived below; its novelty is not asserted.

## The prescribed-endpoint disk result

The cited theorem supplies an **unfolding path between any two prescribed
distinct boundary vertices of a triangulated topological disk**. An unfolding
path covers every triangle exactly once. Its successive blocks are either one
triangle or a pair of triangles sharing an edge. The entry and exit of a
one-triangle block are distinct vertices; those of a two-triangle block are the
endpoints of the shared edge.

Unlike a facet path, an unfolding path can use the two-triangle blocks. This
distinction matters: two triangles sharing diagonal \(AC\) need not have a facet
path from \(A\) to \(C\), whereas they do form an unfolding-path block.

The strip construction can retain the prescribed boundary vertices as the
leftmost and rightmost points of the complete layout. The following explicit
argument verifies the only additional geometric issue: a two-triangle block.

## A two-triangle block fits between its prescribed endpoints

Let the block consist of triangles \(STU\) and \(STV\). Write the angles at \(S\) as
\(\alpha,\beta\), and the angles at \(T\) as \(\gamma,\eta\). The positive third angles of the two
triangles give

\[
\alpha+\beta+\gamma+\eta<2\pi.
\]

Thus at least one of \(\alpha+\beta\) and \(\gamma+\eta\) is strictly less than \(\pi\). Relabel the
shared endpoints if necessary so that

\[
\alpha+\beta<\pi.
\]

Cut the shared edge and retain only the vertex connection at \(S\). Put \(S\) at
the origin. Place the ray \(SU\) at angle \(\pi/2-\varepsilon_1\) and the first copy of \(ST\) at
angle \(\pi/2-\varepsilon_1-\alpha\). Place \(SV\) at angle \(-\pi/2+\varepsilon_2\) and the second copy of \(ST\)
at angle \(-\pi/2+\varepsilon_2+\beta\), for sufficiently small positive \(\varepsilon_1,\varepsilon_2\).

The two triangle sectors are disjoint because

\[
\alpha+\beta+\varepsilon_1+\varepsilon_2<\pi.
\]

They both lie strictly in the right half-plane except for \(S\). If \(\ell=|ST|\),
their relevant horizontal coordinates are

\[
\begin{array}{ll}
x(U)=|SU|\sin\varepsilon_1,&
x(T_1)=\ell\sin(\alpha+\varepsilon_1),\\
x(V)=|SV|\sin\varepsilon_2,&
x(T_2)=\ell\sin(\beta+\varepsilon_2).
\end{array}
\]

As the positive \(\varepsilon_i\) tend to zero, the first column tends to zero and the
second column tends to strictly positive values. Hence both third vertices
lie strictly before the farther copy of \(T\). Choose the small perturbations
generically so \(x(T_1)\ne x(T_2)\). The union then fits in a vertical strip whose
unique leftmost point is \(S\) and whose unique rightmost point is a copy of \(T\).
Both triangles are isometric to the originals and meet only at \(S\).

If the prescribed traversal goes from \(T\) to \(S\), rotate the complete block
through \(\pi\) and translate it. Thus the block fits a strip with the prescribed endpoint labels
in either order. A single triangle has the usual analogous strip placement.
Concatenating the blocks gives a nonoverlapping unfolding of the disk between
its two prescribed boundary vertices, with those vertices the unique extreme
points of the complete layout.

The two-triangle block may introduce a branch at its retained vertex. This is
allowed in a vertex unfolding; it is not an assertion that the face contact
graph must itself be a simple path.

**Noncrossing connections.** The disk theorem's recursive wing construction
can be drawn without crossings: it removes a boundary triangle or splits into
subdisks, and concatenates their paths only at boundary endpoints of pieces
with disjoint interiors. Choosing the farther copy of \(T\) does not impose
a new topological restriction. In the disk's unfolding path, an edge-node
\(ST\) covers exactly its two incident triangles. Replace that node by the
vertex-hinged two-triangle block. At the retained endpoint \(S\), the incoming
connection is expanded into a three-way connection with the two adjacent
triangle sectors. At the other endpoint \(T\), the outgoing connection can be
assigned to either adjacent triangle sector. Moving it from the shared-edge
ray into either sector crosses no other connection: neither triangle occurs
anywhere else in the unfolding path. This is a local replacement inside those
two otherwise unused sectors of the cyclic link. It therefore preserves the
noncrossing connections of the disk construction while allowing the
geometrically farther copy to be chosen. Reversing the traversal exchanges
incoming and outgoing roles and gives the same conclusion. Attaching an
additional face at a boundary endpoint uses the exterior boundary sector and
likewise creates no crossing connection.

## Reduce the triangular part to a disk

Choose two distinct faces \(Q,R\) containing every nontriangular face. If fewer
than two nontriangular faces exist, choose triangular faces for the remaining
positions. Every face other than \(Q,R\) is now a triangle.

Choose a strictly exposed convex-hull vertex \(a\) of \(Q\) outside \(Q\cap R\), and a
strictly exposed convex-hull vertex \(b\) of \(R\) outside \(Q\cap R\). These choices
exist: a nondegenerate simple polygon has at least three exposed hull
vertices, while the two faces share at most one edge and its two endpoints.
In particular, \(a\ne b\).

Remove the interiors of \(Q\) and \(R\). The remaining triangular surface can be
cut along original edges, and split at original vertices when necessary, into
a single triangulated disk containing copies of \(a\) and \(b\) on its boundary:

- If \(Q\) and \(R\) are disjoint, their complement is a triangulated annulus.
  Cut along a simple edge path joining its two boundary components. Taking a
  shortest such path makes its interior disjoint from both boundary
  components. Cutting it turns the annulus into a disk.
- If they share an edge, the complement of the union of their closed faces is
  already a disk. The common edge is not part of the triangular surface.
- If they share exactly one vertex, the complement has two boundary sectors
  at that vertex. Split those sectors into two vertex copies. The resulting
  surface is a disk: its single boundary traverses the boundary of \(Q\) and
  then that of \(R\). Equivalently, the split increases its Euler characteristic
  from zero to one while preserving connectedness.

These operations do not divide a triangle or introduce a new geometric
vertex. Boundary copies still carry the original vertex labels and geometry.

Flat corners of \(Q\) or \(R\) cause no problem: the chosen attachment vertices
are strictly exposed vertices of their convex hulls, not arbitrary boundary
vertices. Other collinear boundary vertices remain part of the intact face.
Triangular faces are nondegenerate because each is a two-dimensional polygonal
disk. The block argument also permits a flat dihedral angle between two such
triangles; its strict inequality uses their positive third angles, not the
dihedral angle.

## Attach the two intact polygonal faces

Apply the prescribed-endpoint disk construction to the copies of \(a\) and \(b\).
Place its complete layout in a strip

\[
0\le x\le W,
\]

with \(a\) its unique leftmost point and \(b\) its unique rightmost point.

Rotate and translate \(Q\) so it lies in \(x\le 0\), with its exposed vertex \(a\) at
the strip's entry. Its supporting line meets \(Q\) only at \(a\). Independently
place \(R\) in \(x\ge W\), with its exposed vertex \(b\) at the strip's exit and no
other point on that supporting line.

The disk layout, \(Q\), and \(R\) therefore have pairwise disjoint interiors. They
form one connected planar set through the two selected original vertex
contacts. Each original face appears once and remains intact. This proves
the theorem.

# The small-case reduction

## A quadrilateral strip lemma

Call a pair of vertices of a polygon *strip-admissible* if a rigid planar
placement puts the polygon between two parallel vertical supporting lines,
with the selected vertices as its unique leftmost and rightmost points.

**Lemma.** Every simple nondegenerate quadrilateral has a strip-admissible
pair of opposite vertices. If the quadrilateral is strictly convex, both
pairs of opposite vertices are strip-admissible.

**Proof.** In a strictly convex quadrilateral, the diagonals intersect in their
interiors. Project perpendicular to one diagonal. Its two endpoints have the
same projected coordinate, while the endpoints of the other diagonal lie
strictly on opposite sides of that coordinate. Thus the latter pair gives the
two unique supporting points. Interchange the diagonals for the other pair.

If the quadrilateral is concave or has a flat corner, its reflex or flat
vertex lies in the closed triangle formed by the other three vertices. In
the flat case it lies in the relative interior of one side of that triangle.
Choose the opposite-vertex pair not containing that vertex. Any two vertices
of a nondegenerate triangle can be made its unique leftmost and rightmost
vertices: take projection
perpendicular to the median from its third vertex. The entire quadrilateral
lies in that triangle, so the same supporting lines expose the selected
vertices uniquely. This includes flat corners without a limiting argument. \(\square\)

## Every triangular prism is vertex-unfoldable

Here “triangular prism” specifies the combinatorial type; parallel bases and
geometric convexity are not assumed. Label its two triangular faces \(ABC\) and
\(DEF\), its three joining edges \(AD,BE,CF\), and its lateral faces

\[
Q_1=ABED,\qquad Q_2=BCFE,\qquad Q_3=CADF.
\]

**Lemma.** At least one lateral quadrilateral is strictly convex.

**Proof.** Let the three lateral face planes be \(\Pi_1,\Pi_2,\Pi_3\).
They are distinct: equality of two would put all six vertices in one plane.
Their pairwise intersection lines contain \(AD,BE,CF\) respectively. These three
lines are either parallel or concurrent. The possibility that they are the
same line would make a triangular face degenerate.

If the three lines are parallel, each lateral face is a simple quadrilateral
with two opposite sides on distinct parallel lines, hence is a strictly
convex trapezoid.

Otherwise they meet at a point \(O\). The three joining edges are pairwise
disjoint, so at most one of their closed segments contains \(O\). Choose the
lateral quadrilateral joining the other two segments. Each of those segments
lies wholly on one open ray from \(O\).

In affine coordinates along the two rays, this quadrilateral has vertices

\[
(b,0),\quad(0,c),\quad(0,f),\quad(e,0),
\qquad b,c,e,f>0.
\]

Simplicity forces \(b<e\) and \(c<f\), or \(b>e\) and \(c>f\): opposite orders would
make the two connecting edges cross. In either case its four turns have the
same strict sign, so it is strictly convex. \(\square\)

**Theorem.** Every embedded topologically convex triangular prism has a
vertex unfolding preserving all five faces.

**Proof.** The two opposite-vertex pairs in each lateral face are

| Face | Choices |
| --- | --- |
| \(ABED\) | \(AE\) or \(BD\) |
| \(BCFE\) | \(BF\) or \(CE\) |
| \(CADF\) | \(CD\) or \(AF\) |

The six possible pairs form the six-cycle

\[
A-E-C-D-B-F-A.
\]

Choose one admissible pair for each quadrilateral, using the quadrilateral strip lemma. At least
one quadrilateral is strictly convex, by the strict-convexity lemma, so for that face either pair
is available. Of the eight choices of one pair per face, six form a three-edge
path in this cycle. The other two are its alternating three-edge matchings.
These two bad choices differ in all three pairs. Therefore, after fixing
admissible choices for two faces, at least one of the two choices for a
strictly convex third face gives a path.

The cycle alternates between vertices of \(ABC\) and vertices of \(DEF\). Hence
the three-edge path has one endpoint in each triangular face. Place \(ABC\)
to the left of a supporting line through its selected endpoint, then place
the three quadrilaterals in successive strips using the chosen admissible
pairs, and finally put \(DEF\) to the right of a supporting line through the
last endpoint.

The interiors occupy disjoint strips or outer half-planes. Unique supporting
points ensure that adjacent pieces meet only at the selected original vertex,
including when an unselected corner is flat. The four hinge vertices are
distinct, so the connections do not cross in any original vertex
neighborhood. All five faces remain intact. \(\square\)

## Six vertices suffice for the positive theorem

Let \(V,E,F\) denote the counts of a topologically convex polyhedron. Its graph
is simple and 3-connected, so every vertex has degree at least three. Euler's
formula and the sum of face degrees give

\[
\sum_{\text{faces }f} (|f|-3)
=2E-3F=3V-6-E,
\qquad E\ge\lceil3V/2\rceil.
\]

Every nontriangular face contributes at least one to the left side.

For \(V\le 5\), the displayed excess is at most one. For \(V=6\) and \(E\ge 10\), it is
at most two. The two-exceptional-face theorem therefore covers all these
cases.

The remaining possibility is \(V=6,E=9\). Every vertex then has degree three.
The complement of this graph is a simple 2-regular graph on six vertices,
so it is either a six-cycle or two disjoint triangles. The second possibility
would make the original graph \(K_{3,3}\), which is nonplanar. The complement of
a six-cycle is the triangular-prism graph. Its unique polyhedral embedding
has the faces in the triangular-prism theorem, so it too has a vertex unfolding.

Thus every polyhedron with at most six vertices is vertex-unfoldable.

Finally, \(2E\ge 3V\) and \(E=V+F-2\) imply

\[
V\le2F-4.
\]

If \(F\le 5\), then \(V\le 6\), so these polyhedra are also vertex-unfoldable. The
claimed lower bounds follow, with \(E=V+F-2\ge 11\) for any counterexample. \(\square\)

# Three further six-face types

Pen-and-paper research draft. All original faces remain intact. These
arguments use the preceding strip lemmas, together with the
following strengthening: if a quadrilateral has one reflex or flat corner,
**every pair among its other three vertices is strip-admissible**. Its convex
hull is a triangle, and any pair of vertices of a triangle can be its unique
leftmost and rightmost points. A strictly convex quadrilateral permits both
opposite pairs.

In each displayed face path, the intervening letter is the retained vertex
hinge. Put the listed faces in successive strips, using the chosen vertices
as unique extrema. An endpoint face needs only its one listed hinge to be an
exposed hull vertex. The hinge labels in each path below are distinct, so
the original cyclic connections do not cross.

## Four quadrilaterals and two triangles on seven vertices

**Theorem.** Every embedded topologically convex realization of the following
face complex is vertex-unfoldable:

\[
\begin{array}{ll}
Q_1=(A,B,F,D),&Q_2=(A,C,G,E),\\
Q_3=(B,C,G,F),&Q_4=(D,E,G,F),\\
X=(A,E,D),&Y=(A,C,B).
\end{array}
\]

This is the combinatorial cube with one edge contracted.

### Opposite-pair choices

Choose one strip-admissible opposite pair in each quadrilateral. Encode the
choices by four bits:

| Face | Bit 0 | Bit 1 |
| --- | --- | --- |
| \(Q_1\) | \(AF\) | \(BD\) |
| \(Q_2\) | \(AG\) | \(CE\) |
| \(Q_3\) | \(BG\) | \(CF\) |
| \(Q_4\) | \(DG\) | \(EF\) |

Two combinatorial symmetries act on these bits:

\[
(a,b,c,d)\longmapsto(b,a,1-c,1-d),\qquad
(a,b,c,d)\longmapsto(a,b,d,c).
\]

They arise respectively from exchanging \(B,C\), \(D,E\), \(F,G\), and
from exchanging \(B,D\), \(C,E\).

The following five rows cover twelve of the sixteen bit assignments.
Every path is checked simply by reading its two hinge vertices in each
internal quadrilateral.

| Representative | Its full symmetry orbit | Strip path |
| --- | --- | --- |
| 0001 | 0001, 0010 | \(Q_1-F-Q_4-E-X-A-Q_2-G-Q_3-B-Y\) |
| 0100 | 0100, 1011 | \(Q_3-G-Q_4-D-X-E-Q_2-C-Y-A-Q_1\) |
| 0101 | 0101, 0110, 1001, 1010 | \(X-A-Q_1-F-Q_4-E-Q_2-C-Y-B-Q_3\) |
| 1100 | 1100, 1111 | \(X-E-Q_2-C-Y-B-Q_1-D-Q_4-G-Q_3\) |
| 1101 | 1101, 1110 | \(Q_4-E-Q_2-C-Y-A-X-D-Q_1-B-Q_3\) |

The remaining assignments are 0000, 0011, 1000, 0111. Applying the first
symmetry if needed makes the assignment \(a000\), with \(a\in\{0,1\}\).
If any of \(Q_2,Q_3,Q_4\) is strictly convex, flip its bit; the result
belongs to the preceding table.

It remains to consider \(Q_2,Q_3,Q_4\) with respective reflex or flat
vertices

\[
r_2\in\{C,E\},\qquad r_3\in\{C,F\},\qquad r_4\in\{E,F\}.
\]

The extra hull-pair choices give the following six exhaustive cases.

| \(a\) | Condition | Strip path |
| --- | --- | --- |
| 0 | \(r_3=C\) | \(Q_1-F-Q_3-B-Y-A-Q_2-G-Q_4-D-X\) |
| 0 | \(r_3=F,\ r_4=E\) | \(Q_1-F-Q_4-D-X-A-Q_2-G-Q_3-B-Y\) |
| 0 | \(r_3=r_4=F,\ r_2=C\) | \(Q_2-E-X-D-Q_4-G-Q_3-B-Y-A-Q_1\) |
| 0 | \(r_3=r_4=F,\ r_2=E\) | \(Q_2-C-Y-B-Q_3-G-Q_4-D-X-A-Q_1\) |
| 1 | \(r_2=E\) | \(Q_2-C-Y-A-X-D-Q_1-B-Q_3-G-Q_4\) |
| 1 | \(r_2=C\) | \(Q_2-E-X-A-Y-B-Q_1-D-Q_4-G-Q_3\) |

For example, in the first row \(Q_3\) uses the adjacent pair \(FB\).
Both vertices belong to its triangular hull because its exceptional corner
is \(C\). Every other non-opposite pair in the table is justified in
exactly this way. An exceptional endpoint face is attached at a hull
vertex. Thus every listed placement is valid, proving the theorem.

## One pentagon, two quadrilaterals, three triangles on seven vertices

**Theorem.** Every embedded topologically convex realization with faces

\[
\begin{gathered}
P=(A,C,B,D,E),\\
Q=(O,H,A,E),\qquad R=(O,D,B,H),\\
T=(O,E,D),\qquad U=(A,H,C),\qquad W=(B,C,H)
\end{gathered}
\]

has a vertex unfolding.

The pentagon has at least three strictly exposed hull vertices. We place it
at one end of a strip layout of the remaining five faces.

A useful device is a **strip cycle**. List a closed cycle of five distinct
vertices, with the five side faces assigned to its five edges. If each face
admits its assigned pair as strip extrema, cut the cycle at any selected
vertex and lay it out as a chain. Copies of the cut vertex become the two
extreme points. If at least three cycle vertices belong to \(P\), one of
them is exposed in \(P\), since any two three-element subsets of the five
pentagon vertices intersect. Attach \(P\) to the corresponding endpoint.

Choose admissible diagonals of \(Q,R\), with bit conventions

\[
Q:\ 0=OA,\ 1=HE;\qquad R:\ 0=OB,\ 1=DH.
\]

If their bits differ, use the following strip cycles:

| Bits | Vertex cycle | Faces in the same order |
| --- | --- | --- |
| 01 | \(O,A,C,H,D,O\) | \(Q,U,W,R,T\) |
| 10 | \(O,B,C,H,E,O\) | \(R,W,U,Q,T\) |

Each cycle contains three vertices of \(P\), so the preceding device applies.
If the bits agree and either quad is strictly convex, flip that bit.

For bits 00, both quads can therefore be assumed concave or flat, with
exceptional corners \(r_Q\in\{H,E\}\), \(r_R\in\{D,H\}\). If \(r_Q=H\),
use the cycle
\[
O,E,A,C,B,O
\quad\text{with faces}\quad T,Q,U,W,R.
\]
If \(r_R=H\), use the cycle
\[
O,A,C,B,D,O
\quad\text{with faces}\quad Q,U,W,R,T.
\]
Both contain four pentagon vertices. The only remaining case is
\(r_Q=E,\ r_R=D\). For each of the three possible attachment vertices
\(A,B,C\), the following path unfolds the five side faces:

| Attachment vertex of \(P\) | Side-face path |
| --- | --- |
| \(A\) | \(A-Q-H-U-C-W-B-R-O-T\) |
| \(B\) | \(B-R-H-W-C-U-A-Q-O-T\) |
| \(C\) | \(C-U-A-Q-H-W-B-R-O-T\) |

The pair used at each exceptional quad avoids its exceptional corner.
At least one of \(A,B,C\) is exposed in \(P\), so one of these paths applies.

For bits 11, the exceptional corners are
\(r_Q\in\{O,A\}\), \(r_R\in\{O,B\}\). If \(r_Q=O\), use
\[
E,A,C,H,D,E
\quad\text{with faces}\quad Q,U,W,R,T.
\]
If \(r_R=O\), use
\[
D,B,C,H,E,D
\quad\text{with faces}\quad R,W,U,Q,T.
\]
Again four pentagon vertices occur. In the last case \(r_Q=A,\ r_R=B\),
use one of the following three paths:

| Attachment vertex of \(P\) | Side-face path |
| --- | --- |
| \(A\) | \(A-U-C-W-H-Q-O-R-D-T\) |
| \(B\) | \(B-W-C-U-H-Q-O-R-D-T\) |
| \(D\) | \(D-R-O-T-E-Q-H-U-C-W\) |

At least one of \(A,B,D\) is exposed in \(P\). This exhausts the four
diagonal choices and proves the theorem. Every hinge list uses distinct
original vertices, including the degree-four vertex \(H\).

## Every geometric cube vertex-unfolds

**Theorem.** Every embedded topologically convex polyhedron with the
combinatorial type of a cube has a vertex unfolding, allowing concave or
flat quadrilateral corners.

Use binary vertex labels \(0,\ldots,7\), with the cycles

\[
\begin{array}{lll}
F_0=(0,2,6,4),&F_1=(1,3,7,5),&F_2=(0,1,5,4),\\
F_3=(2,3,7,6),&F_4=(0,1,3,2),&F_5=(4,5,7,6).
\end{array}
\]

### At most four faces can have nonconvex or flat corners

At a degree-three vertex, no two incident faces can have reflex or flat
corners. Such faces share an edge; a reflex or flat corner includes the ray
opposite that edge in its interior or boundary. If both faces did this,
their intersection would continue past the endpoint along that ray,
contrary to the required single-edge intersection. Thus exceptional corners
on different quadrilaterals have distinct vertex labels.

The vertices span three-dimensional space, and their convex hull has at
least four vertices. None of those hull vertices is a reflex or flat corner
of an incident face: a nonconvex quadrilateral corner lies in the triangle
of its other three vertices. Therefore there are at most four exceptional
corners, and hence at most four non-strictly-convex faces.

### The all-strictly-convex case

A strictly convex quadrilateral that is not a parallelogram has a
strip-admissible adjacent pair. To see this, suppose no adjacent pair were
strictly antipodal. Whenever a linear functional has a specified vertex as
its unique maximum, the opposite vertex must be its unique minimum.
The open normal cones at opposite vertices must therefore be negatives
of one another. Their boundary rays show that each pair of opposite edges
is parallel, making the quadrilateral a parallelogram.

If some face is not a parallelogram, use a cube symmetry to make its
admissible adjacent pair \(0,2\) on \(F_0\). The path

\[
F_2-5-F_1-3-F_4-0-F_0-2-F_3-7-F_5
\]

uses opposite pairs in every other internal face, so it supplies the
unfolding.

If all six faces are parallelograms, unfold \(F_0,F_2\) to opposite sides
of their common edge \(04\), retaining that edge as one two-face block
\(B\). This unfolding has no overlap. Put \(0\) at the planar origin and
write \(4=a\), \(2=b\), \(1=c\), so the two faces are the parallelograms
spanned by \((a,b)\) and \((a,c)\). The vectors \(b,c\) lie on opposite
sides of the line through \(a\).

Choose a linear functional \(\ell\) with
\(\ell(b)<0<\ell(c)\) and \(\ell(a)>0\): start with a functional
perpendicular to \(a\), with the required signs on \(b,c\), and perturb it
slightly. Then \(2=b\) is the unique minimum and \(5=a+c\) the unique
maximum of the whole block. It fits a strip with terminal vertices \(2,5\).
The block path

\[
F_4-3-F_1-5-B-2-F_3-7-F_5
\]

now unfolds all six faces. Its external hinge vertices avoid the retained
edge endpoints \(0,4\), so all connections are noncrossing.

### At least one exceptional corner: a finite combinatorial lemma

Encode a corner assignment by \(t_0t_1\cdots t_5\), with \(t_i=0\) if
\(F_i\) is strictly convex, and \(t_i=j\in\{1,2,3,4\}\) if its \(j\)-th
listed vertex is reflex or flat. By the exceptional-corner bound just proved, there are between one and
four nonzero entries, and their associated vertex labels are distinct.

The table below gives a strip path for every such assignment, modulo the
48 cube symmetries (permuting the three binary coordinates and flipping
any subset of their bits). The assignments are represented by the
lexicographically least word in each orbit. In a row with face word
\(f_0\cdots f_5\) and hinge word \(v_0\cdots v_4\), read the path as

\[
F_{f_0}-v_0-F_{f_1}-v_1-F_{f_2}-v_2-F_{f_3}-v_3-F_{f_4}-v_4-F_{f_5}.
\]

Every row is verified from the displayed face cycles: a strictly convex
internal face uses an opposite pair; an exceptional face uses vertices
other than its exceptional corner. The five hinge labels are distinct.

**Exhaustiveness of the finite table.** Corner assignments are matchings
between the six faces and eight vertices in the cube's 24-flag incidence
graph, of size \(1,\ldots,4\). A symmetry-fixed matching is a union of
orbits of flags, with no repeated face or vertex. The following small
Burnside table gives the number \(n_k\) of fixed size-\(k\) matchings.
A signed cycle \(+j\) or \(-j\) denotes a length-\(j\) coordinate cycle
with even or odd bit-flip parity respectively.

| Signed coordinate cycles | Number of symmetries | \(n_1\) | \(n_2\) | \(n_3\) | \(n_4\) |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(+1,+1,+1\) | 1 | 24 | 216 | 912 | 1848 |
| \(-1,+1,+1\) | 3 | 0 | 4 | 0 | 0 |
| \(-1,-1,+1\) | 3 | 0 | 8 | 0 | 12 |
| \(-1,-1,-1\) | 1 | 0 | 12 | 0 | 36 |
| \(+2,+1\) | 6 | 4 | 8 | 16 | 18 |
| \(+2,-1\) | 6 | 0 | 12 | 0 | 38 |
| \(-2,+1\) | 6 | 0 | 0 | 0 | 4 |
| \(-2,-1\) | 6 | 0 | 0 | 0 | 4 |
| \(+3\) | 8 | 0 | 0 | 6 | 0 |
| \(-3\) | 8 | 0 | 0 | 0 | 0 |

These entries can be obtained directly by taking unions of flag orbits.
Here is an explicit arithmetic rule for checking every entry. For each
orbit \(\mathcal O\) of the 24 flags under the indicated symmetry, form
\[
1+t^{|\mathcal O|}
 \prod_{(f,v)\in\mathcal O}X_fY_v.
\]
Multiply these factors subject to \(X_f^2=Y_v^2=0\), then replace the
remaining \(X_f,Y_v\) by 1 and discard degrees above four. The coefficient
of \(t^k\) is the displayed \(n_k\): a surviving monomial is exactly a
union of flag orbits with no repeated face or vertex. All factors are
specified by the six displayed face cycles and the stated signed
coordinate permutation, so this is a finite arithmetic check.

For the identity, the counts can also be read without polynomial
notation. Clearly \(n_1=6\cdot4=24\), and
\(n_2=\binom62\,4^2-8\binom32=216\). A triple of faces either consists
of three orthogonal faces meeting at a vertex (eight choices), or
contains an opposite pair (twelve choices). Inclusion-exclusion on
coincident selected vertices gives respectively 42 and 48 assignments,
so \(n_3=8\cdot42+12\cdot48=912\).
Four faces either form two opposite pairs (three choices), or one
opposite pair and two further faces (twelve choices). The same count gives
\(256-128+8=136\) and \(256-160+32-8=120\), respectively. Hence
\(n_4=3\cdot136+12\cdot120=1848\).
The weighted column sums, divided by 48, are \(1,8,22,48\).
The table below has respectively \(1,8,22,48\) representatives with
one, two, three, four nonzero entries. The representatives are pairwise
inequivalent under the explicitly stated coordinate symmetries (each is
the least word in its orbit). Thus they exhaust all possibilities.

The three column groups below are independent lists of entries; each group repeats the same corner/face/hinge encoding.

| Corner | Faces | Hinges | Corner | Faces | Hinges | Corner | Faces | Hinges |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 000001 | 152034 | 75063 | 001224 | 043125 | 02714 | 010242 | 142035 | 31427 |
| 000011 | 142035 | 31427 | 001324 | 251304 | 45360 | 010243 | 035142 | 26530 |
| 000012 | 052134 | 64172 | 001331 | 240315 | 10635 | 010244 | 142035 | 31427 |
| 000013 | 052134 | 64172 | 001332 | 034152 | 62174 | 010304 | 152034 | 75063 |
| 000101 | 134052 | 73065 | 001423 | 043125 | 02714 | 010311 | 152034 | 75063 |
| 000102 | 053124 | 46350 | 001432 | 043125 | 02714 | 010312 | 315240 | 37412 |
| 000103 | 053124 | 46350 | 001441 | 125043 | 15603 | 010314 | 152034 | 75063 |
| 000104 | 135042 | 37421 | 010101 | 134052 | 73065 | 010331 | 042135 | 20536 |
| 000111 | 143025 | 13605 | 010102 | 053124 | 46350 | 010332 | 042135 | 20536 |
| 000112 | 135042 | 37421 | 010103 | 053124 | 46350 | 010334 | 240315 | 10635 |
| 000113 | 143025 | 13605 | 010110 | 135042 | 37421 | 010340 | 035142 | 26530 |
| 000114 | 135042 | 37421 | 010111 | 152034 | 75063 | 010341 | 035142 | 26530 |
| 000121 | 042135 | 20536 | 010112 | 135042 | 37421 | 010342 | 053124 | 46350 |
| 000122 | 042135 | 20536 | 010113 | 041352 | 23764 | 010344 | 152034 | 75063 |
| 000123 | 042135 | 20536 | 010130 | 042135 | 20536 | 010411 | 142035 | 31427 |
| 000124 | 152034 | 75063 | 010131 | 042135 | 20536 | 010412 | 135042 | 37421 |
| 000130 | 042135 | 20536 | 010132 | 042135 | 20536 | 010413 | 341205 | 23506 |
| 000131 | 042135 | 20536 | 010133 | 042135 | 20536 | 010432 | 135042 | 37421 |
| 000132 | 042135 | 20536 | 010203 | 035142 | 26530 | 010433 | 431502 | 23560 |
| 000133 | 042135 | 20536 | 010204 | 153024 | 57241 | 010442 | 142035 | 31427 |
| 000134 | 135042 | 37421 | 010211 | 142035 | 31427 | 011130 | 124053 | 51247 |
| 001121 | 125043 | 15603 | 010212 | 142035 | 31427 | 011330 | 240315 | 10635 |
| 001122 | 340215 | 32417 | 010213 | 341205 | 23506 | 011430 | 124053 | 51247 |
| 001123 | 125043 | 15603 | 010214 | 142035 | 31427 | 013031 | 153024 | 57241 |
| 001124 | 251304 | 45360 | 010240 | 035142 | 26530 | 013034 | 153024 | 57241 |
| 001221 | 351204 | 67142 | 010241 | 035142 | 26530 | 013044 | 142035 | 31427 |
| 001223 | 043125 | 02714 |  |  |  |  |  |  |

All paths fit the strip criterion, completing the cube theorem.

# The twice-truncated tetrahedron

This is a self-contained finite strip certificate for the last six-face
combinatorial type. The argument applies to embedded topologically convex
polyhedra with simple planar faces, including concave faces and flat corners.
Every original face remains intact. No numerical geometry or exhaustive-search
assertion is a premise of the proof.

## Statement and strip construction

**Theorem.** Every such realization of the face complex

\[
\begin{array}{lll}
P=(a,b,e,x,c),&Q=(a,b,f,y,d),&R=(c,x,y,d),\\
S=(e,x,y,f),&T=(a,c,d),&U=(b,e,f)
\end{array}
\]

has a nonoverlapping vertex unfolding. This is the combinatorial tetrahedron
with two vertices truncated: it has eight vertices, twelve edges, and six faces.

Call a pair of vertices of a planar polygon **admissible** if some linear
functional has them as its unique minimum and maximum on the polygon. Call a
single vertex **exposed** if it is a vertex of the polygon's convex hull.

A face path such as

\[
P-a-T-d-R-x-S-f-U-b-Q
\]

means that consecutive faces remain joined at the intervening original vertex.
If the two listed vertices of each internal face are admissible, and the one
listed vertex of each endpoint face is exposed, the path gives an unfolding:
place each internal face in its own vertical strip, with its incoming hinge on
the left supporting line and its outgoing hinge on the right supporting line.
Translate consecutive faces to identify their selected hinges. Put the two
endpoint faces in the outer half-planes. Unique support points ensure that
successive faces meet only at their hinges; all other faces have disjoint
interiors and disjoint strips. All paths below use six distinct faces and five
distinct hinge vertices, so the retained connections do not cross in an original
vertex neighborhood. Thus it suffices to exhibit an admissible face path.

## Fifteen sufficient models for a pentagon

Any two vertices of a nondegenerate triangle can be its unique minimum and
maximum under a suitable linear functional. In a convex quadrilateral, both
opposite pairs are admissible: projection perpendicular to one diagonal puts
its endpoints at the same intermediate value and the endpoints of the other
diagonal strictly on either side.

We also need the following elementary fact.

**Lemma.** Every strictly convex pentagon has four vertices whose two diagonal
pairs are admissible for the whole pentagon.

**Proof.** Form a graph on its five vertices, joining each pair that can be the
unique minimum and maximum of a linear functional. Every vertex has an incident
edge: choose a generic functional in its open normal cone. The graph has no
vertex incident to every edge. Indeed, for any specified vertex, choose a
functional taking opposite signs on its two incident edge vectors, then perturb
generically. That vertex is neither its minimum nor its maximum.

A graph with no two disjoint edges is a star or a triangle together with isolated
vertices: starting with edges sharing a vertex, an edge avoiding their common
vertex must join their other endpoints, after which no edge can leave that
triangle. Since our graph has five nonisolated vertices and no common center,
it therefore has two disjoint edges.

These two admissible chords must cross. Otherwise label their endpoints in
cyclic order as \(a,b,c,d\), with the two pairs \(ab\) and \(cd\). The diagonals
of this convex quadrilateral meet, so

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

A functional with unique minimum \(a\), normalized to value zero, and unique
maximum \(b\), normalized to value one, puts \(c,d\) strictly between zero and
one. Applying it to the displayed equation gives
\(\mu<1-\lambda\). A functional with unique minimum \(c\) and maximum \(d\)
gives \(1-\mu<\lambda\), a contradiction. The two disjoint admissible chords
are consequently the diagonals of their four endpoints. \(\square\)

For a pentagon with cyclic vertices \(v_0,v_1,v_2,v_3,v_4\), choose a model as
follows.

- If its actual convex hull is a triangle, select the model naming exactly
  those three hull vertices. Every pair among them is admissible.
- If its actual convex hull is a quadrilateral, use its four hull vertices and
  their two diagonal pairs.
- If its actual convex hull is a pentagon, use four vertices and the two
  diagonal pairs supplied by the lemma.

In the last two cases the model intentionally uses only two pairs and four
exposed vertices; other available choices can be discarded. **A triangular
model is used only when the actual hull is a triangle.** An omitted vertex in
a four-vertex model need not be geometrically nonexposed.

The fifteen models are numbered in the following table. In rows 0-9 every
pair among the three listed vertices is permitted. In rows 10-14 only the two
diagonals of the listed four-vertex cycle are permitted. A vertex appearing
in a model is permitted as an endpoint hinge.

| Type | Model for \(P=(a,b,e,x,c)\) | Model for \(Q=(a,b,f,y,d)\) |
| --- | --- | --- |
| 0 | \(a,b,e\) | \(a,b,f\) |
| 1 | \(a,b,x\) | \(a,b,y\) |
| 2 | \(a,b,c\) | \(a,b,d\) |
| 3 | \(a,e,x\) | \(a,f,y\) |
| 4 | \(a,e,c\) | \(a,f,d\) |
| 5 | \(a,x,c\) | \(a,y,d\) |
| 6 | \(b,e,x\) | \(b,f,y\) |
| 7 | \(b,e,c\) | \(b,f,d\) |
| 8 | \(b,x,c\) | \(b,y,d\) |
| 9 | \(e,x,c\) | \(f,y,d\) |
| 10 | \(b,e,x,c\) | \(b,f,y,d\) |
| 11 | \(a,e,x,c\) | \(a,f,y,d\) |
| 12 | \(a,b,x,c\) | \(a,b,y,d\) |
| 13 | \(a,b,e,c\) | \(a,b,f,d\) |
| 14 | \(a,b,e,x\) | \(a,b,f,y\) |

The quadrilateral models are numbered 0-4. Model 0 means a strictly convex
quadrilateral and permits its two opposite pairs and all four endpoints.
Models 1-4 mean an actual triangular hull, omitting respectively the first,
second, third, or fourth corner in the displayed face cycle; every pair among
the other three vertices and each of those endpoints is permitted. Thus the
omitted vertices for \(R\) are \(c,x,y,d\), and those for \(S\) are
\(e,x,y,f\), in that order. This includes a flat omitted corner.

Write \((p,q,r,s)\) for the selected models of \(P,Q,R,S\). Triangles \(T,U\)
need no model: all their distinct pairs and all their endpoints are available.

## Nine cases for the quadrilateral models

Two symmetries of the face complex suffice:

\[
\sigma=(c\ d)(e\ f)(x\ y),\qquad
\tau=(a\ b)(c\ e)(d\ f).
\]

The first interchanges \(P,Q\) and replaces both quadrilateral model indices
by \(\rho=(0,4,3,2,1)\). The second interchanges \(R,S\), and also \(T,U\),
while preserving the model index in each quadrilateral. They commute. Relabel
by one of these four symmetries, then read the pentagon model numbers in the
fixed cycles again. This reduces \((r,s)\) to one of the nine representatives
in the first column below. The other columns list its complete orbit, so the
reduction can be checked directly.

| Representative \((r,s)\) | Complete orbit |
| --- | --- |
| \((0,0)\) | \((0,0)\) |
| \((0,1)\) | \((0,1),(0,4),(1,0),(4,0)\) |
| \((0,2)\) | \((0,2),(0,3),(2,0),(3,0)\) |
| \((1,1)\) | \((1,1),(4,4)\) |
| \((1,2)\) | \((1,2),(4,3),(2,1),(3,4)\) |
| \((1,3)\) | \((1,3),(4,2),(3,1),(2,4)\) |
| \((1,4)\) | \((1,4),(4,1)\) |
| \((2,2)\) | \((2,2),(3,3)\) |
| \((2,3)\) | \((2,3),(3,2)\) |

## Explicit paths and their allowable models

The next two tables make the finite certificate fully explicit. The letters
\(A,\ldots,N\) abbreviate sets of pentagon model indices. For each set we also
show the required pair, or single endpoint, that generates it. Consequently
every set can be checked directly against the fifteen-model table, without
any geometric or computational inference.

| Set | Requirement in \(P\) | Requirement in \(Q\) | Permitted model indices |
| -- | -------- | -------- | -------------------- |
| \(A\) | \(ac\) | \(ad\) | \(\{2,4,5\}\) |
| \(B\) | \(be\) | \(bf\) | \(\{0,6,7\}\) |
| \(C\) | \(ex\) | \(fy\) | \(\{3,6,9\}\) |
| \(D\) | \(xc\) | \(yd\) | \(\{5,8,9\}\) |
| \(E\) | \(ec\) | \(fd\) | \(\{4,7,9,10,11\}\) |
| \(F\) | \(ax\) | \(ay\) | \(\{1,3,5,11,12\}\) |
| \(G\) | \(bc\) | \(bd\) | \(\{2,7,8,12,13\}\) |
| \(H\) | \(c\) (endpoint) | \(d\) (endpoint) | \(\{2,4,5,7,8,9,10,11,12,13\}\) |
| \(I\) | \(bx\) | \(by\) | \(\{1,6,8,10,14\}\) |
| \(J\) | \(x\) (endpoint) | \(y\) (endpoint) | \(\{1,3,5,6,8,9,10,11,12,14\}\) |
| \(K\) | \(ae\) | \(af\) | \(\{0,3,4,13,14\}\) |
| \(L\) | \(e\) (endpoint) | \(f\) (endpoint) | \(\{0,3,4,6,7,9,10,11,13,14\}\) |
| \(M\) | \(b\) (endpoint) | \(b\) (endpoint) | \(\{0,1,2,6,7,8,10,12,13,14\}\) |
| \(N\) | \(a\) (endpoint) | \(a\) (endpoint) | \(\{0,1,2,3,4,5,11,12,13,14\}\) |

Each path below is read alternately as face, hinge, face, hinge, and so on.
Its two pentagon columns name the corresponding sets above; its two
quadrilateral columns give the allowable model indices directly. These are
sufficient conditions for that path to work. The six faces occur once each,
and all five hinges in each row are distinct.

| No. | Face path with its hinges | \(P\) | \(Q\) | \(R\) | \(S\) |
| -- | ---------------------------- | -- | -- | ------- | ------- |
| 1 | \(P-a-T-d-R-x-S-f-U-b-Q\) | \(N\) | \(M\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 2 | \(P-a-T-d-R-y-S-e-U-b-Q\) | \(N\) | \(M\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 3 | \(P-b-U-f-S-x-R-d-T-a-Q\) | \(M\) | \(N\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 4 | \(P-e-U-f-S-y-R-c-T-d-Q\) | \(L\) | \(H\) | \(\{0,2,4\}\) | \(\{1,2\}\) |
| 5 | \(P-c-T-d-R-y-S-e-U-f-Q\) | \(H\) | \(L\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 6 | \(Q-y-R-d-T-c-P-e-U-f-S\) | \(E\) | \(J\) | \(\{1,2\}\) | \(\{0,1,2,3\}\) |
| 7 | \(P-b-U-e-S-f-Q-a-T-d-R\) | \(M\) | \(K\) | \(\{0,1,2,3\}\) | \(\{2,3\}\) |
| 8 | \(P-x-R-d-T-a-Q-y-S-e-U\) | \(J\) | \(F\) | \(\{0,1,3\}\) | \(\{0,2,4\}\) |
| 9 | \(P-a-T-c-R-y-Q-b-U-e-S\) | \(N\) | \(I\) | \(\{0,2,4\}\) | \(\{0,2,3,4\}\) |
| 10 | \(Q-b-U-f-S-x-P-c-T-d-R\) | \(D\) | \(M\) | \(\{0,1,2,3\}\) | \(\{0,1,3\}\) |
| 11 | \(P-b-U-e-S-y-R-c-T-d-Q\) | \(M\) | \(H\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 12 | \(Q-y-R-d-T-a-P-e-U-f-S\) | \(K\) | \(J\) | \(\{1,2\}\) | \(\{0,1,2,3\}\) |
| 13 | \(Q-f-U-e-S-x-P-a-T-d-R\) | \(F\) | \(L\) | \(\{0,1,2,3\}\) | \(\{3,4\}\) |
| 14 | \(P-b-U-e-S-y-R-d-T-a-Q\) | \(M\) | \(N\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 15 | \(Q-f-S-x-R-d-T-c-P-e-U\) | \(E\) | \(L\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 16 | \(P-e-S-f-U-b-Q-d-R-c-T\) | \(L\) | \(G\) | \(\{2,3\}\) | \(\{2,3\}\) |
| 17 | \(Q-y-S-f-U-b-P-x-R-d-T\) | \(I\) | \(J\) | \(\{0,1,3\}\) | \(\{1,2\}\) |
| 18 | \(P-a-T-c-R-y-S-e-U-f-Q\) | \(N\) | \(L\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 19 | \(Q-y-R-d-T-c-P-b-U-e-S\) | \(G\) | \(J\) | \(\{1,2\}\) | \(\{0,2,3,4\}\) |
| 20 | \(P-x-S-e-U-b-Q-y-R-d-T\) | \(J\) | \(I\) | \(\{1,2\}\) | \(\{3,4\}\) |
| 21 | \(P-a-T-d-R-x-S-y-Q-f-U\) | \(N\) | \(C\) | \(\{0,1,3\}\) | \(\{1,4\}\) |
| 22 | \(Q-a-P-c-T-d-R-x-S-f-U\) | \(A\) | \(N\) | \(\{0,1,3\}\) | \(\{0,1,3\}\) |
| 23 | \(Q-b-U-f-S-e-P-c-T-d-R\) | \(E\) | \(M\) | \(\{0,1,2,3\}\) | \(\{2,3\}\) |
| 24 | \(S-y-R-x-P-e-U-f-Q-d-T\) | \(C\) | \(E\) | \(\{1,4\}\) | \(\{0,1,2,4\}\) |
| 25 | \(P-a-T-c-R-d-Q-b-U-e-S\) | \(N\) | \(G\) | \(\{2,3\}\) | \(\{0,2,3,4\}\) |
| 26 | \(P-x-S-e-U-f-Q-d-R-c-T\) | \(J\) | \(E\) | \(\{2,3\}\) | \(\{3,4\}\) |
| 27 | \(P-c-T-a-Q-d-R-y-S-e-U\) | \(H\) | \(A\) | \(\{1,2\}\) | \(\{0,2,4\}\) |
| 28 | \(P-b-Q-f-U-e-S-y-R-c-T\) | \(M\) | \(B\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 29 | \(Q-d-R-c-T-a-P-x-S-e-U\) | \(F\) | \(H\) | \(\{2,3\}\) | \(\{3,4\}\) |
| 30 | \(Q-f-S-e-U-b-P-x-R-d-T\) | \(I\) | \(L\) | \(\{0,1,3\}\) | \(\{2,3\}\) |
| 31 | \(P-a-Q-d-T-c-R-y-S-e-U\) | \(N\) | \(A\) | \(\{0,2,4\}\) | \(\{0,2,4\}\) |
| 32 | \(P-c-R-d-T-a-Q-f-S-e-U\) | \(H\) | \(K\) | \(\{2,3\}\) | \(\{2,3\}\) |

For example, path 1 uses endpoints \(a\) of \(P\) and \(b\) of \(Q\), giving
sets \(N,M\). Its pair in \(R\) is \(dx\): that is an opposite pair in model 0,
and avoids the omitted corner in models 1 and 3. Its pair in \(S\) is \(xf\),
which has the same allowable indices. The triangles allow their listed pairs
without restriction. The remaining rows are read in exactly this fashion.

## Decision table covering all models

For each normalized pair \((r,s)\) and each value of \(p\), the next tables
list three or four candidate path numbers. They have the following two
properties, each verifiable from the preceding path and set tables:

1. Every listed path permits that row's \(p\) and that column's \(r,s\).
2. The union of their \(Q\)-model sets is \(\{0,1,\ldots,14\}\).

The sole starred cell has union \(\{0,1,\ldots,14\}\smallsetminus\{5\}\). The final subsection below
shows that its missing configuration is geometrically impossible. Thus the
certificate consists only of the displayed path incidences, model memberships,
and unions of explicitly listed finite sets.

For illustration, the first cell gives paths 1,3,11. Their \(Q\) sets are
\(M,N,H\), whose union is every model index. Their \(P\) sets \(N,M,M\) all
contain 0, and all three paths permit \(r=s=0\). This cell therefore handles
every possible \(q\) when \(p=r=s=0\).

| \(p\) | \((r,s)=(0,0)\) | \((r,s)=(0,1)\) | \((r,s)=(0,2)\) |
| --- | --- | --- | --- |
| 0 | 1, 3, 11 | 1, 3, 4 | 4, 7, 9 |
| 1 | 1, 3, 11 | 1, 3, 17 | 7, 9, 11 |
| 2 | 1, 3, 11 | 1, 3, 21 | 7, 9, 11 |
| 3 | 1, 8, 18 | 1, 4, 21 | 4, 8, 18 |
| 4 | 1, 15, 22 | 1, 4, 15 | 4, 9, 18 |
| 5 | 1, 8, 18 | 1, 21, 22 | 8, 9, 18, 31 |
| 6 | 3, 11, 28 | 3, 4, 17 | 4, 7, 17 |
| 7 | 3, 11, 15 | 3, 4, 15 | 4, 7, 23 |
| 8 | 3, 10, 11 | 3, 10, 17 | 7, 11, 17 |
| 9 | 8, 10, 15 | 4, 10, 15 | 4, 8, 23 |
| 10 | 3, 11, 15 | 3, 4, 15 | 4, 7, 17 |
| 11 | 1, 8, 15 | 1, 4, 15 | 4, 8, 18 |
| 12 | 1, 3, 11 | 1, 3, 21 | 7, 9, 11 |
| 13 | 1, 3, 11 | 1, 3, 4 | 4, 7, 9 |
| 14 | 1, 3, 11 | 1, 3, 4 | 4, 7, 9 |

| \(p\) | \((r,s)=(1,1)\) | \((r,s)=(1,2)\) | \((r,s)=(1,3)\) |
| --- | --- | --- | --- |
| 0 | 1, 3, 12 | 2, 7, 12 | 1, 3, 12 |
| 1 | 1, 3, 17 | 2, 7, 17 | 1, 3, 13 |
| 2 | 1, 3, 21 | 2, 5, 14 | 1, 3, 19 |
| 3 | 1, 12, 24 | 2, 8, 24 | 1, 12, 13 |
| 4 | 1, 6, 15 | 2, 5, 6 | 1, 6, 15 |
| 5 | 1, 21, 22 | 2, 5, 8 | 1, 13, 22 |
| 6 | 3, 17, 24 | 14, 17, 24 | 3, 20, 30 |
| 7 | 3, 6, 15 | 5, 6, 14 | 3, 6, 15 |
| 8 | 3, 10, 17 | 5, 14, 17 | 3, 10, 19 |
| 9 | 6, 10, 15 | 5, 6, 23 | 6, 10, 15 |
| 10 | 3, 6, 15 | 5, 6, 14 | 3, 6, 15 |
| 11 | 1, 6, 15 | 2, 5, 6 | 1, 6, 13 |
| 12 | 1, 3, 21 | 2, 5, 8 | 1, 3, 13 |
| 13 | 1, 3, 12 | 2, 5, 12 | 1, 3, 12 |
| 14 | 1, 3, 12 | 2, 7, 12 | 1, 3, 12 |

| \(p\) | \((r,s)=(1,4)\) | \((r,s)=(2,2)\) | \((r,s)=(2,3)\) |
| --- | --- | --- | --- |
| 0 | 2, 14, 21 | 2, 4, 7 | 7, 12, 16 |
| 1 | 2, 8, 13 | 2, 7, 11 | 7, 9, 29 |
| 2 | 2, 5, 14 | 2, 5, 11 | 7, 19, 25 |
| 3 | 2, 8, 13 | 2, 4, 12 | 9, 13, 29 |
| 4 | 2, 5, 27 | 2, 4, 5 | 6, 16, 32 |
| 5 | 2, 5, 8 | 2, 5, 27 | 9, 13, 29 |
| 6 | 14, 20, 24 | 4, 14, 28 | 7, 16, 20, 26 * |
| 7 | 5, 14, 19 | 4, 5, 6 | 6, 7, 16 |
| 8 | 5, 14, 19 | 5, 11, 14 | 7, 10, 19 |
| 9 | 5, 8, 20, 27 | 4, 5, 6 | 6, 10, 26 |
| 10 | 5, 14, 20 | 4, 5, 6 | 6, 7, 16 |
| 11 | 2, 5, 8 | 2, 4, 5 | 6, 13, 16 |
| 12 | 2, 5, 8 | 2, 5, 11 | 7, 9, 29 |
| 13 | 2, 5, 14 | 2, 4, 5 | 7, 12, 16 |
| 14 | 2, 14, 21 | 2, 4, 7 | 7, 12, 16 |


## The only missing model assignment is impossible

The starred cell has

\[
(p,r,s)=(6,2,3),
\]

and its four candidate paths 7,16,20,26 have respective \(Q\) sets
\(K,G,I,E\). Their union omits exactly model 5. Suppose, then, that also
\(q=5\). By the explicit rule for selecting triangular models:

- \(P\) has actual triangular convex hull with vertices \(b,e,x\), so
  \(a,c\) are not vertices of the global convex hull.
- \(Q\) has actual triangular convex hull with vertices \(a,y,d\), so
  \(b,f\) are not vertices of the global convex hull.
- \(R\), in model 2, has \(x\) in the closed triangle of its other vertices,
  so \(x\) is not a vertex of the global convex hull.
- \(S\), in model 3, similarly makes \(y\) not a vertex of the global convex
  hull.

A vertex not extreme in one face is not extreme in the convex hull of all
vertices, since the same convex combination still witnesses nonextremality.
Thus six vertices \(a,b,c,f,x,y\) fail to be global hull vertices, leaving
only \(d,e\). An embedded three-dimensional polyhedral sphere has at least
four global hull vertices. This is a contradiction.

Every realizable assignment is therefore covered by the decision table. Its
selected path satisfies the strip conditions in the initial strip construction of this section and gives the
required vertex unfolding. \(\square\)


# Conclusion and verification scope

The exhaustive six-face classification has seven rows. The first three
have at most two nontriangular faces. The four remaining rows are exactly
the two seven-vertex cases, the cube, and the twice-truncated tetrahedron
constructed above. The earlier small-case reduction also proves
unfoldability when there are at most five faces. This proves the theorem
for every polyhedron with at most six faces.

The seven-face construction in [3] supplies the matching upper bound,
so \(F_{\min}=7\). The positive six-vertex theorem gives \(V_{\min}\ge7\).
Euler's formula \(E=V+F-2\) then gives \(E_{\min}\ge12\), while [3]
has ten vertices and fifteen edges.

The finite certificates above use only the printed polygon cycles,
support pairs, group actions, and paths. A path is checked by inspecting
its internal face pairs and its two endpoint vertices. The symmetry
counts and finite set unions establish exhaustive coverage. Computation
helped discover and independently audit the tables, but no numerical
sampling, external solver, unprinted data, or search assertion is a premise
of the proof. No Lean formalization is supplied. This is a research draft
awaiting external expert review.

# References

1. Z. Abel, E. D. Demaine, and M. L. Demaine. *A Topologically Convex
   Vertex-Ununfoldable Polyhedron*. Proceedings of the 23rd Canadian
   Conference on Computational Geometry, 2011.
   <https://cccg.ca/proceedings/2011/papers/paper85.pdf>.

2. H. A. Akitaya, E. D. Demaine, D. Eppstein, T. Tachi, and R. Uehara.
   *Ununfoldable polyhedra with 6 vertices or 6 faces*. Computational
   Geometry **103** (2022), 101857. Section 5 poses the vertex
   minimum-size question. <https://doi.org/10.1016/j.comgeo.2021.101857>.

3. *Seven faces are necessary and sufficient for vertex-ununfoldability*.
   Companion research draft, 9 December 2026.
   [Complete construction and proof](vertex_strengthening.pdf).

4. E. D. Demaine, D. Eppstein, J. Erickson, G. W. Hart, and J. O'Rourke.
   *Vertex-Unfoldings of Simplicial Polyhedra*. Manuscript, 18 July 2001,
   Theorem 1 and Section 2.
   <https://jeffe.cs.illinois.edu/pubs/pdf/vunfold1.pdf>.

5. *A vertex-ununfoldable polyhedron with twelve vertices and eight faces*.
   Earlier companion research draft, 9 December 2026.
   [Complete proof and earlier positive results](vertex_ununfoldability.pdf).
