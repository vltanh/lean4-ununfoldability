# Small polyhedra admit vertex unfoldings

This note gives pen-and-paper lower bounds in the class of embedded,
topologically convex polyhedra, with original faces kept intact. There is no
Lean formalization in this note.

## Main conclusion

**Every such polyhedron with at most six vertices, or with at most five faces,
has a nonoverlapping vertex unfolding.** Consequently a vertex-ununfoldable
example must satisfy

\[
V\ge7,\qquad F\ge6,\qquad E\ge11.
\]

The argument uses the following positive result established by the
[two-terminal strip construction](VERTEX_LOWER_BOUNDS.md): **a polyhedron with
at most two nontriangular faces has a vertex unfolding preserving every
original face.**
Its ingredient is Theorem 1 of Demaine, Eppstein, Erickson, Hart, and O'Rourke,
[*Vertex-Unfoldings of Simplicial Polyhedra* (2001)](https://jeffe.cs.illinois.edu/pubs/pdf/vunfold1.pdf):
a triangulated disk has an unfolding path between any two distinct prescribed
boundary vertices. That construction uses strips containing either one
triangle or two triangles connected at a vertex.

For two exceptional polygonal faces, remove their interiors and cut the
remaining triangulated annulus to a disk along original edges. When the two
faces meet, the remaining disk is obtained by deleting their common edge or
splitting their common vertex as appropriate. Choose exposed vertices on the
two polygons outside their mutual intersection. Put one polygon to the left of
the strip sequence and the other to its right. Their supporting lines and the
prescribed endpoint construction ensure nonoverlap. The polygons are never
triangulated. This proof applies whether their shapes are convex or concave.

The only extra case needed for the six-vertex lower bound is a triangular
prism, which has three nontriangular faces. We handle that case directly.

## 1. A quadrilateral strip lemma

Call a pair of vertices of a polygon *strip-admissible* if a rigid planar
placement puts the polygon between two parallel vertical supporting lines,
with the selected vertices as its unique leftmost and rightmost points.

**Lemma 1.** Every simple nondegenerate quadrilateral has a strip-admissible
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
vertices uniquely. This includes flat corners without a limiting argument. ∎

## 2. Every triangular prism is vertex-unfoldable

Here “triangular prism” specifies the combinatorial type; parallel bases and
geometric convexity are not assumed. Label its two triangular faces `ABC` and
`DEF`, its three joining edges `AD,BE,CF`, and its lateral faces

\[
Q_1=ABED,\qquad Q_2=BCFE,\qquad Q_3=CADF.
\]

**Lemma 2.** At least one lateral quadrilateral is strictly convex.

**Proof.** Let the three lateral face planes be \(\Pi_1,\Pi_2,\Pi_3\).
They are distinct: equality of two would put all six vertices in one plane.
Their pairwise intersection lines contain `AD,BE,CF` respectively. These three
lines are either parallel or concurrent. The possibility that they are the
same line would make a triangular face degenerate.

If the three lines are parallel, each lateral face is a simple quadrilateral
with two opposite sides on distinct parallel lines, hence is a strictly
convex trapezoid.

Otherwise they meet at a point `O`. The three joining edges are pairwise
disjoint, so at most one of their closed segments contains `O`. Choose the
lateral quadrilateral joining the other two segments. Each of those segments
lies wholly on one open ray from `O`.

In affine coordinates along the two rays, this quadrilateral has vertices

\[
(b,0),\quad(0,c),\quad(0,f),\quad(e,0),
\qquad b,c,e,f>0.
\]

Simplicity forces `b<e` and `c<f`, or `b>e` and `c>f`: opposite orders would
make the two connecting edges cross. In either case its four turns have the
same strict sign, so it is strictly convex. ∎

**Theorem 3.** Every embedded topologically convex triangular prism has a
vertex unfolding preserving all five faces.

**Proof.** The two opposite-vertex pairs in each lateral face are

| Face | Choices |
| --- | --- |
| `ABED` | `AE` or `BD` |
| `BCFE` | `BF` or `CE` |
| `CADF` | `CD` or `AF` |

The six possible pairs form the six-cycle

\[
A-E-C-D-B-F-A.
\]

Choose one admissible pair for each quadrilateral, using Lemma 1. At least
one quadrilateral is strictly convex, by Lemma 2, so for that face either pair
is available. Of the eight choices of one pair per face, six form a three-edge
path in this cycle. The other two are its alternating three-edge matchings.
These two bad choices differ in all three pairs. Therefore, after fixing
admissible choices for two faces, at least one of the two choices for a
strictly convex third face gives a path.

The cycle alternates between vertices of `ABC` and vertices of `DEF`. Hence
the three-edge path has one endpoint in each triangular face. Place `ABC`
to the left of a supporting line through its selected endpoint, then place
the three quadrilaterals in successive strips using the chosen admissible
pairs, and finally put `DEF` to the right of a supporting line through the
last endpoint.

The interiors occupy disjoint strips or outer half-planes. Unique supporting
points ensure that adjacent pieces meet only at the selected original vertex,
including when an unselected corner is flat. The four hinge vertices are
distinct, so the connections do not cross in any original vertex
neighborhood. All five faces remain intact. ∎

## 3. Six vertices suffice for the positive theorem

Let `V,E,F` denote the counts of a topologically convex polyhedron. Its graph
is simple and 3-connected, so every vertex has degree at least three. Euler's
formula and the sum of face degrees give

\[
\sum_{\text{faces }f} (|f|-3)
=2E-3F=3V-6-E,
\qquad E\ge\lceil3V/2\rceil.
\]

Every nontriangular face contributes at least one to the left side.

For `V≤5`, the displayed excess is at most one. For `V=6` and `E≥10`, it is
at most two. The two-exceptional-face theorem therefore covers all these
cases.

The remaining possibility is `V=6,E=9`. Every vertex then has degree three.
The complement of this graph is a simple 2-regular graph on six vertices,
so it is either a six-cycle or two disjoint triangles. The second possibility
would make the original graph `K_{3,3}`, which is nonplanar. The complement of
a six-cycle is the triangular-prism graph. Its unique polyhedral embedding
has the faces in Theorem 3, so it too has a vertex unfolding.

Thus every polyhedron with at most six vertices is vertex-unfoldable.

Finally, `2E≥3V` and `E=V+F−2` imply

\[
V\le2F-4.
\]

If `F≤5`, then `V≤6`, so these polyhedra are also vertex-unfoldable. The
claimed lower bounds follow, with `E=V+F−2≥11` for any counterexample. ∎

## A caution about geometric triangular prisms

The positive prism theorem does not rely on asserting that every realization
of that combinatorial type is convex. That assertion is unsafe in the class
allowing concave faces. For example, take

\[
A=(1,0,0),\ B=(0,2,0),\ C=(0,0,2),\quad
D=(-1,0,0),\ E=(0,1,0),\ F=(0,0,1).
\]

With faces `ABC,DEF,ABED,BCFE,CADF`, this is the boundary of

\[
\operatorname{conv}(O,A,B,C)\ \cup\
\operatorname{conv}(O,D,E,F),\qquad O=(0,0,0).
\]

The two tetrahedra meet in the triangular disk `OEF`. The lateral faces
`ABED` and `CADF` are concave, while `BCFE` is convex. The boundary nevertheless
has the triangular-prism graph and the required single-edge/single-vertex
face intersections. This example explains why the direct strip argument is
used above instead of a convexity shortcut.

## Scope

The lower bounds do not establish the sharp minimum. In particular they
leave six-face and seven-face examples, and examples with seven or more
vertices, to be investigated. The new ingredients here are presented as
mathematical deductions; their novelty as standalone positive theorems has
not been established by a comprehensive literature audit.
