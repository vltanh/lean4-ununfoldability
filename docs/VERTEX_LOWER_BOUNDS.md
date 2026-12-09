# A structural lower bound for vertex-ununfoldability

This is a pen-and-paper argument. No Lean formalization is claimed here.

## Theorem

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
[*Vertex-Unfoldings of Simplicial Polyhedra*](https://jeffe.cs.illinois.edu/pubs/pdf/vunfold1.pdf),
18 July 2001, Theorem 1, with the strip construction in Section 2. The
two-exceptional-face consequence is derived below; its novelty is not asserted.

## 1. The prescribed-endpoint disk result

The cited theorem supplies an **unfolding path between any two prescribed
distinct boundary vertices of a triangulated topological disk**. An unfolding
path covers every triangle exactly once. Its successive blocks are either one
triangle or a pair of triangles sharing an edge. The entry and exit of a
one-triangle block are distinct vertices; those of a two-triangle block are the
endpoints of the shared edge.

Unlike a facet path, an unfolding path can use the two-triangle blocks. This
distinction matters: two triangles sharing diagonal `AC` need not have a facet
path from `A` to `C`, whereas they do form an unfolding-path block.

The strip construction can retain the prescribed boundary vertices as the
leftmost and rightmost points of the complete layout. The following explicit
argument verifies the only additional geometric issue: a two-triangle block.

## 2. A two-triangle block fits between its prescribed endpoints

Let the block consist of triangles `STU` and `STV`. Write the angles at `S` as
`α,β`, and the angles at `T` as `γ,η`. The positive third angles of the two
triangles give

\[
\alpha+\beta+\gamma+\eta<2\pi.
\]

Thus at least one of `α+β` and `γ+η` is strictly less than `π`. Relabel the
shared endpoints if necessary so that

\[
\alpha+\beta<\pi.
\]

Cut the shared edge and retain only the vertex connection at `S`. Put `S` at
the origin. Place the ray `SU` at angle `π/2−ε₁` and the first copy of `ST` at
angle `π/2−ε₁−α`. Place `SV` at angle `−π/2+ε₂` and the second copy of `ST`
at angle `−π/2+ε₂+β`, for sufficiently small positive `ε₁,ε₂`.

The two triangle sectors are disjoint because

\[
\alpha+\beta+\varepsilon_1+\varepsilon_2<\pi.
\]

They both lie strictly in the right half-plane except for `S`. If `ℓ=|ST|`,
their relevant horizontal coordinates are

\[
\begin{array}{ll}
x(U)=|SU|\sin\varepsilon_1,&
x(T_1)=\ell\sin(\alpha+\varepsilon_1),\\
x(V)=|SV|\sin\varepsilon_2,&
x(T_2)=\ell\sin(\beta+\varepsilon_2).
\end{array}
\]

As the positive `εᵢ` tend to zero, the first column tends to zero and the
second column tends to strictly positive values. Hence both third vertices
lie strictly before the farther copy of `T`. Choose the small perturbations
generically so `x(T₁)≠x(T₂)`. The union then fits in a vertical strip whose
unique leftmost point is `S` and whose unique rightmost point is a copy of `T`.
Both triangles are isometric to the originals and meet only at `S`.

If the prescribed traversal goes from `T` to `S`, rotate the complete block
through `π` and translate it. Thus the block fits a strip with the prescribed endpoint labels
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
with disjoint interiors. Choosing the farther copy of `T` does not impose
a new topological restriction. In the disk's unfolding path, an edge-node
`ST` covers exactly its two incident triangles. Replace that node by the
vertex-hinged two-triangle block. At the retained endpoint `S`, the incoming
connection is expanded into a three-way connection with the two adjacent
triangle sectors. At the other endpoint `T`, the outgoing connection can be
assigned to either adjacent triangle sector. Moving it from the shared-edge
ray into either sector crosses no other connection: neither triangle occurs
anywhere else in the unfolding path. This is a local replacement inside those
two otherwise unused sectors of the cyclic link. It therefore preserves the
noncrossing connections of the disk construction while allowing the
geometrically farther copy to be chosen. Reversing the traversal exchanges
incoming and outgoing roles and gives the same conclusion. Attaching an
additional face at a boundary endpoint uses the exterior boundary sector and
likewise creates no crossing connection.

## 3. Reduce the triangular part to a disk

Choose two distinct faces `Q,R` containing every nontriangular face. If fewer
than two nontriangular faces exist, choose triangular faces for the remaining
positions. Every face other than `Q,R` is now a triangle.

Choose a strictly exposed convex-hull vertex `a` of `Q` outside `Q∩R`, and a
strictly exposed convex-hull vertex `b` of `R` outside `Q∩R`. These choices
exist: a nondegenerate simple polygon has at least three exposed hull
vertices, while the two faces share at most one edge and its two endpoints.
In particular, `a≠b`.

Remove the interiors of `Q` and `R`. The remaining triangular surface can be
cut along original edges, and split at original vertices when necessary, into
a single triangulated disk containing copies of `a` and `b` on its boundary:

- If `Q` and `R` are disjoint, their complement is a triangulated annulus.
  Cut along a simple edge path joining its two boundary components. Taking a
  shortest such path makes its interior disjoint from both boundary
  components. Cutting it turns the annulus into a disk.
- If they share an edge, the complement of the union of their closed faces is
  already a disk. The common edge is not part of the triangular surface.
- If they share exactly one vertex, the complement has two boundary sectors
  at that vertex. Split those sectors into two vertex copies. The resulting
  surface is a disk: its single boundary traverses the boundary of `Q` and
  then that of `R`. Equivalently, the split increases its Euler characteristic
  from zero to one while preserving connectedness.

These operations do not divide a triangle or introduce a new geometric
vertex. Boundary copies still carry the original vertex labels and geometry.

Flat corners of `Q` or `R` cause no problem: the chosen attachment vertices
are strictly exposed vertices of their convex hulls, not arbitrary boundary
vertices. Other collinear boundary vertices remain part of the intact face.
Triangular faces are nondegenerate because each is a two-dimensional polygonal
disk. The block argument also permits a flat dihedral angle between two such
triangles; its strict inequality uses their positive third angles, not the
dihedral angle.

## 4. Attach the two intact polygonal faces

Apply the prescribed-endpoint disk construction to the copies of `a` and `b`.
Place its complete layout in a strip

\[
0\le x\le W,
\]

with `a` its unique leftmost point and `b` its unique rightmost point.

Rotate and translate `Q` so it lies in `x≤0`, with its exposed vertex `a` at
the strip's entry. Its supporting line meets `Q` only at `a`. Independently
place `R` in `x≥W`, with its exposed vertex `b` at the strip's exit and no
other point on that supporting line.

The disk layout, `Q`, and `R` therefore have pairwise disjoint interiors. They
form one connected planar set through the two selected original vertex
contacts. Each original face appears once and remains intact. This proves
the theorem.

## Scope

The argument supplies a structural obstruction to small counterexamples:
**one or two nontriangular faces cannot cause vertex-ununfoldability**. It does
not assert that three suffice, that every convex-faced polyhedron unfolds, or
that the global minimum number of faces or vertices has been determined.

The original one-exceptional-face conclusion also follows directly from
[*Vertex-Unfoldings of Simplicial Manifolds*](https://erikdemaine.org/papers/VertexUnfolding_SoCG2002/paper.pdf)
(SoCG 2002), Theorem 8: append a dummy ear at a chosen boundary edge of the
triangular complement, obtain a facet cycle, and delete the ear to prescribe
the starting vertex. The prescribed-endpoint 2001 theorem handles both
exceptional faces uniformly, including the necessary two-triangle blocks.
