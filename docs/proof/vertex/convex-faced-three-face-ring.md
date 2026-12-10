# Three nontriangular faces with pairwise contacts but no common vertex

## Theorem

Let an embedded topologically convex polyhedral sphere have exactly three
convex nontriangular original faces Q,R,S. Suppose every pair meets, but
Q∩R∩S is empty. Then the sphere admits an original-face vertex unfolding.

The construction uses the block order

\[
Q\; -\; D_0\; -\; R\; -\; D_1\; -\; S,
\]

where D₀,D₁ are the two triangulated complementary disks. This is why a
prescribed three-polygon hinge obstruction does not obstruct the argument:
there is no retained direct connection between two exceptional polygons.

## 1. The triangular complement consists of two disks

Each pairwise contact C_QR, C_RS, C_SQ is a single vertex or a full common
edge. The three contact cells are pairwise disjoint, since a point in two
of them would belong to all three faces. In particular, each exceptional
face is a closed disk with two disjoint marked boundary contact cells.

The union Q∪R∪S has a regular neighborhood homeomorphic to an annulus.
One can see this by representing each face as a rectangle whose two end
segments represent its two contact cells, and joining the three rectangles
in a cycle. A point contact is thickened to a small end segment. The
ambient sphere is orientable, so this cycle gives an annulus rather than
a Möbius band. Its two boundary circles each traverse one side arc of
each face.

Remove the interiors of Q,R,S. Delete each shared edge from the remaining
triangular complex, and split the two complementary triangular sectors at
each shared-vertex contact into separate vertex copies. These operations
do not subdivide any triangle. They give two triangulated disks D₀,D₁,
corresponding to the two components outside the annular regular
neighborhood. Equivalently, removing the three open faces and normalizing
their three disjoint contacts gives total Euler characteristic
2−3+3=2, and the two complementary components are disks.

For each exceptional face F, let I_F and O_F denote the sets of its
original vertices along the boundary side arcs incident with D₀ and D₁.
Their closures are understood. Then:

1. Each set contains at least two distinct original vertices: it joins
   two disjoint contact cells along a nonempty boundary edge path.
2. I_F∪O_F is the entire listed vertex set of F. A shared-edge contact has
   one endpoint on each side arc, and a point contact belongs to both.
3. The sets may overlap, but only at point contacts.

These statements refer to original vertex labels. Boundary copies in the
normalized disks remember those labels.

## 2. An antipodal pair crosses the two sides of the middle face

We use the [elementary support-graph lemma](convex-support-and-contraction.md#2-the-support-graph-is-connected): the weak support graph
of a convex polygon is connected. Its vertices are the listed polygon
vertices, and an edge means a weak support pair of positive width.

**Partition lemma.** Let I,O be two nonempty sets whose union is the
vertex set of a connected graph having at least two vertices. If I∩O is
nonempty, assume its vertices are not isolated. Then some graph edge has
one endpoint in I and the other in O.

If I,O are disjoint, take an edge crossing the partition. Otherwise choose
u∈I∩O and any neighbor v. Since v belongs to I or O, assign u to the
other set. ∎

Apply this lemma to the weak support graph of R and its sets I_R,O_R.
Choose distinct vertices

\[
r_0\in I_R,\qquad r_1\in O_R
\]

which form a weak support pair. Thus R admits a planar placement in a
positive-width strip with r₀ on its left support line and r₁ on its right
support line. Flat corners are allowed.

## 3. Choose the two remaining attachments

Choose

\[
q\in I_Q\setminus\{r_0\},\qquad
s\in O_S\setminus\{r_1\}.
\]

Such choices exist because I_Q and O_S each have at least two distinct
vertices. The [prescribed-endpoint triangulated-disk theorem](lower-bounds.md) therefore
applies to D₀ with endpoints q,r₀, and to D₁ with endpoints r₁,s.

Develop D₀ into a strip with q its unique leftmost point and r₀ its
unique rightmost point. Continue with the support strip for the intact
face R, identifying its r₀ with the strip exit. Continue with the D₁
strip, identifying its entry r₁ with the corresponding vertex of R.
Finally place Q in the outer left half-plane with q on its supporting
line, and S in the outer right half-plane with s on its supporting line.
Convexity makes every chosen terminal vertex a weakly exposed vertex,
which is sufficient. Each disk endpoint is unique on its support line.

The interiors of these five blocks are disjoint, because they occupy
successive strips or the two outer half-planes. They are connected through
the four indicated original vertex connections. Every original face
occurs once; no original face is subdivided.

## 4. Noncrossing at repeated original labels

Inside either disk the connections are those of its noncrossing
prescribed-endpoint construction. Each disk attachment uses its original
exterior boundary sector. No point belongs to all three exceptional faces,
and r₀≠r₁, q≠r₀, s≠r₁. Consequently an original vertex can be used by
at most two of the four block attachments.

If two attachments have the same original label, that vertex is a point
contact between the corresponding two exceptional faces. Its cyclic link
has four consecutive portions, in either orientation:

\[
F,\quad \text{triangles of }D_0,\quad
G,\quad \text{triangles of }D_1.
\]

The two retained attachments join F to its neighboring D₀ portion and G
to its neighboring D₁ portion, or the exchanged choice. These pairs do
not interlace. The disk construction's internal pairings stay inside
their respective triangular portions. A shared-edge contact has different
original endpoints on its two sides and therefore causes no such repeated
label. Thus all retained connections respect the original cyclic order.

The five-block layout is an admissible vertex unfolding. ∎

## Place in the complete theorem

The [common-vertex case](convex-faced-three-face-star.md) settles the
other pairwise-incident configuration. Together with the cases in the
[main theorem](convex-faced-three-exceptions.md), this proves that at
most three convex nontriangular original faces always admit a vertex
unfolding, regardless of the number of triangular faces.
