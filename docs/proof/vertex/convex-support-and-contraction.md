# Convex supports and transfer from a cubic expansion

This pen-and-paper note gives the geometric reduction used in the
seven-face convex-faced vertex-unfolding theorem. It does not assume that
an auxiliary expanded incidence has a three-dimensional realization.

## 1. Positive-width support pairs

A weak support pair of a positive-area convex polygon is a pair of points
`a,b` at which a nonconstant linear functional attains its minimum and
maximum. Its width is positive, so the points are distinct. A cyclic
boundary list may include flat marked corners and consecutive repeated
copies of the same corner. Repeated copies are auxiliary labels, not new
geometric vertices or new permitted cuts.

**Lemma 1.** Every listed boundary point is an available terminal hinge.

**Proof.** A supporting line passes through every boundary point of a
convex polygon. Rotate this line to vertical and put the polygon in the
desired outer half-plane. Uniqueness of the support point is unnecessary
when only interior overlap is forbidden. Choose a listed vertex on the
opposite supporting line to complete a positive-width support pair
containing the selected point.
\(\square\)

**Lemma 2.** In a convex quadrilateral list with positive area, both pairs
of opposite labels are positive-width weak support pairs. At least one
pair of consecutive labels is also a positive-width weak support pair.

**Proof.** First suppose all four points are distinct. Projection
perpendicular to one diagonal puts its endpoints at equal values and the
other two vertices on opposite closed sides. The latter vertices give
a positive-width pair. Interchanging the diagonals proves both claims.

For consecutive vertices with positive interior angles `alpha,beta`, the
condition `alpha + beta <= pi` supplies parallel supports through those
vertices. In coordinates with their connecting edge horizontal, this
follows by choosing a projection between the two appropriate inward
normal directions; the complete elementary calculation is in the
[prism proof](convex-faced-prisms.md). The sums for two opposite edges
add to `2 pi`, so at least one edge satisfies the condition. Such an edge
has nonflat endpoints and positive length.

If a label is repeated, positive area forces exactly three distinct
points, which are the corners of a triangle. The repeated labels are
consecutive in cyclic order. Both opposite-label pairs then connect
different triangle vertices, and at least two consecutive-label pairs
also do. Every pair of different triangle vertices is a strict support
pair. This proves the assertion with repetitions as well.
\(\square\)

**Lemma 3 (four-port lemma).** A convex cyclic boundary list with at least
four labels and positive area contains four cyclically ordered distinct
labels `a,b,c,d` such that `ac` and `bd` are positive-width weak support
pairs. The coordinates of two different labels may coincide, but the
coordinates within either selected pair do not.

**Proof.** If the actual convex hull has at least four vertices, consider
its strict-support graph. Every hull vertex has an incident edge: choose
a generic functional in its open normal cone. No vertex meets every
edge: choose a generic functional with opposite signs on the two incident
edge vectors at that vertex, making it neither the minimum nor maximum.

A graph with no two disjoint edges is a star or a triangle with isolated
vertices. Neither is possible here, because there are at least four
nonisolated vertices and no common center. Thus two disjoint strict
support pairs exist. They must cross in cyclic order. Indeed, if the
pairs were `ab` and `cd` in cyclic order `a,b,c,d`, write the intersection
of the other two diagonals as

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

A functional with unique minimum `a` and maximum `b`, normalized to zero
and one, gives `mu < 1-lambda`. A functional with unique minimum `c`
and maximum `d` gives `1-mu < lambda`, a contradiction. Relabeling the
four endpoints proves the claim in this case.

If the actual hull is a triangle `ABC`, choose an additional listed
point `D` on a hull side, say `AB`, including a repeated copy of `A` or
`B`. The four labels have cyclic order `A,D,B,C`. The pair `AB` is a
positive-width support pair; projection normal to `AB` supports `D`
opposite `C`, also with positive width. If `D` repeats an endpoint,
this is simply another pair of distinct triangle vertices. These are
the required two crossing pairs. \(\square\)

## 2. The support graph is connected

For a convex polygon, form the graph on all original boundary labels
whose edges are its positive-width weak support pairs.

**Lemma 4.** This graph is connected and nonbipartite, including flat
corners and consecutive repeated labels.

**Proof.** For two different consecutive boundary points `a,b`, choose
a polygon vertex `c` on the opposite parallel supporting line to the
line of their edge. Both `ac` and `bc` are support pairs, of positive
width. If consecutive labels coincide, choose any supporting line there
and an opposite support vertex; they again have a common neighbor.
Thus consecutive labels lie in the same connected component, proving
connectedness around the boundary.

In a proper two-coloring, consecutive labels would have the same color
because they share a neighbor. All labels would therefore have the same
color, contradicting the existence of a positive-width support pair.
\(\square\)

This is an elementary property of convex supports, not a claim that a
connected support graph alone proves a whole surface unfolds.

## 3. The support-trail certificate

Choose one positive-width support pair in each original face. Draw an
auxiliary arc through that face's interior joining the selected corners;
the arc is not a cut. These arcs form a face-labeled embedded multigraph.
If it is connected on its used vertices and has at most two odd vertices,
the [noncrossing Euler construction](count-minima.md#4-a-support-graph-gives-an-unfolding)
gives a vertex unfolding.

For completeness, pair adjacent halfedges at each even vertex; at the
two odd vertices leave one halfedge unpaired. The resulting noncrossing
transitions decompose the edges into circuits and at most one open trail.
Whenever two components meet a vertex, choose neighboring halfedges from
different components and switch their pairings to join them. The local
switch preserves noncrossing and reduces the component count. Continue
to one Euler trail, or break an Euler circuit at one transition.

Read each edge as its face, orient its support functional horizontally,
and place the faces in successive strips of positive width. Their
interiors lie in disjoint open strips. This proves the certificate.

A displayed face path may leave the first face's entry and last face's
exit unspecified. If its internal pairs are supported and its two end
hinges are convex boundary points, Lemma 1 supplies these two missing
support pairs. The full face path then certifies connectedness and at
most two odd vertices. Repeated hinge labels cause no difficulty: use
the noncrossing Euler construction on the selected pairs, rather than
assuming the displayed transitions themselves are noncrossing.

## 4. Expand the incidence, then contract the certificate

**Transfer theorem.** Let `G` be the simple 3-connected plane graph of
a topologically convex polyhedral sphere with convex original faces.
Triangulate every face of its planar dual using only existing dual
vertices. Let `H` be the cubic primal map dual to the resulting
triangulation. It has exactly the same face labels as `G`.

Suppose a support-trail theorem for `H` is valid for positive-area convex
cyclic boundary lists with consecutive repeated points, and uses only
positive-width support pairs. Then it gives an original-face vertex
unfolding of the given surface with incidence `G`.

**Proof.** An original primal vertex corresponds to a face of the original
dual. The triangles subdividing that dual face become vertices of `H`;
give all of them the original primal vertex's coordinates. Around each
primal face, this merely replaces an original corner by one or more
consecutive copies. The geometric face is unchanged and still has
positive area.

Apply the assumed support-trail theorem to these cyclic lists. Every
selected pair has positive width, so its endpoints map to different
original points. There are no loops after the virtual labels are
identified. There is still exactly one selected pair per original face.

Identify all virtual vertices representing the same original vertex.
Connectedness is preserved. The degree of each resulting vertex is the
sum of its preimage degrees, so the number of odd-degree vertices cannot
increase beyond two. Draw the selected pairs as auxiliary interior arcs
in the original faces. Their cyclic orders are those of the original
surface, and the support-trail certificate applies there directly.
No assertion about preserving a particular virtual transition pairing
is needed: that pairing is chosen again on the original surface.

The final layout consists of the original intact faces. All retained
hinges are original incidences. The auxiliary triangulation and repeated
labels supplied a proof certificate, not cuts or extra physical hinges.
\(\square\)

The completed dual is simple and 3-connected because it contains the
original 3-connected dual as a spanning subgraph. Its cubic dual therefore
falls within the usual polyhedral incidence classification. No metric
realization of `H`, and no perturbation or limiting argument, is required.
