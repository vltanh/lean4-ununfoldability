# Two universal escapes from the narrow–narrow matching relaxation

These are exact combinatorial results about the proposed global hinge
relaxation. They are **not** unfolding theorems: additional geometric
conflicts, including the distributed-port conflicts of regular large
polygons, are not included.

**Scope after the transitivity correction.** These results concern only
explicitly selected hinges. They do not assert feasibility after closing
corner coincidences transitively at each original source vertex. For
example, selecting `W–N1` and `W–N2` at the same vertex also makes the
two narrow corners coincide, creating an implied dangerous `N1–N2`
contact. A safe spanning tree alone does not check those implied contacts.
The stronger transitive model must therefore be tested separately.

## Model

Each corner of each original face is marked narrow or wide. Every pair of
faces sharing an original vertex is a possible hinge. A hinge is
**dangerous** when both participating faces are narrow at that vertex;
otherwise it is **safe**. The only conflicts imposed here forbid two
dangerous hinges from sharing a face. Thus retained dangerous hinges must
form a matching on the original face set. Safe hinges have no imposed
conflicts.

The question is whether any connected hinge graph survives these rules.
All incidences below are those of an embedded polyhedral sphere.

## 1. Cubic maps cannot obstruct this relaxation

**Theorem.** Suppose every original vertex has degree three and no original
vertex is narrow in all three incident faces. Then the safe-hinge graph
is connected. In particular a spanning tree uses no dangerous hinges.

**Proof.** At each original vertex `v`, at least one incident face `F`
is wide. The hinges from `F` to each of the other two incident faces at
`v` are safe. Hence all faces incident at `v` belong to one safe component.

The ordinary edge-adjacency dual of a polyhedral sphere is connected.
For any two faces sharing an original edge, either endpoint places them
in the same safe component by the preceding observation. Thus the entire
dual, and therefore every original face, lies in one safe component. ∎

This result uses exactly the exclusion of **three narrow incidences** at
a cubic vertex. It does not forbid a vertex with one wide and two narrow
incidences. The length or position of each narrow arc is irrelevant here.

## 2. A general one-edge-per-face criterion

Let `Z` be the set of original vertices at which **every** incident face
is narrow. Call an original edge a `Z–Z` edge when both endpoints lie in
`Z`. Let `H` be the graph consisting of these edges and their endpoints.

**Lemma.** Safe-hinge components are exactly the components of the ordinary
face dual after deleting the dual edges crossing `Z–Z` original edges.

**Proof.** If `v∉Z`, some incident face is wide at `v`, so safe hinges
through that face connect the entire incident face star. Every original
edge incident with `v` is not `Z–Z`. Going around the link of `v` therefore
connects this same face star through retained ordinary dual edges.

Every safe hinge occurs at such a vertex, so its endpoints lie in one
retained-dual component. Conversely, a retained dual edge crosses an
original edge having at least one endpoint outside `Z`; the preceding
safe-star argument connects its two incident faces. The component
partitions agree. ∎

**Theorem.** If every original face contains at most one `Z–Z` boundary
edge, then a connected hinge graph exists whose dangerous hinges form a
matching.

**Proof.** Contract the safe components in the ordinary face dual. The
resulting quotient is connected, because the full ordinary dual is
connected. Every edge between different quotient vertices crosses a
`Z–Z` original edge. Choose a spanning tree of this quotient.

For each selected quotient edge, let `F,G` be the two original faces on
opposite sides of its original `Z–Z` edge `uv`. Retain the hinge between
`F,G` at `u`. It is dangerous, and it joins the corresponding safe
components.

No original face can participate in two of these dangerous hinges: that
would require two distinct selected `Z–Z` boundary edges in the same
face, contrary to the hypothesis. Thus the selected dangerous hinges form
a matching. Add a safe spanning tree inside each safe component. The
result is a connected conflict-free hinge graph. ∎

Notice that the proof includes **every face pair at every original
vertex** as a possible hinge. It does not mistakenly restrict the search
to retained original edges or to prescribed pairs of faces.

## 3. All triangular/quadrilateral maps are excluded

**Corollary.** Suppose every face is triangular or quadrilateral and has
at least two wide corners. Then the matching relaxation always has a
connected solution, at every source-vertex degree.

**Proof.** A triangular face has at most one narrow corner, so it has no
`Z–Z` edge. A quadrilateral has at most two narrow corners. If those
corners are adjacent, they determine one possible `Z–Z` boundary edge;
if they are opposite, there is no such edge. Thus every face satisfies
the one-edge criterion. ∎

Contiguity of the narrow arc is not needed for this corollary. In
particular it rules out every all-quadrilateral map allowed by the
proposed single-arc gadget, including large maps having many odd
vertices in both bipartition classes.

## Search consequence and remaining scope

A failed matching relaxation, under the stated premises, must occur in
a map having a vertex of degree at least four and a face containing at
least two `Z–Z` boundary edges.
With a contiguous narrow arc leaving at least two wide corners, such a
face has at least five sides and at least three narrow corners. Neither
larger cubic maps nor larger quadrangulations can supply the required
global obstruction.

These conclusions concern only conflicts between pairs of dangerous
hinges sharing a face. They leave open stronger constraints involving
safe hinges, several angularly separated narrow regions, or the
distributed adjacent-port obstruction for regular large polygons.
