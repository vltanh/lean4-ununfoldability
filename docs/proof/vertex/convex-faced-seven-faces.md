# Every convex-faced sphere with at most seven faces vertex-unfolds

## Theorem and scope

**Theorem.** Every embedded, topologically convex polyhedral sphere with
at most seven convex original faces admits a nonoverlapping vertex
unfolding that preserves every original face.

The solid need not be geometrically convex. Flat marked corners and
coplanar adjacent original faces are allowed. The layout has disjoint
face interiors and connected, noncrossing original-vertex hinges;
additional boundary contacts are permitted. No continuous unfolding
motion is asserted.

This is a complete pen-and-paper proof. The finite tables below contain
32 explicit paths and elementary set-union coverage arguments. An exact
replay script checks their transcription, but neither program execution
nor the earlier computer-assisted nine-vertex classification is a premise
of the proof. No Lean compilation or formal verification is claimed.

In particular, any convex-faced vertex-ununfoldable polyhedron in this
topological class would need **at least eight original faces**. The
existence of such an obstruction remains unresolved here.

The later [eight-face extension](convex-faced-eight-faces.md) raises this
necessary face count to nine using an exact finite certificate. The
present note preserves the separate complete hand argument.

## 1. Complete the dual without changing any geometric face

Let `f` be the number of original faces. The planar dual is a simple
3-connected plane graph on `f` vertices. Add noncrossing diagonals to its
faces until it is a sphere triangulation, without adding any vertices.
The new primal is cubic and still has the same `f` face labels.

This construction is only an incidence expansion. A triangle inserted
inside an old dual face corresponds to a virtual copy of the old primal
vertex. Give every such copy the old vertex's coordinates. Each original
polygon is unchanged: its cyclic list has merely acquired consecutive
repeated corner labels. A three-dimensional realization of the expanded
incidence is neither assumed nor needed.

It suffices to find a positive-width supporting-port trail in this cubic
expansion. Indeed, [the contraction theorem](convex-support-and-contraction.md)
shows that identifying its virtual vertices preserves connectedness and
at most two odd vertices in the selected support graph. Select a
noncrossing Euler trail on the original surface and place the intact
faces in successive positive-width strips. No auxiliary edge becomes
a cut or a new physical hinge.

## 2. There are only nine cubic base incidences

A sphere triangulation with `n` vertices has `3n-6` edges and degree sum
`6n-12`. The [elementary classification](seven-face-dual-classification.md)
gives:

| Original faces `f` | Completed duals | Cubic primal types |
| ---: | --- | --- |
| 4 | Tetrahedron | Tetrahedron |
| 5 | Triangular bipyramid | Triangular prism |
| 6 | Octahedron; `K2` joined to the path `P4` | Cube; twice-truncated tetrahedron |
| 7 | Five seven-vertex sphere triangulations | `G1,...,G5` in the tables |

A topologically convex sphere has at least four faces, so this is the
whole range.

Here is the seven-vertex classification in brief. A degree-three vertex
can be removed, leaving one of the two six-vertex types. Stacking it back
into a face gives one type from the octahedron and three face-orbit types
from `K2 + P4`. If there is no degree-three vertex, the degree sum forces
a degree-four vertex. Delete it and insert a missing diagonal of its
quadrilateral link. The result is again one of the two six-vertex types;
reversing this operation under the minimum-degree-four condition gives
only the pentagonal bipyramid. The five resulting degree sequences differ,
so no additional isomorphism classification is hidden in the argument.

The corresponding primal face sizes are:

| Type | Face-size multiset |
| --- | --- |
| G1 | 6,6,4,4,4,3,3 |
| G2 | 5,5,4,4,4,4,4 |
| G3 | 6,5,5,4,4,3,3 |
| G4 | 6,5,5,5,3,3,3 |
| G5 | 5,5,5,4,4,4,3 |

## 3. Positive support pairs cover every possible face shape

The [support lemmas](convex-support-and-contraction.md) and
[table introduction](convex-faced-seven-face-tables.md) establish four
elementary facts, all with consecutive repeated corner labels allowed:

1. Every boundary point of a convex face can be a terminal hinge.
2. Every triangle pair and both opposite pairs of every quadrilateral
   are positive-width support pairs.
3. For either two opposite edges of a convex quadrilateral, at least one
   endpoint pair is a nonzero weak support pair. With distinct corners,
   the two endpoint-angle sums add to `2 pi`, so one is at most `pi`;
   with a repeated corner, the claim reduces to triangle vertices.
4. A convex polygon with at least four listed corners has four cyclic
   labels whose two crossing pairs are positive-width support pairs.

For a pentagon there are five choices of four labels; for a hexagon
there are fifteen. Choose any one supplied by the fourth fact. A listed
model is a conservative set of usable pairs, not a claim that no other
pair is supported. Endpoint faces may use any of their vertices.

## 4. The explicit paths cover the nine incidences

The [supporting-path tables](convex-faced-seven-face-tables.md) display
every face cycle, every path, and every required model condition.

| Incidence | Printed paths | Reason the table is exhaustive |
| --- | ---: | --- |
| Tetrahedron | 1 | All faces are triangles |
| Triangular prism | 1 | Both triangles are terminals; diagonal pairs elsewhere |
| Cube | 2 | Two opposite-edge alternatives in one quadrilateral |
| Twice-truncated tetrahedron | 1 | Both pentagons are terminals |
| G1 | 1 | Both hexagons are terminals |
| G2 | 1 | Both pentagons are terminals |
| G3 | 3 | Three printed sets cover the five models of its internal pentagon |
| G4 | 14 | Four elementary cases on the printed pentagon and hexagon sets |
| G5 | 8 | Two opposite-edge alternatives and two short set-union checks |
| **Total** | **32** | All geometric choices are covered |

For example, G1 has face cycles listed in the companion table and the
single path

\[
0\;\mathbin{-}_{0}\;3
\;\mathbin{-}_{2}\;2
\;\mathbin{-}_{7}\;4
\;\mathbin{-}_{4}\;5
\;\mathbin{-}_{9}\;6
\;\mathbin{-}_{1}\;1.
\]

The two hexagons are its terminal faces. Each internal face is a triangle
or a quadrilateral using an opposite pair. No choice of hexagon shape
affects this certificate.

For every printed path, consecutive hinges are a guaranteed
positive-width pair of the intervening face. Place the two terminal
polygons in opposite outer half-planes and all other faces in successive
strips. All virtual hinge labels in each printed path are distinct.
After identifying virtual labels, the support-graph argument in Step 1
supplies noncrossing original connections, including in every flat or
coincident-corner case. Thus every original surface in the theorem has
a vertex unfolding. \(\square\)

## Consequences and verification

This strengthens the convex-faced face lower bound from seven to eight.
Combined with the separate existing nine-vertex theorem, a hypothetical
convex-faced vertex obstruction satisfies

\[
V\ge10,\qquad F\ge8,\qquad E=V+F-2\ge16.
\]

The face bound proved here is independent of the previous computational
vertex classification. The quoted vertex bound, and hence the combined
edge bound, retain that earlier theorem's proof dependencies.

The optional independent standard-library replay is:

```sh
python scripts/vertex/convex_faced_seven_faces.py
```

It checks the 32 printed paths and coverage of 2,779 conservative model
assignments. These finite assignments represent all possible face shapes
through the geometric lemmas; they are not sampled coordinates. The hand
proof is the displayed classification, geometry, paths, and set unions.

The [literature audit](convex-faced-literature.md) found no primary source
stating this seven-face theorem, but that search does not establish
publication priority. The strip and noncrossing Euler methods themselves
are established techniques.
