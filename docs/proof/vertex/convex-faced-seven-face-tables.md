# Small convex-faced spheres: explicit supporting-path tables

These are pen-and-paper certificates for the five cubic seven-face
incidences in the [elementary dual classification](seven-face-dual-classification.md). Every face remains intact.
The accompanying JSON and verifier audit the printed tables; no search
result or program output is a premise of the proof.

The tables also remain valid as **positive supporting-port certificates**
for convex cyclic face lists with consecutive coincident corners. This
extension is useful when a zero-length edge is contracted. Source
noncrossing after identification of virtual vertices is a separate
topological step; the tables themselves never assert that distinct virtual
labels stay geometrically distinct under contraction.

## 1. Geometric facts used by the tables

A positive weak support pair of a convex face consists of two marked
corners where a nonconstant linear functional attains its minimum and
maximum. The two values are different; extrema need not be unique. Such a
pair places the intact face in a vertical strip of positive width, with the
entry on the left supporting line and the exit on the right. Successive
strips have disjoint interiors, and translations identify their selected
hinges. Either orientation of each planar face is available.

Every marked corner of a convex face has a supporting line. Thus an
endpoint face can attach at **any** of its listed vertices, independently
of which four support ports were selected. Place the endpoint faces in the
two outer half-planes. Boundary contacts are allowed; only the specified
original vertex hinges are retained.

The following three facts supply all internal ports used below.

1. Every pair of distinct vertices of a nondegenerate triangle is a
   positive weak support pair.
2. Both diagonal pairs of a nondegenerate convex quadrilateral are
   positive weak support pairs. Projection perpendicular to the other
   diagonal proves this, including flat corners. If one consecutive pair
   of corners coincides, the two diagonal pairs still join different
   triangle vertices, so their widths remain positive.
3. In a nondegenerate convex quadrilateral `ABCD`, at least one of `AB`
   and `CD` is a **nonzero** weak support pair. When the four corners are
   distinct, their endpoint-angle sums add to `2π`, so one is at most `π`.
   Suppose it is the sum at `A,B`. Put `AB` horizontally, and let the
   directions of `AD,BC` be `θD≤θC` in `(0,π)`. Projection in direction
   `(θD+θC)/2−π/2` is positive on `AB`, nonnegative on `AD`, and
   nonpositive on `BC`. Convexity makes `A` its minimum and `B` its
   maximum. Equality gives supporting edges rather than unique extreme
   vertices. With a repeated consecutive corner, a collapsed candidate
   edge leaves the opposite candidate as a genuine triangle edge; if
   neither candidate collapses, both are triangle-vertex pairs.

**Four-port lemma.** A convex cyclic list with at least four entries and
positive area has four cyclically selected entries `a,b,c,d` such that
`ac` and `bd` are positive weak support pairs. Flat and repeated consecutive
corners are permitted.

For a strictly convex polygon, join two vertices when they are the unique
extremes of some linear functional. This graph has no isolated vertex,
because every vertex is exposed. It has no vertex incident to every edge:
choose a functional taking opposite signs on the two incident edge vectors
at that vertex, so the vertex is neither extreme. A graph with no two
disjoint edges is a star or a triangle with isolated vertices. There are
at least four vertices here, so two disjoint supporting pairs exist.

Those pairs cross. Otherwise list their endpoints cyclically as
`a,b,c,d`, with pairs `ab,cd`. Intersecting diagonals of this convex
quadrilateral give

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

A functional with minimum `a=0` and maximum `b=1` implies
`μ<1−λ`. A functional with minimum `c=0` and maximum `d=1` implies
`1−μ<λ`, a contradiction. The two pairs therefore are the diagonals of
their four cyclic endpoints.

For a weakly convex cyclic list whose actual hull has at least four
vertices, apply the same strict argument to those hull vertices. If the
hull is a triangle `ABC`, choose another listed point `D` on `AB`,
including a consecutive repeated copy of `A` or `B`. The cyclic labels
`A,D,B,C` have the two positive-width weak pairs `AB` and `DC`:
use any supporting functional for the triangle pair `A,B`, and the
normal to `AB` for the second pair. This proves the weak version directly,
without a perturbation or limiting argument. The complete support and
[contraction proof](convex-support-and-contraction.md) handles the
identification of virtual corner labels.

## 2. Model numbering and path notation

Positions in each printed face cycle are numbered starting at zero. A
four-port model `(a,b,c,d)` permits the two pairs joining positions `a,c`
and `b,d`. For a pentagon the five models, and for a hexagon the fifteen
models, are the lexicographic four-subsets:

| Model | Pentagon positions | Hexagon positions |
| --- | --- | --- |
| 0 | (0,1,2,3) | (0,1,2,3) |
| 1 | (0,1,2,4) | (0,1,2,4) |
| 2 | (0,1,3,4) | (0,1,2,5) |
| 3 | (0,2,3,4) | (0,1,3,4) |
| 4 | (1,2,3,4) | (0,1,3,5) |
| 5 | — | (0,1,4,5) |
| 6 | — | (0,2,3,4) |
| 7 | — | (0,2,3,5) |
| 8 | — | (0,2,4,5) |
| 9 | — | (0,3,4,5) |
| 10 | — | (1,2,3,4) |
| 11 | — | (1,2,3,5) |
| 12 | — | (1,2,4,5) |
| 13 | — | (1,3,4,5) |
| 14 | — | (2,3,4,5) |

Write `mi` for the model of face `i`. Triangles permit all three pairs;
quadrilaterals always permit their two diagonal pairs. Additional weak
support pairs are used only when explicitly named. Every model selected
for an actual face must have the two positive support pairs supplied by
the lemma. Other possible pairs can be discarded.

A row with face order `f0,...,fr` and hinges `v0,...,v(r−1)` means
`f0` meets `f1` at `v0`, `f1` meets `f2` at `v1`, and so on. Each internal
face uses its two neighboring hinge labels as its support pair. The
endpoint faces need only their single supporting vertex. Every row uses
each face exactly once and has distinct hinge labels, so on the displayed
incidence its source connections are noncrossing.

An `all` entry means every model of that face. Conditions in different
columns are independent: each row covers their Cartesian product.

## 3. The five seven-face incidences

The names `G1,...,G5` correspond in order to identifiers
`N7E15G0001,...,N7E15G0005`. Each digit below is one vertex label.

| Face | G1 | G2 | G3 | G4 | G5 |
| --- | --- | --- | --- | --- | --- |
| 0 | (0,1,5,4,3,2) | (0,1,3,4,2) | (0,1,4,3,2) | (0,1,4,3,2) | (0,1,3,2) |
| 1 | (0,1,9,8,7,6) | (5,6,8,9,7) | (0,1,8,7,6,5) | (0,1,8,7,6,5) | (4,5,7,8,6) |
| 2 | (2,3,7,6) | (0,1,6,5) | (5,6,9) | (2,3,9,6,5) | (4,5,9) |
| 3 | (0,2,6) | (0,2,7,5) | (0,2,9,5) | (0,2,5) | (0,1,6,4,9) |
| 4 | (3,4,8,7) | (1,3,8,6) | (2,3,7,6,9) | (6,7,9) | (0,2,7,5,9) |
| 5 | (4,5,9,8) | (3,4,9,8) | (3,4,8,7) | (3,4,8,7,9) | (2,3,8,7) |
| 6 | (1,5,9) | (2,4,9,7) | (1,4,8) | (1,4,8) | (1,3,8,6) |

### G1: two hexagons at the ends

Both hexagon models `m0,m1` are arbitrary. The three quadrilaterals use diagonal pairs.

| Row | Face order | Hinges |
| --- | --- | --- |
| G1.1 | 0,3,2,4,5,6,1 | 0,2,7,4,9,1 |

### G2: the pentagonal prism

Both pentagon models `m0,m1` are arbitrary. All five lateral quadrilaterals use diagonal pairs.

| Row | Face order | Hinges |
| --- | --- | --- |
| G2.1 | 0,2,4,5,6,3,1 | 0,6,3,9,2,5 |

### G3: one internal pentagon

The endpoint pentagon `m0` and hexagon `m1` are unrestricted. Only `m4` matters.

| Row | m4 | Face order | Hinges |
| --- | --- | --- | --- |
| G3.1 | {0,1} | 0,6,5,4,3,2,1 | 1,4,7,2,5,6 |
| G3.2 | {1,2} | 0,3,2,4,5,6,1 | 2,5,9,3,8,1 |
| G3.3 | {3,4} | 0,3,2,4,5,6,1 | 2,5,9,7,4,8 |

**Coverage.** The three sets `{0,1}`, `{1,2}`, and `{3,4}` cover all five values of `m4`.

### G4: three pentagons and a hexagon

| Row | m0 | m1 | m2 | m5 | Face order | Hinges |
| --- | --- | --- | --- | --- | --- | --- |
| G4.1 | all | {2,4,5} | {0,1} | all | 0,6,1,3,2,4,5 | 4,1,5,2,9,7 |
| G4.2 | all | {2,4,5} | {2,3} | all | 0,6,1,3,2,4,5 | 4,1,5,2,6,7 |
| G4.3 | {1,2} | all | all | {3,4} | 1,3,0,6,5,4,2 | 0,2,1,8,9,6 |
| G4.4 | {1,2} | all | all | {0,4} | 1,3,0,6,5,4,2 | 0,2,1,4,7,9 |
| G4.5 | {1,2} | all | all | {1,2} | 1,3,0,6,5,4,2 | 0,2,1,4,9,6 |
| G4.6 | {0,1} | all | {0,1} | all | 1,6,0,3,2,4,5 | 1,4,0,2,9,7 |
| G4.7 | {0,1} | all | {2,3} | all | 1,6,0,3,2,4,5 | 1,4,0,2,6,7 |
| G4.8 | {0,1} | all | {3,4} | all | 1,6,0,3,2,4,5 | 1,4,0,5,9,7 |
| G4.9 | {3,4} | all | {3,4} | all | 1,6,0,3,2,4,5 | 1,4,2,5,9,7 |
| G4.10 | {3,4} | {3,4,6,7} | all | all | 2,4,1,3,0,6,5 | 9,7,0,2,4,8 |
| G4.11 | {3,4} | {5,8,9} | all | all | 2,4,1,3,0,6,5 | 9,6,0,2,4,8 |
| G4.12 | {3,4} | {6,10,14} | all | all | 2,3,0,6,1,4,5 | 5,2,4,8,6,7 |
| G4.13 | {3,4} | {0,10,11} | all | all | 2,3,0,6,1,4,5 | 5,2,4,1,7,9 |
| G4.14 | {3,4} | {1,3,12,13} | all | all | 2,3,0,6,1,4,5 | 5,2,4,1,6,7 |

**Coverage, by four short checks.**

- If `m0∈{0,1}`, rows G4.6–G4.8 cover every `m2`, because
  `{0,1}∪{2,3}∪{3,4}={0,1,2,3,4}`.
- If `m0=2`, rows G4.3–G4.5 cover every `m5`, because
  `{3,4}∪{0,4}∪{1,2}={0,1,2,3,4}`.
- Now suppose `m0∈{3,4}`. If `m2∈{3,4}`, row G4.9 applies. For the
  other values of `m2`, rows G4.10–G4.14 cover every hexagon model except
  `m1=2`: their five hexagon sets have union
  `{0,1,3,4,5,6,7,8,9,10,11,12,13,14}`.
- In the remaining case `m1=2`, `m2∈{0,1,2}`, rows G4.1–G4.2 apply.

The unused model columns in each check are unrestricted. This proves
coverage of all `5·15·5·5=1875` model choices directly from the printed sets.

### G5: one additional quadrilateral support pair

Face `0=(0,1,3,2)` has at least one of the positive weak support pairs

\[
\text{A}=\{0,1\},\qquad \text{B}=\{2,3\},
\]

by the opposite-edge fact above. Choose either available alternative.
Model `m3` is unrestricted in every row, since face 3 is always an endpoint.

| Row | m1 | m4 | Extra pair | Face order | Hinges |
| --- | --- | --- | --- | --- | --- |
| G5.1 | {1,2} | {0,1} | A/B | 0,4,5,6,1,2,3 | 0,7,3,6,5,9 |
| G5.2 | {0,1} | {2,3} | A/B | 0,4,2,1,5,6,3 | 0,5,4,7,3,6 |
| G5.3 | all | {1,2} | A | 1,2,4,5,6,0,3 | 4,9,2,8,1,0 |
| G5.4 | all | {0,4} | A | 1,2,4,5,6,0,3 | 4,5,2,8,1,0 |
| G5.5 | {1,2} | {3,4} | A/B | 3,0,5,4,2,1,6 | 0,3,7,9,5,6 |
| G5.6 | {0,4} | all | B | 3,6,0,5,1,2,4 | 6,3,2,8,5,9 |
| G5.7 | {2,3} | all | B | 3,6,0,5,1,2,4 | 6,3,2,8,4,9 |
| G5.8 | {3,4} | {2,3} | A/B | 3,2,4,0,5,1,6 | 4,5,0,3,7,6 |

**Coverage.** If pair A is available, rows G5.3 and G5.4 cover every
`m4` except `3`. For `m4=3`, rows G5.2, G5.5, and G5.8 cover all `m1`,
through sets `{0,1}`, `{1,2}`, and `{3,4}`.

If pair B is available, rows G5.6 and G5.7 cover every `m1` except `1`.
For `m1=1`, rows G5.1, G5.2, and G5.5 cover all `m4`, through sets
`{0,1}`, `{2,3}`, and `{3,4}`. This proves coverage of every choice of the
three pentagon models and every available A/B alternative.

## 4. Smaller cubic base incidences

The following additional paths use the same support rules and include
the nonprism six-face type. They are valid as positive-port certificates
with consecutive coincident corners as well.

### T4: Tetrahedron

| Face | Cyclic vertices |
| --- | --- |
| 0 | (0,1,2) |
| 1 | (0,1,3) |
| 2 | (0,2,3) |
| 3 | (1,2,3) |

| Row | Face order | Hinges |
| --- | --- | --- |
| T4.1 | 0,1,2,3 | 0,3,2 |

### P5: Triangular prism

| Face | Cyclic vertices |
| --- | --- |
| 0 | (0,1,2) |
| 1 | (3,4,5) |
| 2 | (0,1,4,3) |
| 3 | (1,2,5,4) |
| 4 | (2,0,3,5) |

| Row | Face order | Hinges |
| --- | --- | --- |
| P5.1 | 0,2,3,4,1 | 0,4,2,3 |

### C6: Cube incidence

| Face | Cyclic vertices |
| --- | --- |
| 0 | (0,1,2,3) |
| 1 | (4,5,6,7) |
| 2 | (0,1,5,4) |
| 3 | (1,2,6,5) |
| 4 | (2,3,7,6) |
| 5 | (3,0,4,7) |

For face `2=(0,1,5,4)`, at least one opposite boundary-edge pair `A={0,1}` or `B={4,5}` is a positive weak support pair.

| Row | Extra pair | Face order | Hinges |
| --- | --- | --- | --- |
| C6.1 | A | 0,2,3,4,5,1 | 0,1,6,3,4 |
| C6.2 | B | 1,2,3,4,5,0 | 4,5,2,7,0 |

### D6: Twice-truncated tetrahedron

| Face | Cyclic vertices |
| --- | --- |
| 0 | (0,1,4,6,2) |
| 1 | (0,1,5,7,3) |
| 2 | (2,6,7,3) |
| 3 | (4,6,7,5) |
| 4 | (0,2,3) |
| 5 | (1,4,5) |

Both pentagons are endpoints. Their four-port models are unrestricted, and the two quadrilaterals use only diagonal pairs.

| Row | Face order | Hinges |
| --- | --- | --- |
| D6.1 | 0,4,2,3,5,1 | 0,3,6,5,1 |

## 5. What is proved, and how to check it

For every row, check that each hinge belongs to its neighboring faces,
then check the five internal pairs against the face cycles and the listed
four-subsets. Each table's coverage is established above by unions of the
printed model sets. The strip construction proves a vertex unfolding for
every convex-faced realization of each displayed incidence.

The tables do not by themselves classify all smaller incidences or justify
contraction of a virtual cubic expansion. Those are separate combinatorial
and topological steps. Their precise output for that application is a
positive supporting-port trail using every original face once, even when
consecutive entries in a face list coincide.

[The JSON certificate](../../../data/vertex/convex_faced_seven_face_tables.json) contains the same rows. The independent
[verifier](../../../scripts/vertex/convex_faced_seven_faces.py) recomputes every model directly from the face
cycles, checks every listed path, and checks finite product coverage. It
imports neither the discovery search nor its optimizer.
