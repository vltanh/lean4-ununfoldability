# Vertex-unfoldability: lower bounds and residual geometry

## Scope and results

We use the same convention as the existing face-minimum theorem: a finite, embedded polyhedral sphere whose face-incidence complex is that of a convex polyhedron, with simple planar polygonal faces of positive area. Individual faces may be concave or have flat corners; the original faces remain intact. A vertex unfolding may join faces at vertices and must have pairwise disjoint face interiors in the plane.

This note proves the seven-vertex and thirteen-edge exclusions by complete finite tables, and resolves three remaining nine-vertex support models geometrically. Its standalone numerical conclusion is \(V_{\min}\ge8\), \(E_{\min}\ge14\); stronger integrated conclusions depend on the other small-map blocks.

The first geometric statement is:

> **Seven-vertex certificate theorem.** Every admissible realization of each of the five face complexes in Table 1 has a vertex unfolding. Indeed, it has a supporting-strip unfolding in which the seven faces form a path with six distinct original hinge vertices.

The five complexes are precisely the remaining seven-vertex cases after the Euler and face-excess reductions below. The exhaustive hand classification is in [the incidence note](count-minima-catalogue.md). The geometric certificate here does not rely on testing coordinates or on a computational assertion of feasibility.

Together, the classification and certificate give

\[
V_{\min}\ge8,\qquad E_{\min}\ge13.
\]

The established example still gives the upper bounds \(V_{\min}\le10\) and \(E_{\min}\le15\). This note does not claim sharpness of either new lower bound.

## 1. Reduction to three quadrilaterals and four triangles

For a spherical polyhedron, Euler's formula and the sum of face degrees give

\[
F=E-V+2,\qquad
\sum_f (|f|-3)=2E-3F=3V-6-E.
\]

The previous results show that every such polyhedron with at most six faces vertex-unfolds, and that every such polyhedron with at most two nontriangular faces vertex-unfolds. They also cover all polyhedra with at most six vertices.

Set \(V=7\). If \(E\le11\), then \(F\le6\). If \(E\ge13\), the total face excess is at most two, so there are at most two nontriangular faces. The sole remaining edge count is \(E=12\), with \(F=7\) and total face excess three. The partitions \(3\) and \(2+1\) of that excess still have at most two nontriangular faces. Only \(1+1+1\) remains: exactly three quadrilaterals and four triangles.

The degree sum is 24, and every vertex has degree at least three. Thus the only possible degree sequences before enforcing planarity and the face conditions are

\[
(6,3,3,3,3,3,3),\quad
(5,4,3,3,3,3,3),\quad
(4,4,4,3,3,3,3).
\]

## 2. Supporting-strip lemma

Call two vertices of a polygon a **strict supporting pair** if some linear functional has them as its unique minimum and unique maximum on the entire polygon. A single endpoint vertex is usable if it is an exposed vertex of the polygon's convex hull.

Suppose the faces can be ordered \(F_{i_0},\ldots,F_{i_6}\), with distinct vertices \(h_0,\ldots,h_5\), such that consecutive faces share \(h_j\), every internal face has \((h_{j-1},h_j)\) as a strict supporting pair, and each endpoint face has its incident hinge exposed. Place each internal face in a vertical strip, with the incoming hinge on the left support line and the outgoing hinge on the right support line. Translate the strips consecutively. Put each endpoint face in the corresponding exterior half-plane. The interiors are disjoint, and adjacent pieces meet only at the prescribed hinge. Since all hinge labels are distinct, no noncrossing issue at repeated original vertices arises.

For a triangle, all vertex pairs are strict supporting pairs. For a quadrilateral with cyclic vertices \((a,b,c,d)\), the following five conservative models suffice:

| Model | Available pairs | Available endpoint vertices |
|---|---|---|
| 0 | \(ac,bd\) | \(a,b,c,d\) |
| 1 | all pairs among \(b,c,d\) | \(b,c,d\) |
| 2 | all pairs among \(a,c,d\) | \(a,c,d\) |
| 3 | all pairs among \(a,b,d\) | \(a,b,d\) |
| 4 | all pairs among \(a,b,c\) | \(a,b,c\) |

A strictly convex quadrilateral satisfies model 0. Otherwise its hull is a triangle, and its reflex or flat corner is omitted by one of models 1–4. Each pair of distinct hull-triangle vertices is a strict supporting pair on the entire quadrilateral. Thus every geometric quadrilateral satisfies at least one of these models.

## 3. The five face complexes

The first three faces \(F_0,F_1,F_2\) are quadrilaterals. The other four are triangles. Listed vertex orders are cyclic.

| Type | \(F_0\) | \(F_1\) | \(F_2\) | \(F_3\) | \(F_4\) | \(F_5\) | \(F_6\) |
|---|---|---|---|---|---|---|---|
| A | (0,4,2,5) | (1,5,2,3) | (2,4,6,3) | (0,5,6) | (0,6,4) | (1,3,6) | (1,6,5) |
| B | (0,3,2,4) | (1,5,2,3) | (1,6,4,5) | (0,4,6) | (0,6,3) | (1,3,6) | (2,5,4) |
| C | (0,3,4,6) | (0,6,1,5) | (1,2,4,5) | (0,5,3) | (1,6,2) | (2,6,4) | (3,5,4) |
| D | (0,4,2,6) | (0,6,1,3) | (1,6,2,5) | (0,3,4) | (1,5,3) | (2,4,5) | (3,5,4) |
| E | (0,1,6,5) | (0,5,3,4) | (1,4,3,6) | (0,4,1) | (2,3,5) | (2,5,6) | (2,6,3) |

The labels A–E correspond to graph-atlas labels 993, 997, 999, 1005, and 1006 respectively. Those atlas labels are only discovery metadata, not part of the mathematical certificate.

## 4. Explicit certificates

In the tables, a string such as `0134` means the model set \({0,1,3,4}\). The three model columns give a Cartesian product of admissible model assignments for that row. `Order` lists the face indices in the strip. `Hinges` lists the six original vertex labels between consecutive faces.

Every row can be checked directly from the face cycles and the five model definitions. For each type, the union of its rows' Cartesian products is all \({0,1,2,3,4}^3\). Therefore the table covers every possible geometric realization, including all reflex and flat-corner assignments. No geometric compatibility exclusions are needed.

### Type A

| Row | Models of \(F_0\) | Models of \(F_1\) | Models of \(F_2\) | Order | Hinges |
|---|---|---|---|---|---|
| A1 | 0123 | 0123 | 14 | 0342651 | 504613 |
| A2 | 0134 | 34 | 0123 | 0431652 | 405163 |
| A3 | 0134 | 0124 | 024 | 0436521 | 405162 |
| A4 | 0123 | 0124 | 34 | 0653421 | 516042 |
| A5 | 024 | 0124 | 0123 | 1043652 | 206513 |
| A6 | 024 | 0123 | 0234 | 1563402 | 315602 |

### Type B

| Row | Models of \(F_0\) | Models of \(F_1\) | Models of \(F_2\) | Order | Hinges |
|---|---|---|---|---|---|
| B1 | 0124 | 14 | 0134 | 0163452 | 254036 |
| B2 | 0134 | 013 | 0234 | 0163452 | 354061 |
| B3 | 0234 | 0124 | 12 | 0453261 | 036452 |
| B4 | 0134 | 024 | 0234 | 0543612 | 360421 |
| B5 | 0124 | 0234 | 14 | 0623451 | 246031 |
| B6 | 23 | 0234 | 0123 | 1543062 | 136045 |

### Type C

| Row | Models of \(F_0\) | Models of \(F_1\) | Models of \(F_2\) | Order | Hinges |
|---|---|---|---|---|---|
| C1 | 0123 | 34 | 0234 | 0136542 | 603421 |
| C2 | 0134 | 34 | 0124 | 0631452 | 350624 |
| C3 | 0124 | 0124 | 013 | 0632541 | 435261 |
| C4 | 34 | 0123 | 0234 | 1306542 | 503421 |
| C5 | 013 | 0124 | 0124 | 1450362 | 126354 |
| C6 | 23 | 0123 | 0124 | 1630452 | 530624 |

### Type D

| Row | Models of \(F_0\) | Models of \(F_1\) | Models of \(F_2\) | Order | Hinges |
|---|---|---|---|---|---|
| D1 | 0123 | 013 | 024 | 0135246 | 634215 |
| D2 | 0134 | 34 | 14 | 0312546 | 406253 |
| D3 | 0134 | 024 | 0124 | 0314652 | 401352 |
| D4 | 0124 | 14 | 0134 | 0536412 | 243516 |
| D5 | 12 | 0234 | 0134 | 1346502 | 035426 |
| D6 | 23 | 0123 | 34 | 1302456 | 306154 |
| D7 | 024 | 0123 | 0234 | 1305642 | 302451 |
| D8 | 23 | 14 | 0123 | 2410365 | 516034 |

### Type E

| Row | Models of \(F_0\) | Models of \(F_1\) | Models of \(F_2\) | Order | Hinges |
|---|---|---|---|---|---|
| E1 | 0234 | 12 | 0123 | 0314562 | 043526 |
| E2 | 0134 | 34 | 0124 | 0314562 | 105263 |
| E3 | 0123 | 0234 | 23 | 0465231 | 532610 |
| E4 | 0124 | 0123 | 024 | 0546231 | 652314 |
| E5 | 013 | 0124 | 0134 | 1465032 | 326514 |
| E6 | 024 | 0134 | 0134 | 1465032 | 532604 |

## 5. General polygon support models

The following extension of the pentagon lemma from `double-truncation.md` covers the hexagons needed here.

> **Four-port lemma.** A strictly convex polygon with at least four vertices has four cyclically ordered vertices whose two crossing diagonal pairs are strict supporting pairs for the whole polygon.

Form the graph of strict supporting pairs on the hull vertices. Every hull vertex has an incident edge, by choosing a generic functional in its open normal cone. No vertex belongs to every edge: choose a functional taking opposite signs on its two incident edge vectors and perturb generically, so that this vertex is neither extreme. A graph without two disjoint edges is a star, or a triangle with isolated vertices. Both possibilities are excluded. Thus two disjoint support pairs exist.

They must cross. Otherwise their four endpoints have cyclic order a,b,c,d with pairs ab and cd. Intersecting diagonals give

\[
\lambda a+(1-\lambda)c=\mu b+(1-\mu)d,
\qquad 0<\lambda,\mu<1.
\]

A functional minimized at a and maximized at b, normalized to values zero and one, gives \(\mu<1-\lambda\). A similarly normalized functional minimized at c and maximized at d gives \(1-\mu<\lambda\), a contradiction.

Consequently an n-gon has one of the following sufficient support models:

- Its actual hull is a triangle: select those three vertices and permit all three pairs.
- Its actual hull has at least four vertices: select four cyclic vertices supplied by the lemma and permit the two crossing diagonals.

All selected vertices are exposed, so each may be an endpoint port. Hull vertices occur in the same cyclic order on a simple polygon as on its convex hull. Therefore the selected triples and quadruples can be indexed by increasing tuples of positions in the listed face cycle.

**The numbering in the following eight-vertex tables differs from the five-model numbering used above.** Number the position triples first, in lexicographic order, then the quadruples in lexicographic order. Encode model numbers by `0,1,...,9,A,...,Y`, with `A=10` and `Y=34`. This gives 5, 15, and 35 models for a quadrilateral, pentagon, and hexagon respectively. A triple permits every pair; a quadruple permits only its two cyclic diagonals.

| Symbol | Quadrilateral positions | Pentagon positions | Hexagon positions |
|---|---|---|---|
| 0 | 012 | 012 | 012 |
| 1 | 013 | 013 | 013 |
| 2 | 023 | 014 | 014 |
| 3 | 123 | 023 | 015 |
| 4 | 0123 | 024 | 023 |
| 5 | — | 034 | 024 |
| 6 | — | 123 | 025 |
| 7 | — | 124 | 034 |
| 8 | — | 134 | 035 |
| 9 | — | 234 | 045 |
| A | — | 0123 | 123 |
| B | — | 0124 | 124 |
| C | — | 0134 | 125 |
| D | — | 0234 | 134 |
| E | — | 1234 | 135 |
| F | — | — | 145 |
| G | — | — | 234 |
| H | — | — | 235 |
| I | — | — | 245 |
| J | — | — | 345 |
| K | — | — | 0123 |
| L | — | — | 0124 |
| M | — | — | 0125 |
| N | — | — | 0134 |
| O | — | — | 0135 |
| P | — | — | 0145 |
| Q | — | — | 0234 |
| R | — | — | 0235 |
| S | — | — | 0245 |
| T | — | — | 0345 |
| U | — | — | 1234 |
| V | — | — | 1235 |
| W | — | — | 1245 |
| X | — | — | 1345 |
| Y | — | — | 2345 |

## 6. Every eight-vertex, thirteen-edge case unfolds

For \((V,E,F)=(8,13,7)\), the total face excess is five. The cases with at most two nontriangular faces are already positive. Exactly eleven remaining complexes occur. Their exhaustive hand classification, including all deletion orbits, is in Section 5 of `count-minima-catalogue.md`.

Here the names H1078–H1104 denote the eleven explicit complexes, not an appeal to an external graph-atlas enumeration. In each row the seven listed cycles are \(F_0,\ldots,F_6\), in order.

| Type | Face cycles |
|---|---|
| H1078 | (1,2,3,4,6,7); (0,1,7,5); (0,5,6,4); (0,3,2); (0,4,3); (2,1,0); (6,5,7) |
| H1080 | (5,4,3,2,1,0); (0,7,6,5); (7,2,3,6); (3,4,6); (4,5,6); (7,0,1); (7,1,2) |
| H1082 | (0,1,7,6,5); (7,2,3,4,6); (3,2,1,0); (0,4,3); (0,5,4); (4,5,6); (7,1,2) |
| H1083 | (6,7,2,3,5); (7,6,4,0,1); (0,4,3,2); (2,1,0); (4,5,3); (4,6,5); (7,1,2) |
| H1089 | (1,2,6,5,3); (0,7,6,2); (4,7,0,1); (7,4,5,6); (2,1,0); (4,1,3); (4,3,5) |
| H1091 | (0,3,5,4,2); (0,6,7,3); (1,2,4,6); (4,5,7,6); (0,1,6); (2,1,0); (5,3,7) |
| H1093 | (0,5,3,6,2); (4,5,0,1); (4,7,6,3); (7,4,1,2); (2,1,0); (5,4,3); (7,2,6) |
| H1095 | (1,2,7,4,3); (0,6,7,2); (5,0,1,3); (5,4,7,6); (0,5,6); (2,1,0); (5,3,4) |
| H1097 | (4,7,6,5,3); (0,4,3,2); (1,2,3,5); (7,4,0,1); (2,1,0); (6,1,5); (6,7,1) |
| H1101 | (0,5,7,2); (1,2,7,6); (4,1,6,3); (4,5,0,1); (5,3,6,7); (2,1,0); (5,4,3) |
| H1104 | (0,7,4,3); (5,2,3,4); (5,6,1,2); (6,7,0,1); (7,6,5,4); (0,3,2); (2,1,0) |

The tables below contain 281 explicit paths, with six distinct hinges in every path. Their model rectangles cover all 19,625 possible assignments. No hull-count, corner-angle, or realizability exclusion is used. Consequently every realization of all eleven complexes vertex-unfolds.

Together with the seven-vertex theorem, this yields

\[
\boxed{V_{\min}\ge8,\qquad E_{\min}\ge14.}
\]

Indeed, a counterexample with at most thirteen edges has at least seven faces and at least eight vertices. Euler's formula then forces exactly \((V,E,F)=(8,13,7)\), which the tables rule out.

## 7. The complete eight-vertex strip tables

A model-set entry such as `012A` denotes the set of the four model symbols shown. Only nontriangular faces have model columns; triangles permit all distinct vertex pairs. The Cartesian products of the model columns cover the entire model space for each complex. `Order` and `Hinges` have the same meaning as in Section 4.

### H1078

| Row | Models of F0 | Models of F1 | Models of F2 | Order | Hinges |
|---|---|---|---|---|---|
| 1 | 3689CEFHIJMOPRSTVWXY | 23 | 024 | 0162435 | 756032 |
| 2 | 0123ABCDEFKLMNOPUVWX | 134 | 0234 | 0345162 | 230156 |
| 3 | 0456ABCGHIKLMQRSUVWY | 01 | 134 | 0351426 | 321045 |
| 4 | 0456ABCGHIKLMQRSUVWY | 0234 | 134 | 0354261 | 320457 |
| 5 | 1478ADEGHJKNOQRTUVXY | 03 | 0234 | 0435162 | 402176 |
| 6 | 1478ADEGHJKNOQRTUVXY | 12 | 0234 | 0435162 | 432056 |
| 7 | 0123456789KLMNOPQRST | 0234 | 024 | 0534261 | 123067 |
| 8 | 0123456789KLMNOPQRST | 12 | 12 | 0534216 | 123405 |
| 9 | 0123ABCDEFKLMNOPUVWX | 0234 | 134 | 0534261 | 203457 |
| 10 | 2579BDFGIJLNPQSTUWXY | 024 | 1234 | 0615342 | 670234 |
| 11 | 2579BDFGIJLNPQSTUWXY | 0134 | 01 | 0624351 | 650321 |
| 12 | 3689CEFHIJMOPRSTVWXY | 0134 | 134 | 0624351 | 754021 |
| 13 | 6CHIRSVW | 0134 | 0234 | 1534062 | 120376 |
| 14 | 2BDFLNWX | 0234 | 03 | 1620345 | 756230 |

### H1080

| Row | Models of F0 | Models of F1 | Models of F2 | Order | Hinges |
|---|---|---|---|---|---|
| 1 | 3689CEFHIJMOPRSTVWXY | 01 | 134 | 0156234 | 071264 |
| 2 | 0456ABCGHIKLMQRSUVWY | 23 | 12 | 0341256 | 345671 |
| 3 | 0456ABCGHIKLMQRSUVWY | 024 | 0124 | 0341562 | 346017 |
| 4 | 0123ABCDEFKLMNOPUVWX | 134 | 0134 | 0341562 | 465712 |
| 5 | 0123456789KLMNOPQRST | 0124 | 03 | 0432651 | 543210 |
| 6 | 0123456789KLMNOPQRST | 0134 | 134 | 0432651 | 546217 |
| 7 | 0123456789KLMNOPQRST | 0124 | 12 | 0432651 | 546710 |
| 8 | 3689CEFHIJMOPRSTVWXY | 1234 | 134 | 0562341 | 012645 |
| 9 | 3689CEFHIJMOPRSTVWXY | 1234 | 024 | 0562341 | 017345 |
| 10 | 1478ADEGHJKNOQRTUVXY | 12 | 0234 | 0651432 | 210543 |
| 11 | 1478ADEGHJKNOQRTUVXY | 03 | 0234 | 0651432 | 217643 |
| 12 | 7DGJ | 0124 | 134 | 1560234 | 071264 |
| 13 | 2BDFLNWX | 0124 | 0234 | 1560432 | 071463 |
| 14 | 2579PST | 23 | 0234 | 2341056 | 346517 |

### H1082

| Row | Models of F0 | Models of F1 | Models of F2 | Order | Hinges |
|---|---|---|---|---|---|
| 1 | 135689ACDE | 589 | 024 | 0154326 | 645031 |
| 2 | 012345ABCD | 012678ABCE | 024 | 0453261 | 054312 |
| 3 | 245789BCDE | 479DE | 134 | 0451326 | 546302 |
| 4 | 245789BCDE | 034AB | 0234 | 0543162 | 540371 |
| 5 | 135689ACDE | 012345ABCD | 024 | 0543261 | 640317 |
| 6 | 135689ACDE | 168AE | 0234 | 0543162 | 650421 |
| 7 | 135689ACDE | 012345ABCD | 134 | 0543261 | 654027 |
| 8 | 012678ABCE | 135CD | 0124 | 0615432 | 174503 |
| 9 | 012678ABCE | 245789BCDE | 134 | 0623451 | 120456 |
| 10 | 034679ABDE | 168AE | 03 | 0621345 | 712405 |
| 11 | 034679ABDE | 245789BCDE | 024 | 0623451 | 713046 |
| 12 | 034679ABDE | 034679ABDE | 134 | 0624531 | 720543 |
| 13 | 278BC | 034679ABDE | 0134 | 1345062 | 304512 |
| 14 | 135CD | 135689ACDE | 01 | 1450326 | 456032 |
| 15 | 479DE | 245789BCDE | 0134 | 1534062 | 640572 |
| 16 | 479DE | 012678ABCE | 0124 | 1605432 | 275403 |
| 17 | 012 | 012345ABCD | 03 | 1620345 | 721045 |
| 18 | 278BC | 479DE | 1234 | 2315406 | 036451 |

### H1083

| Row | Models of F0 | Models of F1 | Models of F2 | Order | Hinges |
|---|---|---|---|---|---|
| 1 | 034679ABDE | 034AB | 0234 | 0361542 | 217453 |
| 2 | 135689ACDE | 168AE | 1234 | 0451362 | 346012 |
| 3 | 135689ACDE | 369 | 1234 | 0451362 | 354012 |
| 4 | 245789BCDE | 278BC | 0124 | 0451632 | 546120 |
| 5 | 245789BCDE | 067 | 024 | 0514236 | 564301 |
| 6 | 012345ABCD | 012345ABCD | 024 | 0542361 | 643017 |
| 7 | 012345ABCD | 479DE | 03 | 0542136 | 653412 |
| 8 | 012345ABCD | 012345ABCD | 134 | 0542361 | 654217 |
| 9 | 012678ABCE | 479DE | 12 | 0623145 | 720145 |
| 10 | 012678ABCE | 012678ABCE | 134 | 0632451 | 712456 |
| 11 | 369 | 135689ACDE | 0134 | 1360452 | 012354 |
| 12 | 168AE | 135689ACDE | 0134 | 1360452 | 017354 |
| 13 | 278BC | 245789BCDE | 0234 | 1360542 | 127543 |
| 14 | 034AB | 034679ABDE | 0124 | 1450632 | 456210 |
| 15 | 479DE | 012678ABCE | 03 | 1524036 | 643521 |
| 16 | 067 | 245789BCDE | 024 | 1603245 | 172034 |
| 17 | 479DE | 012345ABCD | 12 | 1632045 | 710254 |

### H1089

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Order | Hinges |
|---|---|---|---|---|---|---|
| 1 | 012678ABCE | 134 | 0234 | 024 | 0136542 | 275310 |
| 2 | 135689ACDE | 024 | 1234 | 134 | 0653142 | 534601 |
| 3 | 034679ABDE | 024 | 0134 | 024 | 0145632 | 601357 |
| 4 | 034679ABDE | 134 | 0134 | 134 | 0365412 | 643127 |
| 5 | 012678ABCE | 024 | 024 | 1234 | 0456213 | 213406 |
| 6 | 012345ABCD | 134 | 0124 | 024 | 0413652 | 127534 |
| 7 | 245789BCDE | 0124 | 134 | 024 | 0563241 | 345710 |
| 8 | 012345ABCD | 23 | 0234 | 134 | 0563142 | 134620 |
| 9 | 135689ACDE | 12 | 024 | 0134 | 0654123 | 531204 |
| 10 | 012678ABCE | 01 | 134 | 0134 | 0412563 | 207134 |
| 11 | 034679ABDE | 024 | 12 | 0234 | 0142563 | 601435 |
| 12 | 135689ACDE | 23 | 12 | 1234 | 0652413 | 534126 |
| 13 | 245789BCDE | 03 | 03 | 1234 | 0654213 | 341076 |
| 14 | 245789BCDE | 134 | 0134 | 03 | 0635412 | 354127 |
| 15 | 012678ABCE | 0124 | 024 | 03 | 0456321 | 213540 |
| 16 | 034679ABDE | 01 | 0124 | 12 | 0314562 | 670134 |
| 17 | 012678ABCE | 024 | 134 | 12 | 0413256 | 206713 |
| 18 | 135689ACDE | 1234 | 134 | 01 | 0653241 | 534712 |
| 19 | 034679ABDE | 1234 | 23 | 134 | 0365241 | 643102 |
| 20 | 012345ABCD | 024 | 0124 | 23 | 0413652 | 106534 |
| 21 | 034679ABDE | 134 | 134 | 23 | 0365214 | 653172 |
| 22 | 135689ACDE | 0134 | 024 | 01 | 0654231 | 531047 |
| 23 | 012678ABCE | 134 | 024 | 01 | 0132456 | 274013 |
| 24 | 012345ABCD | 23 | 01 | 12 | 0413256 | 126743 |

### H1091

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Order | Hinges |
|---|---|---|---|---|---|---|
| 1 | 012345ABCD | 024 | 0134 | 134 | 0163452 | 075612 |
| 2 | 135689ACDE | 134 | 0124 | 024 | 0361452 | 473601 |
| 3 | 135689ACDE | 1234 | 024 | 134 | 0254361 | 410653 |
| 4 | 012345ABCD | 134 | 134 | 0234 | 0452163 | 012637 |
| 5 | 012678ABCE | 024 | 23 | 0124 | 0615423 | 370164 |
| 6 | 034679ABDE | 0134 | 024 | 024 | 0632541 | 574106 |
| 7 | 245789BCDE | 024 | 134 | 0134 | 0245163 | 261075 |
| 8 | 034679ABDE | 12 | 134 | 1234 | 0614523 | 530126 |
| 9 | 278BC | 0134 | 0124 | 134 | 1360542 | 653201 |
| 10 | 245789BCDE | 12 | 0234 | 024 | 0541632 | 210374 |
| 11 | 168AE | 03 | 0134 | 0124 | 2541603 | 206734 |
| 12 | 012345ABCD | 134 | 0234 | 01 | 0541632 | 016354 |
| 13 | 012678ABCE | 024 | 01 | 1234 | 0615243 | 370216 |
| 14 | 245789BCDE | 0234 | 12 | 134 | 0542361 | 201657 |
| 15 | 135689ACDE | 024 | 0134 | 01 | 0361452 | 457012 |
| 16 | 034679ABDE | 134 | 0134 | 03 | 0361452 | 573602 |
| 17 | 135689ACDE | 024 | 134 | 12 | 0325416 | 462107 |
| 18 | 012678ABCE | 024 | 1234 | 03 | 0631542 | 357016 |
| 19 | 034679ABDE | 03 | 03 | 0124 | 0614523 | 576024 |
| 20 | 245 | 0134 | 024 | 024 | 1405236 | 602147 |
| 21 | 369 | 0234 | 024 | 1234 | 1602543 | 754106 |
| 22 | 135689ACDE | 134 | 134 | 01 | 0361254 | 453620 |
| 23 | 034AB | 1234 | 12 | 03 | 1630425 | 375061 |
| 24 | 012678ABCE | 23 | 134 | 134 | 0163254 | 375620 |
| 25 | 479DE | 0134 | 12 | 0234 | 1245063 | 610257 |
| 26 | 012345ABCD | 12 | 03 | 01 | 0163254 | 035421 |
| 27 | 012678ABCE | 12 | 134 | 134 | 0145236 | 301265 |

### H1093

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Order | Hinges |
|---|---|---|---|---|---|---|
| 1 | 012345ABCD | 024 | 134 | 0234 | 0152643 | 043721 |
| 2 | 135689ACDE | 134 | 024 | 0124 | 0251463 | 645127 |
| 3 | 012678ABCE | 134 | 134 | 0134 | 0146253 | 512734 |
| 4 | 034679ABDE | 024 | 0234 | 024 | 0514362 | 340176 |
| 5 | 012345ABCD | 134 | 0234 | 134 | 0415362 | 015426 |
| 6 | 135689ACDE | 024 | 134 | 1234 | 0625143 | 673402 |
| 7 | 012345ABCD | 134 | 1234 | 024 | 0463152 | 027153 |
| 8 | 012678ABCE | 0234 | 024 | 23 | 0526341 | 546210 |
| 9 | 278BC | 0234 | 024 | 0124 | 1405263 | 025467 |
| 10 | 034679ABDE | 024 | 0234 | 12 | 0514362 | 340276 |
| 11 | 135689ACDE | 134 | 134 | 1234 | 0625143 | 673512 |
| 12 | 034679ABDE | 01 | 024 | 0234 | 0512643 | 354621 |
| 13 | 012678ABCE | 024 | 12 | 0124 | 0521463 | 534027 |
| 14 | 245789BCDE | 024 | 23 | 0234 | 0625143 | 263401 |
| 15 | 479DE | 0234 | 0134 | 03 | 1435062 | 014327 |
| 16 | 135CD | 024 | 03 | 0234 | 3462015 | 127604 |
| 17 | 034679ABDE | 134 | 12 | 0124 | 0251463 | 345127 |
| 18 | 034679ABDE | 134 | 03 | 0124 | 0514623 | 351267 |
| 19 | 012 | 0124 | 03 | 0124 | 1504623 | 450267 |
| 20 | 012345ABCD | 23 | 23 | 134 | 0143526 | 012436 |
| 21 | 012345ABCD | 03 | 12 | 01 | 0152364 | 053472 |
| 22 | 012345ABCD | 12 | 134 | 134 | 0413625 | 014273 |
| 23 | 135689ACDE | 134 | 12 | 134 | 0632514 | 624351 |
| 24 | 012345ABCD | 23 | 024 | 12 | 0143625 | 012764 |
| 25 | 012345ABCD | 03 | 024 | 12 | 0152634 | 054672 |
| 26 | 135689ACDE | 134 | 03 | 134 | 0263514 | 672451 |

### H1095

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Order | Hinges |
|---|---|---|---|---|---|---|
| 1 | 012678ABCE | 23 | 0234 | 03 | 0136452 | 274501 |
| 2 | 012345ABCD | 1234 | 23 | 01 | 0263451 | 134502 |
| 3 | 012345ABCD | 1234 | 024 | 134 | 0263451 | 154602 |
| 4 | 245789BCDE | 1234 | 12 | 134 | 0263451 | 354602 |
| 5 | 034679ABDE | 0134 | 024 | 03 | 0362541 | 745106 |
| 6 | 012345ABCD | 024 | 1234 | 23 | 0513462 | 107653 |
| 7 | 012345ABCD | 12 | 134 | 1234 | 0512643 | 120356 |
| 8 | 012345ABCD | 23 | 0134 | 03 | 0513642 | 127450 |
| 9 | 012345ABCD | 0134 | 134 | 01 | 0526341 | 103456 |
| 10 | 012678ABCE | 01 | 12 | 0134 | 0514263 | 206534 |
| 11 | 012678ABCE | 0124 | 024 | 134 | 0526341 | 215460 |
| 12 | 245789BCDE | 23 | 0124 | 03 | 0631542 | 347205 |
| 13 | 245789BCDE | 0134 | 024 | 01 | 0632541 | 345106 |
| 14 | 245789BCDE | 03 | 0234 | 024 | 0631452 | 357601 |
| 15 | 245789BCDE | 12 | 0234 | 12 | 0634152 | 356021 |
| 16 | 135689ACDE | 03 | 12 | 024 | 0623145 | 435760 |
| 17 | 135689ACDE | 23 | 134 | 024 | 0624315 | 430572 |
| 18 | 135689ACDE | 134 | 134 | 0124 | 0625143 | 430265 |
| 19 | 135689ACDE | 024 | 0234 | 23 | 0643152 | 456701 |
| 20 | 067 | 0234 | 134 | 1234 | 1052643 | 720356 |
| 21 | 067 | 0124 | 03 | 23 | 1250346 | 012765 |
| 22 | 278BC | 0124 | 03 | 1234 | 1250643 | 012356 |
| 23 | 278BC | 0234 | 0124 | 23 | 1345062 | 760235 |
| 24 | 168AE | 0134 | 03 | 0124 | 1425063 | 601245 |
| 25 | 168AE | 0134 | 12 | 0124 | 1450623 | 602435 |
| 26 | 034AB | 1234 | 024 | 23 | 1543026 | 206715 |
| 27 | 479DE | 134 | 0134 | 0234 | 2514603 | 026537 |
| 28 | 369 | 024 | 0234 | 1234 | 2510643 | 107456 |
| 29 | 479DE | 03 | 134 | 0134 | 3641025 | 456730 |

### H1097

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Order | Hinges |
|---|---|---|---|---|---|---|
| 1 | 245789BCDE | 03 | 0134 | 01 | 0136542 | 347612 |
| 2 | 245789BCDE | 024 | 134 | 1234 | 0142563 | 302561 |
| 3 | 012345ABCD | 03 | 23 | 0234 | 0125643 | 435610 |
| 4 | 012345ABCD | 01 | 0134 | 024 | 0136542 | 407612 |
| 5 | 012345ABCD | 134 | 0124 | 024 | 0143652 | 420761 |
| 6 | 245789BCDE | 134 | 23 | 0134 | 0256413 | 356124 |
| 7 | 012345ABCD | 23 | 0234 | 01 | 0365412 | 476123 |
| 8 | 135689ACDE | 0134 | 01 | 03 | 0562431 | 561204 |
| 9 | 135689ACDE | 23 | 0234 | 23 | 0563412 | 561023 |
| 10 | 135689ACDE | 12 | 0124 | 024 | 0563142 | 567021 |
| 11 | 135689ACDE | 134 | 0124 | 01 | 0563142 | 567421 |
| 12 | 135689ACDE | 0124 | 01 | 12 | 0563241 | 567120 |
| 13 | 034679ABDE | 024 | 23 | 0124 | 0521463 | 653017 |
| 14 | 034679ABDE | 0234 | 03 | 024 | 0563421 | 617023 |
| 15 | 034679ABDE | 1234 | 134 | 024 | 0634521 | 670152 |
| 16 | 034679ABDE | 01 | 134 | 0134 | 0652413 | 615204 |
| 17 | 012678ABCE | 23 | 024 | 0234 | 0652143 | 761320 |
| 18 | 012678ABCE | 1234 | 12 | 23 | 0652341 | 765102 |
| 19 | 012678ABCE | 01 | 12 | 0134 | 0652413 | 765104 |
| 20 | 012678ABCE | 0134 | 134 | 134 | 0652431 | 765214 |
| 21 | 479DE | 0134 | 03 | 03 | 1342056 | 402361 |
| 22 | 245 | 0124 | 03 | 134 | 1420356 | 023416 |
| 23 | 278BC | 0124 | 03 | 1234 | 1420653 | 023761 |
| 24 | 012 | 0124 | 01 | 0134 | 1425603 | 021674 |
| 25 | 034AB | 1234 | 1234 | 03 | 1430652 | 204615 |
| 26 | 589 | 01 | 0234 | 0134 | 2056413 | 356104 |
| 27 | 168AE | 024 | 0234 | 0124 | 2146503 | 301657 |

### H1101

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Models of F4 | Order | Hinges |
|---|---|---|---|---|---|---|---|
| 1 | 1234 | 134 | 134 | 0234 | 024 | 0146253 | 265310 |
| 2 | 0134 | 024 | 0124 | 024 | 134 | 0641532 | 537104 |
| 3 | 024 | 0234 | 024 | 134 | 0234 | 1053624 | 701546 |
| 4 | 024 | 134 | 0234 | 0124 | 134 | 2150463 | 620734 |
| 5 | 0234 | 024 | 0234 | 024 | 024 | 0153642 | 710456 |
| 6 | 0134 | 134 | 024 | 134 | 0134 | 0351264 | 512643 |
| 7 | 134 | 0234 | 134 | 0124 | 134 | 1425063 | 731254 |
| 8 | 024 | 0134 | 0134 | 134 | 134 | 1504632 | 207351 |
| 9 | 01 | 1234 | 134 | 0124 | 024 | 1405263 | 650134 |
| 10 | 1234 | 024 | 134 | 03 | 1234 | 0536214 | 205317 |
| 11 | 134 | 01 | 024 | 0234 | 0234 | 3510624 | 012546 |
| 12 | 134 | 23 | 024 | 1234 | 1234 | 3506214 | 125467 |
| 13 | 1234 | 1234 | 134 | 01 | 024 | 0526341 | 213456 |
| 14 | 0134 | 01 | 134 | 024 | 0134 | 0635124 | 540213 |
| 15 | 1234 | 1234 | 12 | 024 | 024 | 0532641 | 204356 |
| 16 | 024 | 01 | 0124 | 1234 | 12 | 2640513 | 457021 |
| 17 | 0124 | 12 | 024 | 0134 | 01 | 0512643 | 016435 |
| 18 | 12 | 0234 | 0134 | 024 | 134 | 1463052 | 734021 |
| 19 | 0234 | 03 | 03 | 0124 | 024 | 0152463 | 721654 |
| 20 | 024 | 23 | 134 | 0134 | 0234 | 3625014 | 531076 |
| 21 | 1234 | 024 | 024 | 0134 | 23 | 0514263 | 217645 |
| 22 | 23 | 0234 | 0124 | 134 | 01 | 1053462 | 721534 |
| 23 | 01 | 01 | 0124 | 1234 | 01 | 2640513 | 435021 |
| 24 | 0124 | 01 | 23 | 134 | 0234 | 0513624 | 021536 |
| 25 | 134 | 1234 | 024 | 024 | 0134 | 1235064 | 640253 |
| 26 | 0234 | 03 | 12 | 024 | 0124 | 0153264 | 720435 |
| 27 | 0134 | 134 | 134 | 23 | 0234 | 0623514 | 531026 |
| 28 | 01 | 0234 | 134 | 0124 | 12 | 1405263 | 750134 |
| 29 | 12 | 0134 | 03 | 0124 | 024 | 1052463 | 201654 |
| 30 | 134 | 1234 | 03 | 23 | 01 | 1235046 | 610253 |
| 31 | 23 | 1234 | 23 | 12 | 1234 | 1263504 | 634127 |
| 32 | 23 | 0124 | 12 | 0134 | 134 | 1504263 | 127345 |
| 33 | 0234 | 12 | 1234 | 024 | 23 | 0415362 | 761043 |
| 34 | 0124 | 01 | 12 | 134 | 0134 | 0513624 | 021543 |
| 35 | 0124 | 03 | 12 | 23 | 134 | 0351426 | 012734 |
| 36 | 0234 | 134 | 01 | 01 | 23 | 0415236 | 762145 |
| 37 | 1234 | 01 | 03 | 03 | 03 | 0124635 | 216350 |
| 38 | 1234 | 134 | 23 | 12 | 01 | 0124635 | 263541 |
| 39 | 1234 | 03 | 134 | 01 | 12 | 0143625 | 275431 |
| 40 | 0234 | 024 | 01 | 03 | 01 | 0126435 | 714350 |
| 41 | 0234 | 23 | 03 | 03 | 01 | 0125346 | 761053 |
| 42 | 0124 | 12 | 12 | 03 | 03 | 0362415 | 054361 |

### H1104

| Row | Models of F0 | Models of F1 | Models of F2 | Models of F3 | Models of F4 | Order | Hinges |
|---|---|---|---|---|---|---|---|
| 1 | 1234 | 024 | 024 | 024 | 0134 | 0126534 | 351206 |
| 2 | 0234 | 134 | 0124 | 134 | 024 | 0156342 | 420175 |
| 3 | 0134 | 1234 | 134 | 134 | 134 | 0365241 | 710264 |
| 4 | 0134 | 024 | 134 | 0124 | 024 | 0415623 | 753026 |
| 5 | 1234 | 134 | 0234 | 024 | 134 | 0514362 | 324601 |
| 6 | 0124 | 024 | 024 | 134 | 0124 | 0651234 | 023517 |
| 7 | 024 | 0234 | 134 | 1234 | 134 | 1504263 | 304621 |
| 8 | 134 | 0134 | 024 | 0234 | 024 | 1504263 | 237510 |
| 9 | 024 | 0124 | 024 | 0124 | 134 | 1265043 | 512046 |
| 10 | 134 | 134 | 0234 | 134 | 1234 | 2305614 | 173024 |
| 11 | 1234 | 024 | 1234 | 134 | 024 | 0143652 | 357102 |
| 12 | 024 | 0234 | 024 | 0234 | 23 | 1562403 | 321540 |
| 13 | 134 | 0134 | 134 | 1234 | 01 | 1240563 | 267301 |
| 14 | 1234 | 1234 | 01 | 024 | 23 | 0563241 | 320654 |
| 15 | 024 | 23 | 0234 | 024 | 0134 | 2651034 | 123406 |
| 16 | 23 | 1234 | 134 | 01 | 0124 | 1056234 | 430267 |
| 17 | 0134 | 024 | 0134 | 134 | 03 | 0365142 | 710356 |
| 18 | 024 | 12 | 0134 | 12 | 0234 | 2365014 | 612045 |
| 19 | 134 | 1234 | 134 | 0124 | 12 | 1405623 | 473026 |
| 20 | 024 | 12 | 0234 | 0134 | 024 | 2650143 | 120457 |
| 21 | 03 | 0234 | 0134 | 03 | 134 | 1563042 | 320746 |
| 22 | 0124 | 024 | 03 | 024 | 0234 | 0326514 | 061235 |
| 23 | 03 | 024 | 0124 | 134 | 1234 | 2156304 | 530174 |
| 24 | 024 | 03 | 0234 | 0134 | 12 | 2615043 | 123047 |
| 25 | 134 | 0134 | 01 | 0124 | 024 | 1650423 | 203756 |
| 26 | 0124 | 0234 | 12 | 12 | 03 | 0634251 | 016523 |
| 27 | 23 | 01 | 0124 | 23 | 1234 | 2163504 | 521034 |
| 28 | 0134 | 12 | 024 | 03 | 1234 | 0356214 | 702154 |
| 29 | 024 | 0234 | 01 | 0124 | 23 | 1560423 | 320456 |
| 30 | 0234 | 134 | 134 | 134 | 01 | 0124365 | 426710 |
| 31 | 0134 | 12 | 12 | 23 | 12 | 0412536 | 745201 |
| 32 | 1234 | 01 | 01 | 01 | 0124 | 0561234 | 302567 |
| 33 | 01 | 0124 | 23 | 01 | 03 | 1430526 | 567021 |
| 34 | 03 | 134 | 01 | 01 | 0234 | 4230156 | 567420 |
| 35 | 0234 | 12 | 23 | 12 | 03 | 0143256 | 456120 |
| 36 | 0134 | 134 | 03 | 024 | 12 | 0415326 | 742061 |
| 37 | 1234 | 03 | 03 | 03 | 01 | 0153426 | 320761 |
| 38 | 0134 | 024 | 23 | 134 | 0234 | 0326514 | 712035 |
| 39 | 1234 | 01 | 03 | 23 | 03 | 0514236 | 325610 |
| 40 | 1234 | 03 | 12 | 134 | 024 | 0124365 | 325710 |
| 41 | 0234 | 12 | 01 | 03 | 01 | 0124356 | 456702 |
| 42 | 0124 | 23 | 03 | 024 | 1234 | 0326514 | 061234 |
| 43 | 0134 | 024 | 134 | 01 | 0234 | 0326514 | 762035 |

## 8. Three residual nine-vertex, fifteen-edge models

The main finite support search leaves seven models for \((V,E,F)=(9,15,8)\). This section handles models `009`, `010`, and `011`. Each is an exact triangular-hull model for all three pentagons; the other faces are triangles.

### 8.1. Hull-side ports and weak strips

If a simple polygon has triangular hull a,b,c, a non-hull vertex on the boundary chain from a to b cannot lie on either of the other hull sides: the intervening hull edge would meet a nonincident part of the polygon boundary. Thus it is either strictly inside the hull triangle or on the open side ab. In the latter case `(v,c)` is a weak support pair, with positive slab width.

Weak supporting pairs suffice when only face-interior intersections are forbidden. Draw one arc through each face connecting its chosen pair. The resulting embedded, face-labeled multigraph is connected and has zero or two odd vertices whenever the chosen pairs form a trail using every face once. The noncrossing Euler-transition lemma from `CONVEX_FACED_POSITIVE.md` supplies a noncrossing face order. Put the polygons in successive closed slabs. Repeated hinge labels and boundary contacts cause no interior overlap.

### 8.2. Model 009: three cevian planes

Its pentagons and actual hulls are

\[
\begin{aligned}
P_5&=(0,3,2,1,8), &\operatorname{hull}(P_5)&=(3,2,1),\\
P_6&=(0,3,4,5,6), &\operatorname{hull}(P_6)&=(3,4,5),\\
P_7&=(1,5,6,7,8), &\operatorname{hull}(P_7)&=(6,7,8).
\end{aligned}
\]

At least one of the six omitted vertices lies on the missing hull side of its pentagon. Suppose otherwise, so all six omitted-vertex occurrences are strictly inside their hull triangles.

The three pentagon planes cannot all coincide: their vertex union is all nine vertices. If exactly two planes coincide, their intersection with the third contains four of that third pentagon's vertices. For example, if the planes of \(P_5,P_6\) coincide, the points \(1,8,5,6\) are collinear in \(P_7\); then its omitted vertices 1 and 5 lie on the hull side 6--8, contrary to the assumption. The other two coincidences are identical after relabeling.

Thus the planes are distinct. Their pairwise intersection lines contain the original shared edges 0--3, 1--8, and 5--6. In each pentagon these two lines are cevians from two hull vertices through strictly interior points of its hull triangle. Two such cevians meet strictly inside the triangle: their extensions to the opposite hull sides have interlaced boundary endpoints. Hence the three planes have a common point T, which lies strictly inside all three hull triangles.

Now 1 is an extreme vertex of \(\operatorname{hull}(P_5)\), whereas both 8 and T lie in that hull and on their common line. Therefore T lies on the ray from 1 through 8. Likewise 8 is extreme in \(\operatorname{hull}(P_7)\), so T lies on the ray from 8 through 1. Thus T belongs to the open segment 1--8. The same argument with 5 and 6 gives T in the open segment 5--6. These are nonincident boundary edges of \(P_7\), contradicting simplicity.

Therefore at least one of the following additional weak pairs is available:

\[
P_5:(2,0)\text{ or }(2,8),\qquad
P_6:(4,0)\text{ or }(4,6),\qquad
P_7:(7,1)\text{ or }(7,5).
\]

### 8.3. Models 010 and 011 are geometrically impossible

These two exact hull assignments have the same complementary-notch obstruction. The configurations are listed below; each notch consists of the four vertices on the missing side of a triangular-hull pentagon.

| Model | Inner triangular face | Outer triangle | Pentagon hulls, in faces 5,6,7 | Four-vertex notches |
|---|---|---|---|---|
| 010 | `(0,7,8)` | `(3,4,6)` | `(4,2,3)`; `(4,5,6)`; `(1,3,6)` | `(4,0,8,3)`; `(4,0,7,6)`; `(3,8,7,6)` |
| 011 | `(2,3,4)` | `(1,5,8)` | `(0,5,8)`; `(1,8,7)`; `(1,5,6)` | `(5,4,3,8)`; `(1,2,3,8)`; `(1,2,4,5)` |

Call a polygon corner weakly reflex when its interior angle is at least \(\pi\). Two faces sharing an edge cannot both have weakly reflex corners at the same endpoint. Each would contain the ray extending that shared edge through the endpoint, producing an intersection beyond the prescribed common edge.

Each of the three inner vertices is cubic and belongs to two pentagons. It therefore accommodates at most one weakly reflex pentagon corner. Conversely each triangular-hull pentagon has at least one weakly reflex corner among its two non-hull vertices: its three hull vertices are strictly convex, and a polygon all of whose corners are strictly convex would have five hull vertices. There are three pentagons and three inner vertices. Equality is forced: every pentagon has exactly one weakly reflex omitted corner, and every inner vertex has exactly one such occurrence.

The unique weakly reflex corner of a pentagon is in fact strictly reflex. If it were flat, the other four corners would be strictly convex, so its hull would have four extreme vertices, not three. The other omitted corner is strictly convex.

Let a,b be the two hull vertices adjacent to the omitted boundary chain, x its strictly convex omitted corner, and y its strictly reflex one. The point x is nonextreme in the four-point set \(\{a,b,x,y\}\). If x lies on the hull side ab, this is immediate. Otherwise x and y are strictly inside the hull triangle, and the complementary quadrilateral notch is simple. Its angle at x is \(2\pi\) minus the pentagon angle, hence strictly reflex; consequently x is inside the triangle formed by the other three notch vertices.

At every inner vertex, the pentagon corner other than its unique weakly reflex occurrence is strictly convex. Thus every inner vertex is nonextreme in the convex hull of the six band vertices. Only the three outer vertices can be extreme, forcing all six band vertices into their common plane. In each pentagon the strictly reflex omitted corner lies strictly inside its hull triangle, so that pentagon's four notch vertices are noncollinear and span its face plane. All three pentagon planes therefore equal the band plane. Their union of vertices is all nine vertices, forcing the entire surface to be planar, a contradiction.

This excludes the exact support models `V9E15_010` and `V9E15_011`, including hull-side and flat-corner degeneracies. The argument also applies to the corresponding three-pentagon residual `V9E14_004` because it does not use the subdivision of the opposite cap.

### 8.4. Explicit completion for model 009

In this table a vertex walk has nine entries, one more than the eight-face order. Each face uses the two consecutive entries of the walk. Every pair except the displayed extra pair joins vertices of an actual hull triangle. Thus each weak-pair alternative in Section 8.2 gives a valid strip unfolding.

| Extra face | Extra weak pair | Face order | Vertex walk |
|---|---|---|---|
| 5 | (0,2) | 0,7,1,5,2,3,4,6 | 0,6,7,0,2,1,4,3,4 |
| 5 | (2,8) | 0,7,1,5,2,3,4,6 | 0,6,7,8,2,1,4,3,4 |
| 6 | (0,4) | 0,7,1,6,2,3,4,5 | 0,6,7,0,4,1,4,2,1 |
| 6 | (4,6) | 0,1,7,6,2,3,4,5 | 0,7,8,6,4,1,4,2,1 |
| 7 | (1,7) | 2,4,3,6,5,7,0,1 | 1,2,4,5,3,1,7,0,7 |
| 7 | (5,7) | 2,4,5,3,6,7,0,1 | 1,2,3,1,4,5,7,0,7 |

## 9. Verification scope

The seven-vertex and eight-vertex proofs use the complete printed path tables and the independent hand classification in `count-minima-catalogue.md`. Every table row is checked directly against the displayed face cycles and support models; each table's model rectangles exhaust its finite Cartesian product. Thus no optimization result or unprinted coordinate sample is a proof premise.

For a reproducible audit of the exact displayed data, run:

```bash
python scripts/vertex/minima/minima_lower_v7.py --check
python scripts/vertex/minima/minima_lower_v8_e13_certificate.py --check
```

The checks use only the Python standard library. The optimization routines are used only when regenerating a small cover; they are not invoked by `--check`.

The residual nine-vertex statements use the geometric arguments above and the six displayed walks. They supplement the main support-model census; they are not by themselves a proof that all nine-vertex polyhedra unfold. No Lean formalization is claimed.
