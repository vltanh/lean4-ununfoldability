# Incidence types for the vertex and edge minima

This note concerns embedded polyhedral spheres whose graph is simple and
3-connected, with each original polygonal face kept intact. Faces may be
concave. It supplies an independent hand classification for the seven-vertex
case and a reproducible computational census for eight and nine vertices.

## 1. The numerical reduction

For a polyhedral sphere,

\[
F=E-V+2,\qquad
E\ge\lceil 3V/2\rceil,\qquad
\sum_f (|f|-3)=3V-6-E.
\]

The previously proved positive results cover every sphere with at most six
faces and every sphere with at most two nontriangular faces. Therefore any
remaining counterexample must satisfy

\[
E\ge V+5,\qquad E\le3V-9.
\]

For seven vertices these inequalities force

\[
(V,E,F)=(7,12,7),\qquad
\{|f|\} = \{4,4,4,3,3,3,3\}.
\]

Indeed, the total face excess is three, and there must be at least three
nontriangular faces. Thus all three are quadrilaterals. The five types below
are the entire remaining seven-vertex problem. Their positive unfolding
certificates appear in `count-minima-lower-tables.md`.

## 2. A hand classification of the five seven-vertex types

Let G be a 3-connected plane graph with seven vertices, twelve edges, four
triangular faces, and three quadrilateral faces. Its total degree is 24.
Its possible degree sequences are

\[
(6,3^6),\qquad(5,4,3^5),\qquad(4^3,3^4).
\]

The first is impossible here: the degree-six vertex is universal, and the
other six vertices induce a 2-regular graph. Three-connectivity makes this
graph a six-cycle, giving a wheel with six triangles and one hexagon.

We use the elementary Y-to-triangle observation: deleting a degree-three
vertex and completing its three neighbors to a triangle preserves
3-connectivity. After deleting any two surviving vertices, every portion of
a path that formerly passed through the removed vertex can be replaced by
an edge of the neighbor triangle. The replacement is planar in the disk
formerly occupied by the three incident faces.

### Case A: a degree-three vertex is incident to three triangles

Delete this vertex. Its neighbors already form a triangle, so the resulting
graph has six vertices and nine edges and remains 3-connected. It is cubic.
The complement of a cubic graph on six vertices is 2-regular, hence either
a six-cycle or two disjoint triangles. The latter complement would give
the nonplanar graph K(3,3). Thus the resulting graph is the triangular prism.
Its two triangular faces are equivalent, so inserting a vertex into a
triangular face gives exactly one type, **G1006** below.

### Case B: a degree-three vertex is incident to exactly two triangles

Write its neighbors in cyclic order as a,b,c. Its incident faces are
vab, vbc, and vcda. A facial cycle in a 3-connected plane graph has no chord,
so ac is absent. Delete v and add ac. This is the Y-to-triangle operation,
and gives a 3-connected plane graph H with six vertices, ten edges, four
triangular faces, and two quadrilateral faces.

We can classify H directly. Its degree sequence is either (5,3^5) or
(4^2,3^4). The former makes it the pentagonal wheel, which has a pentagonal
face. In the latter case its complement has degree sequence (1^2,2^4),
so the complement is one of

\[
P_6,\qquad P_3\sqcup C_3,\qquad P_2\sqcup C_4.
\]

The middle possibility contains K(3,3) after taking complements. In the
last possibility, deleting the two vertices of P2 disconnects the
complement. Therefore **H is the complement of P6**.

One labeling of H has triangular faces

\[
015,\quad012,\quad123,\quad234
\]

and quadrilateral faces 0542 and 1345. Its triangular-face adjacency graph
is the four-vertex path written above. To recover G, subdivide one of the
three edges shared by consecutive triangular faces and join the new vertex
to the third vertex of one of these two faces. Reversing the four-face path
is an automorphism. There are exactly three choices up to this symmetry:

| Shared edge | Triangle receiving the new spoke | Resulting type |
|---|---|---|
| An end edge of the four-face path | The internal triangle | G993 |
| The middle edge of the four-face path | Either adjacent triangle | G997 |
| An end edge of the four-face path | The terminal triangle | G999 |

Equivalently, on the displayed labeling of H, use respectively edge 01
with a spoke to 2, edge 12 with a spoke to 0, or edge 01 with a spoke to 5.

### Case C: each degree-three vertex is incident to at most one triangle

First exclude degree sequence (5,4,3^5). The five degree-three vertices
contribute at most five of the twelve triangle-vertex incidences, so the
two higher-degree vertices must contribute at least seven. But four
triangles can contribute at most six incidences with two fixed vertices:
at most two triangles contain both vertices, because both would use their
common edge. This is a contradiction.

The degree sequence is therefore (4^3,3^4). Let a,b,c denote the three
degree-four vertices, and call the other four vertices low vertices.
The high vertices contribute at least eight triangle incidences.

Suppose no triangular face has all three high vertices. Each of the four
triangles then has exactly two high vertices and a different low vertex.
The graph induced by a,b,c has at least two edges. If it has two, both
edges must support two triangular faces, making their common endpoint
adjacent to all four low vertices as well as its two high neighbors,
contrary to degree four. If it has three, the four triangular faces require
eight distinct high-low edges, but the three high vertices have room for
only six. Thus abc is a triangular face.

The other three triangles together contain at least five high incidences.
Their high-vertex counts are therefore either (2,2,1) or (2,2,2). Each edge
of abc can support at most one additional triangular face. In the first
case the two triangles with two high vertices use distinct edges of abc.
Their common high endpoint already has two low neighbors; each of the other
high endpoints has one. The third triangle would require two further low
neighbors at a single high vertex. None has room, so this case is impossible.

Consequently the other triangles are abx, bcy, caz, with distinct low
vertices x,y,z. Every high vertex now has degree four. The fourth low
vertex w has no high neighbor, so it must be adjacent to x,y,z. These edges
also complete the degrees of x,y,z. This gives exactly one graph, **G1005**.

The three cases exhaust all possibilities and establish the five-type
classification without relying on graph-generation software.

## 3. Explicit face cycles

The numeric names below agree with the standard NetworkX graph-atlas labels;
the hand proof above does not depend on that atlas.

| Type | Quadrilateral faces | Triangular faces |
|---|---|---|
| G993 | (0,4,2,5); (1,5,2,3); (2,4,6,3) | (0,5,6); (0,6,4); (1,3,6); (1,6,5) |
| G997 | (0,3,2,4); (1,5,2,3); (1,6,4,5) | (0,4,6); (0,6,3); (1,3,6); (2,5,4) |
| G999 | (0,3,4,6); (0,6,1,5); (1,2,4,5) | (0,5,3); (1,6,2); (2,6,4); (3,5,4) |
| G1005 | (0,4,2,6); (0,6,1,3); (1,6,2,5) | (0,3,4); (1,5,3); (2,4,5); (3,5,4) |
| G1006 | (0,1,6,5); (0,5,3,4); (1,4,3,6) | (0,4,1); (2,3,5); (2,5,6); (2,6,3) |

The graphs are distinct. G993 has a degree-five vertex. G1006 has a
degree-three vertex incident to three triangular faces. G1005 has none
incident to two. For G997 and G999, the numbers of degree-three vertices
incident to two triangular faces are respectively one and two.

## 4. The eight- and nine-vertex census

The following are counts of combinatorial candidates, not claims of
geometric obstruction. Every listed graph is simple, planar, and
3-connected, has at least seven faces, and has at least three nontriangular
faces. Graphs already covered by the two general positive theorems are
excluded.

| Vertices | Edges | Faces | Candidate incidence types |
|---:|---:|---:|---:|
| 7 | 12 | 7 | 5 |
| 8 | 13 | 7 | 11 |
| 8 | 14 | 8 | 36 |
| 8 | 15 | 9 | 47 |
| 9 | 14 | 7 | 8 |
| 9 | 15 | 8 | 74 |
| 9 | 16 | 9 | 286 |
| 9 | 17 | 10 | 560 |
| 9 | 18 | 11 | 506 |

There are 1,533 candidate types in total. The complete edge lists, cyclic
face boundaries, degree lists, and face-size lists are in
`data/vertex/minima/minima_graph_catalogue.json.gz`. Its `graphs` array contains records
with fields `id`, `V`, `E`, `F`, `faces`, `edges`, `degrees`, and `face_sizes`.

### Reproduction and exhaustiveness

Run:

```bash
python research/minima_graph_catalogue.py
```

The script begins with one spherical triangulation of each order and
enumerates all triangulations reachable by diagonal flips, identifying
isomorphic graphs exactly. The flip graph of spherical triangulations of a
fixed order is connected (Wagner's theorem). The resulting maximal counts
are 5, 14, and 50 for orders seven, eight, and nine.

It then deletes edges, retaining only 3-connected graphs, down to the
required edge minimum. This is exhaustive: any simple 3-connected plane
graph can be completed to a triangulation without adding vertices, and
all intermediate edge-addition graphs remain 3-connected. Reversing that
sequence is one of the deletion sequences explored. Hashes only select
candidate isomorphism buckets; graphs in each bucket are compared by an
exact isomorphism test. Three-connectivity is checked by explicitly
deleting every pair of vertices and testing connectivity.

### Explicit coverage certificate and independent verification

The census does not have to be trusted as an undocumented generator result.
`data/vertex/minima/minima_graph_closure_certificate.json.gz` supplies a finite coverage
certificate containing:

- 2,893 graph records, including all 5, 14, and 50 triangulation
  representatives on seven, eight, and nine vertices;
- 873 diagonal-flip witnesses, covering every allowable flip from every
  listed triangulation;
- 19,719 edge-deletion witnesses, covering every edge deletion that
  preserves 3-connectivity and stays in the listed edge ranges;
- explicit vertex permutations identifying every transformed graph with
  its named target;
- explicit correspondences to all 1,533 entries in the candidate file.

Each graph record includes all edges and all cyclic face boundaries. Each
flip record has the form

```text
[old_endpoint_1, old_endpoint_2, new_endpoint_1, new_endpoint_2,
 target_graph_id, vertex_permutation]
```

and each deletion record has the form

```text
[endpoint_1, endpoint_2, target_graph_id, vertex_permutation]
```

The independent checker uses only the Python standard library:

```bash
python scripts/vertex/minima/minima_graph_verify_certificate.py
```

It imports neither NetworkX nor the generator. It checks the supplied
permutations directly, reconstructs every flip and deletion obligation,
tests 3-connectivity by deleting every vertex pair, and checks every
polygonal embedding: edge incidences, cyclic vertex links, coherent
orientability, Euler characteristic two, and proper face intersections.
It also checks exact coverage of the separate candidate file. The checker
completed successfully with the totals above.

The coverage argument is short. A nonempty list of spherical
triangulations closed under every diagonal flip contains a representative
of every triangulation, by Wagner's theorem. If a target polyhedral graph
G completes to a listed triangulation H, delete the edges of H that are
absent from G. Every intermediate graph contains G and hence remains
3-connected. The deletion witnesses keep each intermediate graph in the
listed census, until G is reached. The candidate classification then
either supplies its listed representative or places it in one of the two
already-proved positive classes.

The independent checker does not test pairwise nonisomorphism of listed
graphs, because duplicates cannot invalidate this coverage argument.
The enumerator separately removes isomorphic duplicates with exact graph
isomorphism tests. Thus the tabulated counts are census counts, while the
independently verified property needed by a finite unfolding proof is
coverage.

To regenerate the explicit witnesses, run:

```bash
python research/minima_graph_build_certificate.py
```

Independent references for the triangulation enumeration and flip theorem:

- [Brinkmann and McKay's official plantri page](https://users.cecs.anu.edu.au/~bdm/plantri/).
- [*On Flips in Polyhedral Surfaces*, author-hosted paper](https://ris.utwente.nl/ws/portalfiles/portal/25287300/On_Flips_In_Polyhedral_Surfaces.pdf).

### What each remaining block would establish

The seven-vertex hand classification together with its unfolding
certificates gives Vmin at least eight and Emin at least thirteen.
To prove Emin at least fourteen, it is enough to resolve the eleven
(8,13,7) types. To prove Emin at least fifteen, it then suffices to resolve
the thirty-six (8,14,8) types and eight (9,14,7) types. Since degree at
least three gives E at least fifteen whenever V is at least ten, no
higher-order graph can affect the fourteen-edge question.

Proving Vmin at least ten requires all the listed eight- and nine-vertex
blocks, including those with more than fourteen edges. The existing
ten-vertex, fifteen-edge construction would then make both bounds sharp.
Until those geometric questions are settled, the census alone supplies
no such sharpness claim.

## 5. A hand-sized classification of the eleven (8,13,7) types

Duality turns this case into the classification of simple 3-connected
plane graphs with seven vertices and thirteen edges. Each completes to a
seven-vertex triangulation by adding two edges. There are exactly five
such triangulations; the following argument establishes this independently
of graph-generation software or Wagner's theorem.

### The five seven-vertex triangulations

On five vertices the only triangulation is K5 with one edge removed, the
triangular bipyramid. Its faces are equivalent. A six-vertex triangulation
with a degree-three vertex therefore comes from inserting a vertex into
one of these faces and is unique. Call it S. A six-vertex triangulation
without a degree-three vertex is 4-regular and hence the octahedral graph
(its complement is a perfect matching). Thus there are exactly two
six-vertex triangulations.

Use the following labeling of S:

\[
014,015,024,025,145,234,235,345.
\]

Its face orbits have representatives 014, 024, and 145; the permutations
(0 2)(1 3) and (4 5) exhibit these orbits. Inserting a seventh vertex into
them gives three distinct triangulations. The octahedral graph has one
face orbit, giving a fourth.

For completeness, consider a seven-vertex triangulation with minimum
degree four. Its degree sequence is either (6,4^6) or (5^2,4^5). A
universal vertex in the former case would leave a triangulated hexagon;
an ear of that hexagon would have degree three in the sphere, impossible.
In the latter case, suppose the two degree-five vertices are adjacent.
They have at least three common neighbors. Only two associated triangles
can be facial, so some triangle separates the sphere. Of the four
vertices off that triangle, at most two lie on one of its sides. A
triangulated triangular disk with one or two interior vertices has an
interior vertex of degree three: with two, their total degree is at most
seven. This is again impossible. The two degree-five vertices are
therefore nonadjacent. They join every other vertex, and those other
five vertices induce a five-cycle. This is the pentagonal bipyramid,
the fifth triangulation.

Here are explicit labels for all five. Writing 012 means the triangular
face (0,1,2).

| Name | Ten triangular faces | Symmetry generators used below |
|---|---|---|
| T1186 | 012, 015, 024, 034, 035, 126, 135, 136, 234, 236 | (0 1)(4 6); (1 2)(4 5) |
| T1187 | 013, 014, 023, 024, 135, 145, 236, 246, 345, 346 | (1 2)(5 6); (3 4) |
| T1190 | 013, 016, 034, 046, 136, 245, 246, 256, 345, 356 | (0 5)(1 2)(3 4) |
| T1205 | 045, 046, 056, 123, 126, 135, 156, 234, 246, 345 | (4 5)(1 2); (5 6)(2 3) |
| T1212 | 015, 016, 045, 046, 125, 126, 235, 236, 345, 346 | (0 1 2 3 4); (1 4)(2 3); (5 6) |

### Exhaust all two-edge deletions

Only deletion pairs leaving minimum degree at least three need to be
considered. Their numbers in the five rows above are respectively
15, 24, 30, 48, and 75. These counts follow by choosing pairs among
edges whose endpoints initially have degree at least four, then excluding
pairs incident to a common degree-four vertex. The resulting formulas are

\[
\binom62=15,\quad
\binom92-\binom42-2\binom32=24,\quad
\binom92-2\binom32=30,\quad
\binom{12}2-3\binom42=48,\quad
\binom{15}2-5\binom42=75.
\]

The table lists every orbit of these pairs under the displayed symmetries.
The orbit sizes sum to the respective totals. A result of “cut 34,” for
example, means that removing vertices 3 and 4 disconnects the resulting
graph, so that row is inadmissible. All other results are the explicitly
defined graphs D1078 through D1104 below.

| Triangulation | Deleted edges | Orbit size | Result |
|---|---|---:|---|
| T1186 | 01, 02 | 3 | D1078 |
| T1186 | 01, 03 | 6 | D1082 |
| T1186 | 01, 23 | 3 | D1093 |
| T1186 | 03, 13 | 3 | D1095 |
| T1187 | 01, 23 | 4 | cut 34 |
| T1187 | 01, 34 | 2 | cut 34 |
| T1187 | 03, 13 | 4 | D1078 |
| T1187 | 03, 14 | 4 | D1082 |
| T1187 | 03, 34 | 2 | D1093 |
| T1187 | 13, 23 | 2 | D1080 |
| T1187 | 13, 24 | 2 | D1083 |
| T1187 | 13, 34 | 4 | D1089 |
| T1190 | 03, 34 | 2 | D1078 |
| T1190 | 03, 35 | 2 | cut 46 |
| T1190 | 03, 36 | 2 | D1082 |
| T1190 | 03, 45 | 1 | D1080 |
| T1190 | 03, 46 | 2 | D1089 |
| T1190 | 03, 56 | 2 | D1083 |
| T1190 | 04, 34 | 2 | cut 36 |
| T1190 | 04, 35 | 1 | cut 46 |
| T1190 | 04, 36 | 2 | cut 36 |
| T1190 | 04, 46 | 2 | cut 36 |
| T1190 | 04, 56 | 2 | cut 36 |
| T1190 | 06, 34 | 2 | D1091 |
| T1190 | 06, 36 | 2 | D1091 |
| T1190 | 06, 46 | 2 | D1097 |
| T1190 | 06, 56 | 1 | D1083 |
| T1190 | 34, 36 | 2 | D1091 |
| T1190 | 36, 46 | 1 | D1101 |
| T1205 | 12, 34 | 6 | D1082 |
| T1205 | 12, 45 | 3 | D1093 |
| T1205 | 12, 46 | 6 | D1095 |
| T1205 | 15, 24 | 3 | cut 36 |
| T1205 | 15, 26 | 6 | D1091 |
| T1205 | 15, 35 | 3 | cut 46 |
| T1205 | 15, 45 | 6 | D1089 |
| T1205 | 15, 46 | 6 | D1101 |
| T1205 | 15, 56 | 6 | D1097 |
| T1205 | 45, 46 | 3 | D1104 |
| T1212 | 01, 23 | 5 | cut 56 |
| T1212 | 01, 25 | 20 | D1089 |
| T1212 | 01, 35 | 10 | D1093 |
| T1212 | 05, 15 | 10 | D1097 |
| T1212 | 05, 16 | 10 | D1104 |
| T1212 | 05, 25 | 10 | D1095 |
| T1212 | 05, 26 | 10 | D1101 |

Each target is specified completely by the following eight **nonedges**;
every other pair from {0,1,2,3,4,5,6} is an edge.

| Target | Nonedges |
|---|---|
| D1078 | 02, 03, 06, 13, 14, 16, 24, 26 |
| D1080 | 15, 16, 23, 24, 34, 36, 45, 56 |
| D1082 | 02, 05, 13, 15, 16, 24, 26, 56 |
| D1083 | 02, 03, 05, 13, 14, 24, 26, 34 |
| D1089 | 01, 02, 03, 13, 14, 24, 25, 56 |
| D1091 | 02, 05, 06, 13, 24, 35, 36, 46 |
| D1093 | 01, 02, 05, 12, 14, 26, 34, 56 |
| D1095 | 01, 02, 03, 12, 14, 26, 35, 45 |
| D1097 | 02, 03, 04, 13, 14, 36, 45, 56 |
| D1101 | 01, 02, 03, 14, 15, 24, 36, 56 |
| D1104 | 02, 03, 04, 12, 15, 16, 35, 46 |

This supplies an exhaustive, hand-verifiable eleven-type list. The numeric
names are labels only; no completeness property of a graph atlas is used.
The eleven targets are pairwise nonisomorphic: in their complements, the
multisets of pairs consisting of a vertex degree and its sorted neighbor
degrees are all different. This can be checked directly from the eight
nonedges in each row.
For convenient checking, `data/vertex/minima/minima_graph_dual7_certificate.json`
also supplies the vertex permutation for each successful table row and
the explicit separating pair for every rejected row. The standard-library
checker

```bash
python scripts/vertex/minima/minima_graph_verify_dual7.py
```

independently checks the five symmetry groups, all 192 eligible deletion
pairs, their 46 disjoint orbits, the stated graph isomorphisms, all rejected
separating-pair witnesses, all eleven target embeddings, and the distinct
complement profiles. It completed
successfully. The duals of these eleven graphs are exactly the eleven
(8,13,7) incidence types treated in the unfolding certificate.
