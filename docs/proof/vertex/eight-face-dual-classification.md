# An elementary classification of eight-vertex sphere triangulations

**There are exactly fourteen simple sphere triangulations on eight
vertices.** Equivalently, there are fourteen cubic polyhedral incidence
types with eight faces. This is an elementary finite classification, with
every symmetry orbit and relabeling printed below. No graph-enumeration
program is a premise of the proof, and no claim of novelty is made.

We use the already proved
[five-type classification on seven vertices](seven-face-dual-classification.md).
The new finite check consists of sixteen face-insertion rows and four
edge-splitting rows.

## 1. The two reductions

A sphere triangulation on `n` vertices has `3n−6` edges, minimum degree at
least three, and degree sum `6n−12`. At `n=8` the average degree is `9/2`.

If a degree-three vertex exists, delete its open star and fill the resulting
triangular boundary with one face. This gives a seven-vertex triangulation.
Conversely the original graph is recovered by **stacking**: insert a new
vertex in a triangular face and join it to that face's three corners.

It remains to consider minimum degree at least four. The average degree
forces a degree-four vertex `v`, with distinct cyclic neighbors `a,b,c,d`.
Deleting its open star leaves a quadrilateral face. At least one diagonal
of this quadrilateral is missing: if both were already present, they would
join alternating boundary vertices through the complementary disk and
would cross. Add a missing diagonal, say `ac`, to obtain a seven-vertex
triangulation.

The inverse operation removes the edge `ac`, whose incident faces are
`abc,acd`, and replaces those two faces by

\[
abv,\quad bcv,\quad cdv,\quad dav.
\]

Call this **splitting the edge `ac`**. It leaves the degrees of `a,c`
unchanged, increases the degrees of `b,d` by one, and introduces a
degree-four vertex. All other degrees are unchanged.

Thus, in this minimum-degree-four case, **every degree-three vertex of the
seven-vertex source must be one of the two opposite vertices `b,d`**.
This sharply reduces the edge-splitting check.

## 2. Explicit seven-vertex sources

Write `ijk` for the unordered triangular face `{i,j,k}`. Source names
`S1,...,S5` agree with the order of the five cubic duals in
the [seven-face path table](convex-faced-seven-face-tables.md). Their relationship with the earlier proof's
construction names is `S1=A`, `S2=E`, `S3=B`, `S4=C`, and `S5=D`.

The following face lists specify the embeddings completely.

| Source | Ten triangular faces | Symmetry generators |
| --- | --- | --- |
| S1 | 013, 016, 023, 024, 045, 056, 123, 124, 145, 156 | (0 1); (2 5)(3 6) |
| S2 | 023, 024, 036, 045, 056, 123, 124, 136, 145, 156 | (0 1); (3 4)(5 6); (2 3)(4 6) |
| S3 | 013, 016, 034, 045, 056, 123, 124, 145, 156, 234 | (0 4)(2 6)(3 5) |
| S4 | 013, 016, 023, 025, 056, 123, 124, 145, 156, 245 | (2 5)(3 6); (0 2)(4 6) |
| S5 | 034, 036, 045, 056, 123, 124, 136, 145, 156, 234 | (3 4)(5 6); (0 5)(1 3) |

Each displayed permutation visibly sends the source face list to itself.
For the tables below it is unnecessary to prove that these generate the
full automorphism group. It suffices that they generate the displayed
orbits and that those orbits partition the complete face or eligible-edge
list. Both facts are checked directly from the printed permutations.

Every new vertex introduced by stacking or splitting is labeled `7`.

## 3. The fourteen targets

The targets below are labeled `T1,...,T14`, in the order of identifiers
`N8E18G0001,...,N8E18G0014` in the [eight-face path table](convex-faced-eight-face-tables.md). Their twelve
triangular faces are listed so that every isomorphism in the later tables
can be checked without access to that file.

| Target | Twelve triangular faces | Sorted degree sequence |
| --- | --- | --- |
| T1 | 013, 017, 023, 024, 045, 056, 067, 123, 124, 145, 156, 167 | 7,7,4,4,4,4,3,3 |
| T2 | 023, 024, 037, 045, 056, 067, 123, 124, 137, 145, 156, 167 | 6,6,4,4,4,4,4,4 |
| T3 | 013, 017, 034, 045, 056, 067, 123, 124, 145, 156, 167, 234 | 7,6,5,4,4,4,3,3 |
| T4 | 013, 017, 023, 025, 056, 067, 123, 124, 145, 156, 167, 245 | 7,6,5,5,4,3,3,3 |
| T5 | 034, 037, 045, 056, 067, 123, 124, 137, 145, 156, 167, 234 | 6,5,5,5,4,4,4,3 |
| T6 | 013, 017, 035, 056, 067, 123, 124, 145, 156, 167, 234, 345 | 7,5,5,5,4,4,3,3 |
| T7 | 013, 017, 034, 045, 056, 067, 123, 125, 156, 167, 234, 245 | 6,6,5,4,4,4,4,3 |
| T8 | 013, 017, 034, 045, 056, 067, 123, 124, 146, 167, 234, 456 | 6,6,6,5,4,3,3,3 |
| T9 | 013, 017, 034, 045, 056, 067, 123, 124, 145, 157, 234, 567 | 6,6,5,5,4,4,3,3 |
| T10 | 013, 017, 023, 025, 056, 067, 123, 124, 146, 167, 245, 456 | 6,6,5,5,4,4,3,3 |
| T11 | 034, 037, 045, 057, 123, 124, 137, 145, 156, 167, 234, 567 | 6,5,5,5,5,4,3,3 |
| T12 | 034, 037, 045, 056, 067, 124, 127, 145, 156, 167, 234, 237 | 5,5,5,5,4,4,4,4 |
| T13 | 034, 037, 045, 056, 067, 123, 124, 137, 145, 157, 234, 567 | 5,5,5,5,5,5,3,3 |
| T14 | 013, 017, 023, 025, 056, 067, 123, 124, 146, 167, 246, 256 | 6,6,6,6,3,3,3,3 |

The degree sequences distinguish every pair except `T9,T10`. Both of
those have two degree-three vertices. In `T9` they are `2,6`, with
neighbor sets `{1,3,4}` and `{0,5,7}`, so they have no common neighbor.
In `T10` they are `3,7`, with neighbor sets `{0,1,2}` and `{0,1,6}`, so
they have two common neighbors. Thus `T9` and `T10` are also nonisomorphic.

## 4. All triangulations having a degree-three vertex

The table lists every face orbit in each source. Stack in the **first**
face printed in the orbit. The resulting eight-vertex triangulation is
isomorphic to the indicated target by the displayed permutation.

A permutation written as eight digits `p0p1...p7` means that source
vertex `i` maps to target vertex `pi`. It includes the new vertex `7`.
Checking an entry means replacing the chosen source face by its three
stacked faces, applying the eight-digit relabeling, and comparing the
result with the target's twelve-face list above.

| Source | Complete face orbit; first face is representative | Target | Relabeling |
| --- | --- | --- | --- |
| S1 | 013, 016 | T1 | `01564237` |
| S1 | 023, 056, 123, 156 | T3 | `10435672` |
| S1 | 024, 045, 124, 145 | T4 | `10235674` |
| S2 | 023, 024, 036, 045, 056, 123, 124, 136, 145, 156 | T5 | `10435672` |
| S3 | 013, 145 | T4 | `01425673` |
| S3 | 016, 124 | T3 | `01234567` |
| S3 | 034, 045 | T8 | `14560327` |
| S3 | 056, 234 | T9 | `01234576` |
| S3 | 123, 156 | T6 | `31605427` |
| S4 | 013, 016, 123, 124, 145, 156 | T4 | `01564237` |
| S4 | 023, 056, 245 | T8 | `10435672` |
| S4 | 025 | T14 | `02134657` |
| S5 | 034, 136, 145 | T10 | `62301457` |
| S5 | 036, 045, 156 | T11 | `53214076` |
| S5 | 056 | T13 | `01234576` |
| S5 | 123, 124, 234 | T7 | `20615437` |

For `S1,S2,S3,S4,S5`, these orbit sizes respectively partition the ten
faces as

\[
2+4+4,\qquad 10,\qquad 2+2+2+2+2,\qquad 6+3+1,
\qquad 3+3+1+3.
\]

No face is omitted or repeated. The source symmetries send every listed
face in a row to its representative, so the sixteen rows cover every
possible stacking. Their distinct outputs are exactly

\[
T1,T3,T4,T5,T6,T7,T8,T9,T10,T11,T13,T14.
\]

Every one of these has a degree-three vertex, as the degree table shows.

## 5. All triangulations with minimum degree four

Use the degree observation in Section 1 to determine the only eligible
edge splits.

- `S1` has degree-three vertices `3,6`. Their only common neighbors
  are `0,1`. Therefore the only eligible split is edge `01`; its two
  incident faces are `013,016`, so its opposite vertices are indeed `3,6`.
- `S2` is the pentagonal bipyramid and has no degree-three vertices.
  Every edge is eligible. Its edges form two displayed orbits: the ten
  pole-to-cycle edges and the five edges of the cycle.
- `S3` has degree-three vertices `2,6`, with neighbor sets `{1,3,4}`
  and `{0,1,5}`. Their only common neighbor is `1`, so no edge can have
  both as opposite vertices. There is no eligible split.
- `S4` has three degree-three vertices `3,4,6`, while a split increases
  only two old degrees. There is no eligible split.
- `S5` has one degree-three vertex, namely `2`, with neighbors `1,3,4`.
  It can be opposite a split edge only for edges `13,14,34`. Each really
  occurs in a face with `2`, and the three form one symmetry orbit.

These four eligible edge orbits give the following complete table. Split
the first listed edge, then apply the displayed relabeling.

| Source | Complete eligible edge orbit; first is representative | Target | Relabeling |
| --- | --- | --- | --- |
| S1 | 01 | T2 | `01234567` |
| S2 | 02, 03, 04, 05, 06, 12, 13, 14, 15, 16 | T12 | `01274563` |
| S2 | 23, 24, 36, 45, 56 | T2 | `01253764` |
| S5 | 13, 14, 34 | T12 | `20514376` |

The only outputs are `T2` and `T12`; their minimum degrees are four.
Both appear explicitly, and their different degree sequences distinguish
them. In particular, the reduction has not assumed a degree-three vertex
in every triangulation.

## 6. Exhaustiveness and application

Every eight-vertex triangulation either has a degree-three vertex, or has
minimum degree four and therefore admits the degree-four reduction.
Sections 4 and 5 cover these alternatives exhaustively. Every one of the
fourteen target face lists is produced by a legitimate local operation on
a seven-vertex sphere triangulation, so every target exists as a sphere
triangulation. The degree and common-neighbor invariants prove that the
fourteen targets are pairwise nonisomorphic. This proves the classification.

For a cubic polyhedral sphere with eight faces, Euler's formula gives
`V=12,E=18`; its dual is a simple eight-vertex sphere triangulation. Thus
the same fourteen rows classify its incidence type. The classification
does not assert an unfolding theorem; geometry and support-path
certificates are separate steps.

The accompanying [classification certificate](../../../data/vertex/eight_vertex_classification.json) repeats
all source and target faces, symmetry generators, orbits, and relabelings.
They were discovered with finite permutation checks, without a graph
library. The proof above rests entirely on the reductions and the
displayed finite witnesses.
