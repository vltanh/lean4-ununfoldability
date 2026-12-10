# A four-face cap need not support two boundary edges

## Result and scope

The triangular-mantle support theorem does **not** extend to a cap obtained
by deleting one triangular side of a convex quadrangular pyramid.

**Theorem, with an exact finite certificate.** There is such a cap for
which neither of the two apex-to-base boundary edges supports any
nonoverlapping edge layout. Consequently at most one of its three
boundary edges can support an edge layout.

Here an edge layout keeps every original face intact, connects faces
through whole original edges, and has disjoint face interiors. A boundary
edge *supports* the layout when all placed faces lie in one closed
half-plane bounded by that edge's supporting line. Boundary contacts are
permitted. The claim excludes all such layouts, not only fan layouts.

**This is not an edge-unfolding obstruction.** The cap is part of a convex
pyramid and has an ordinary petal unfolding. The obstruction is to the
additional supporting-half-plane requirement. It does not close or refute
any of the remaining convex-faced minimum cases.

## 1. A small integer-coordinate cap

Use the vertices

| Vertex | Coordinates |
| --- | --- |
| A | `(0,0,0)` |
| B | `(4,0,0)` |
| C | `(8,12,0)` |
| D | `(-24,1,0)` |
| P | `(0,1,1)` |

The base `ABCD` is a strictly convex quadrilateral. The four cyclic turn
determinants are `48, 340, 296, 4`, all positive; the checker also verifies
that every non-endpoint vertex is strictly on the inner side of every
base edge. The apex `P` is strictly above its plane. Thus the convex hull
is a nondegenerate convex quadrangular pyramid.

Delete its triangular side `PAB`. The remaining cap has the four faces

`ABCD, PBC, PCD, PDA`

and triangular boundary `AB, BP, PA`. Its five possible internal hinges
are `BC, CD, DA, CP, DP`. All original faces remain intact throughout.

## 2. Why eight tree developments cover every candidate layout

Take any edge layout of the cap. Its retained face-adjacency graph is
connected. Select a spanning tree and cut its other hinges without moving
any placed face. Both half-plane containment and nonoverlap are preserved.

The dual graph has four vertices and exactly the five edges corresponding
to `BC, CD, DA, CP, DP`. Among its ten three-edge subsets, two are triangles
with an isolated face; the other **eight** are spanning trees. They appear
in the table below. The checker independently enumerates these subsets.

Fix the quadrilateral's placement to be its original `xy` coordinates.
Along a retained edge, the interiors of two convex positive-area faces
must lie on opposite sides of its line; otherwise they overlap near an
interior point of that edge. Each child triangle therefore has a unique
placement once its parent has been placed. Recursion determines the
entire development of each tree, up to a common rigid motion or reflection.

Every possible nonoverlapping edge layout consequently has the same face
positions as one of these eight canonical developments. This argument
also covers layouts with additional retained cycles.

## 3. Sixteen strict half-plane failures

For boundary `AP`, orient its supporting line so that the interior of its
incident face `PDA` is on the positive side. For boundary `BP`, use the
interior of `PBC` as the positive side. In each development, the certificate
finds a vertex copy strictly on the negative side of each line.

A vertex is identified by **both its face and its original label**:
cuts can separate copies of the same original vertex. In particular, the
copy of `P` in `PBC` need not be the copy of `P` belonging to boundary `AP`.

Each entry below gives a negative-side vertex copy and a positive integer
lower bound on the absolute signed determinant. These are unnormalized
planar determinants, with units of squared length; they are not Euclidean
distances or overlap areas.

| Retained hinges | Failing copy for AP | AP gap at least | Failing copy for BP | BP gap at least |
| --- | --- | ---: | --- | ---: |
| BC, CD, DA | P in PBC | 11 | D in PDA | 41 |
| BC, CD, DP | C in PCD | 10 | D in PDA | 41 |
| BC, DA, CP | D in PCD | 40 | D in PDA | 41 |
| BC, DA, DP | P in PBC | 11 | C in PCD | 47 |
| BC, CP, DP | D in ABCD | 39 | D in ABCD | 41 |
| CD, DA, CP | C in PCD | 10 | D in PDA | 23 |
| CD, CP, DP | C in PCD | 10 | D in PDA | 23 |
| DA, CP, DP | C in PCD | 10 | C in ABCD | 51 |

The incident triangle has interior points strictly on the positive side;
the displayed vertex lies strictly on the negative side. Therefore neither
closed half-plane contains the whole cap. Every one of the eight trees
fails at `AP` and at `BP`, proving the theorem.

## 4. Exact replay

The verifier uses only Python integers, `Fraction`, and integer square
roots. Coordinates are enclosed by outward-rounded intervals with fixed
denominator `2^80`. To attach vertex `c` across hinge `ab`, with placed
endpoints `A,B`, it uses

\[
L=\lVert b-a\rVert^2,\qquad
\alpha=\frac{L+\lVert c-a\rVert^2-\lVert c-b\rVert^2}{2L},
\qquad q=\frac{\lVert c-a\rVert^2}{L}-\alpha^2,
\]

\[
C=A+\alpha(B-A)\mathbin{\pm}\sqrt q\,R(B-A).
\]

The sign is chosen opposite the parent face, with its sign certified by a
strict interval determinant. Integer squared inequalities certify each
square-root enclosure. Every arithmetic operation rounds outward. For
each recorded witness the verifier checks that the upper endpoint of its
signed determinant is at most the negative integer bound in the table.
The smallest certified bound is **10**.

Run from the repository root:

```sh
python scripts/edge/four_face_cap_support_certificate.py
```

To regenerate the same witness data and immediately verify it:

```sh
python scripts/edge/four_face_cap_support_certificate.py --write
```

- [Verifier](../../../scripts/edge/four_face_cap_support_certificate.py)
- [Exact witness data](../../../data/edge/four_face_cap_support_certificate.json)

The verifier checks this support restriction only. It does not certify
that the eight individual developments are nonoverlapping, since that is
unnecessary for excluding supported nonoverlapping layouts. Ordinary
petal unfoldability follows independently from the convex-pyramid dome
argument in [the five-face proof](five-face-convex-lower-bound.md).
No Lean, Lake, compilation, or kernel verification was performed.

## 5. Consequence for the proposed extension

The proof for [triangular bipyramids](triangular-bipyramid-unfolding.md)
works because each of its two three-face mantles supports at least two of
three common boundary edges. Their support sets must intersect.

A tetrahedron glued to a convex quadrangular pyramid across a triangular
facet leaves a three-face mantle and the four-face cap studied here. The
latter need not have two supported boundary edges. Thus that particular
pigeonhole argument cannot establish unfoldability of this larger class.
A successful extension must use an additional compatibility property of
the two particular caps or allow layouts that cross the selected hinge's
supporting line. No such extension is claimed here.
