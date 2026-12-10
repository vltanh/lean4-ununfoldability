# Seven vertices and eight convex faces suffice

Research proof, 2026-12-10. This is a complete mathematical construction and
nonexistence proof. The accompanying Lean components remain uncompiled;
the final actual-surface Lean bridge is still outstanding. The unrestricted
sharp minima for convex-faced edge ununfoldability are not claimed.

## Theorem

There is an embedded, star-shaped, topologically convex polyhedron with

\[
\boxed{(V,E,F)=(7,13,8)}
\]

whose eight original faces are strictly convex and which admits no
edge-connected planar layout with pairwise disjoint face interiors. All
coordinates are integers, and no adjacent faces are coplanar. The original
faces consist of six triangles and two quadrilaterals.

The obstruction allows boundary contacts and applies to arbitrary connected
retained hinge graphs. It is proved by seven local angle constraints and
three forced cut paths, without enumerating layouts. An exact arithmetic
checker independently verifies the geometry and all 585 spanning trees.

This improves all three counts of the nine-face Lubiw–Lucier construction
located in the literature audit: `(8,15,9)` becomes `(7,13,8)`. The symmetric
[`(8,14,8)` example](convex-faced-eight.md) found along the way is retained
as an especially simple illustration of the same forced-path idea.

![The seven-vertex surface and its three forced cut paths. Height is enlarged by a factor of four in the surface view.](../../figures/convex_faced_seven.png)

## 1. Coordinates and intact faces

| Vertex | Coordinates |
|---|---|
| 0 | `(9,4,-1)` |
| 1 | `(-7,4,-1)` |
| 2 | `(-1,-8,1)` |
| 3 | `(5,16,1)` |
| 4 | `(0,0,0)` |
| 5 | `(1,0,0)` |
| 6 | `(1,4,0)` |

| Face | Original boundary cycle |
|---|---|
| 0 | `0,1,4,5` |
| 1 | `2,3,6,4` |
| 2 | `2,3,5` |
| 3 | `2,4,5` |
| 4 | `3,5,6` |
| 5 | `0,5,6` |
| 6 | `0,1,6` |
| 7 | `1,4,6` |

Cycles specify boundaries; they need not all have the same outward
orientation. The complete edge set is

\[
\{01,05,06,14,16,23,24,25,35,36,45,46,56\}.
\]

The degree sequence is \((3,3,3,3,4,5,5)\). The original graph is
simple and three-connected, checked directly by deleting each set of at
most two vertices. The embedded spherical incidence is consequently
combinatorially realizable by a convex polyhedron. This is the meaning of
topological convexity here; the displayed solid itself is nonconvex.

## 2. Geometry from two convex pyramids

Let

\[
K_-=\operatorname{conv}\{0,1,4,5,6\},\qquad
K_+=\operatorname{conv}\{2,3,4,5,6\}.
\]

The four vertices `0,1,4,5` are coplanar in \(y+4z=0\) and form a
strictly convex trapezoid. With apex `6`, they form the convex
quadrilateral pyramid \(K_-\). Similarly, `2,3,6,4` lie in
\(4x-y-4z=0\) and form a strictly convex trapezoid; their pyramid
with apex `5` is \(K_+\).

The exact half-space descriptions are:

| Solid | Its five defining inequalities |
|---|---|
| \(K_-\) | \(-y-4z\le0\), \(x+8z\le1\), \(y\le4\), \(-4x+y+32z\le0\), \(z\le0\) |
| \(K_+\) | \(-4x+y+4z\le0\), \(4x-y\le4\), \(-y-8z\le0\), \(x-4z\le1\), \(-z\le0\) |

At \(z=0\), either description gives exactly the filled triangle

\[
\Delta=\operatorname{conv}\{4,5,6\}
=\{(x,y,0):0\le y\le4x,\ x\le1\}.
\]

The pyramids lie in opposite closed half-spaces and intersect exactly in
this triangular facet. Their union is therefore a three-ball; its boundary
is the eight listed original faces. This proves embeddedness and the
absence of nonincident face intersections. Every listed face is strictly
convex, and direct comparison of its plane normals shows that no adjacent
faces are coplanar.

The point

\[
c=(2/3,4/3,0)
\]

lies in the relative interior of \(\Delta\) and is an interior point of
\(K_-\cup K_+\). For a completely explicit neighborhood, the cube of
coordinate radius \(1/32\) around \(c\) lies in the union: its lower
half lies in \(K_-\), and its upper half in \(K_+\), as follows by
substitution in the inequalities above. Both convex pyramids contain
\(c\), so every segment from \(c\) to a point of either pyramid
stays in the union. The example is thus star-shaped about an interior
point.

## 3. Fourteen exact corner-angle comparisons

Write \(\theta_{f,v}\) for the interior angle of face \(f\) at its
vertex \(v\). For the two incident edge vectors \(a,b\), let

\[
d=a\cdot b,\qquad N=(a\cdot a)(b\cdot b).
\]

Then \(\cos\theta_{f,v}=d/\sqrt N\), and strict convexity places
every angle in \((0,\pi)\). The following table is obtained directly
from the integer coordinates.

| \((f,v)\) | \(d\) | \(N\) | Bound |
|---|---:|---:|---|
| `(0,4)` | -7 | 66 | \(\theta>9\pi/12\) |
| `(0,5)` | -8 | 81 | \(\theta>10\pi/12\) |
| `(1,4)` | -33 | 1122 | \(\theta>11\pi/12\) |
| `(1,6)` | -52 | 2737 | \(\theta>11\pi/12\) |
| `(2,5)` | -135 | 18837 | \(\theta>11\pi/12\) |
| `(3,4)` | -1 | 66 | \(\theta>6\pi/12\) |
| `(3,5)` | 2 | 69 | \(\theta>5\pi/12\) |
| `(4,5)` | 64 | 4368 | \(\theta>0\) |
| `(4,6)` | -48 | 2576 | \(\theta>10\pi/12\) |
| `(5,5)` | 16 | 1296 | \(\theta>4\pi/12\) |
| `(5,6)` | 0 | 1040 | \(\theta=6\pi/12\) |
| `(6,6)` | -63 | 4225 | \(\theta>11\pi/12\) |
| `(7,4)` | 9 | 1122 | \(\theta>4\pi/12\) |
| `(7,6)` | 8 | 1105 | \(\theta>5\pi/12\) |

These comparisons require only integer arithmetic. For example,

\[
\cos^2(11\pi/12)=\frac{2+\sqrt3}{4}.
\]

For a negative \(d\), the bound
\(\theta>11\pi/12\) is certified by

\[
4d^2-2N>0,\qquad (4d^2-2N)^2>3N^2.
\]

For a positive \(d\), the bound
\(\theta>5\pi/12\), using
\(\cos^2(5\pi/12)=(2-\sqrt3)/4\), is certified by

\[
2N-4d^2>0,\qquad (2N-4d^2)^2>3N^2.
\]

The bounds at \(\pi/3,\pi/2,3\pi/4,5\pi/6\) use respectively
the familiar cosine values \(1/2,0,-\sqrt2/2,-\sqrt3/2\), with the
displayed signs of \(d\). The positive-angle bound follows from
\(d^2<N\). All these strict integer inequalities are included in the
exact checker. There are no floating-point angle estimates in the proof.

## 4. Seven necessary cut clauses

If a sequence of incident faces remains joined through its intervening
original edges, the corners at the common vertex have the same planar
image. A small circle around that image meets their interiors in arcs
whose lengths equal their angles times the radius. Pairwise disjoint
interiors therefore require that the total angle be at most \(2\pi\).

Each row below is a consecutive face chain at the indicated vertex.
The angle bounds above make its sum strictly greater than \(2\pi\).
At least one of its intervening edges must consequently be cut.

| Vertex | Face chain | Lower sum, in units \(\pi/12\) | Necessary cut clause |
|---:|---|---:|---|
| 4 | `0–7–1` | \(>24\) | `14` or `46` |
| 6 | `1–7–6` | \(>27\) | `46` or `16` |
| 4 | `0–3–1` | \(>26\) | `45` or `24` |
| 5 | `0–3–2` | \(>26\) | `45` or `25` |
| 5 | `0–5–4–2` | \(>25\) | `05` or `56` or `35` |
| 6 | `1–4–5` | \(>27\) | `36` or `56` |
| 6 | `4–5–6` | \(>27\) | `56` or `06` |

The single equality \(\theta_{5,6}=\pi/2\) causes no problem:
every affected sum also contains strict bounds. A sector above a full
turn forces positive interior overlap, so allowing unrelated boundary
contacts does not evade any clause.

## 5. Three paths force a cut cycle

The first two clauses force a cut path from `4` to `6`: either edge `46`
is cut, or both `14` and `16` are cut, giving `4–1–6`.

The next two clauses force a cut path from `4` to `5`: use `45` if it is
cut; otherwise `24` and `25` give `4–2–5`.

The final three clauses force a cut path from `5` to `6`. If `56` is
cut, use it. Otherwise both `36` and `06` must be cut, and at least one
of `05` and `35` must be cut. This gives either `5–0–6` or `5–3–6`.

These three paths have disjoint internal vertices: their possible internal
vertices are respectively `1`, `2`, and one of `0,3`. Their union is a
simple cycle of cut edges around the triangle `456`.

A connected nonoverlapping edge layout can be restricted to a spanning
tree of retained dual edges, with all face placements unchanged. On this
cellular sphere, the complementary primal cut edges then form a spanning
tree. The forced cut cycle contradicts that fact. Thus the required edge
layout cannot exist.

Alternatively, the accompanying combinatorial Lean draft proves directly
that every connected subgraph of the original dual graph violates one of
the seven clauses. Its proof gives a two-coloring preserved by all locally
permitted retained hinges, with faces `0` and `1` assigned different
colors. This stronger finite statement avoids a tree assumption entirely.

## 6. Verification and formalization status

Run the exact standard-library replay with:

```sh
python scripts/edge/convex_faced_seven_vertex_certificate.py
```

It checks the two convex pyramids by integer half-spaces and rational
vertex enumeration, all original face planes and strict convexity tests,
three-connectivity, fourteen exact cosine comparisons, and the seven
consecutive corner chains. It also independently verifies:

- all **585** primal spanning trees and their dual complements;
- all **8,192** original-edge cut subsets;
- an explicit simple cut cycle for every one of the **1,900** subsets
  satisfying all seven local clauses;
- no connected retained dual graph among those 1,900 subsets.

The replay data are
[`convex_faced_seven_vertex_certificate.json`](../../../data/edge/convex_faced_seven_vertex_certificate.json).
The hand proof in Sections 4–5 makes exhaustive enumeration unnecessary
for the mathematical result.

[`SevenVertexTrees.lean`](../../../Ununfoldability/Edge/ConvexFaced/SevenVertexTrees.lean)
is an uncompiled proof of the exact finite incidence and connected-graph
obstruction. [`SevenVertexAngles.lean`](../../../Ununfoldability/Edge/ConvexFaced/SevenVertexAngles.lean)
computes the fourteen corner angles from their actual incident integer
vectors, proves the strict sector sums, and derives an excessive retained
sector for every connected subgraph of the original dual.
[`CornerConeOverlap.lean`](../../../Ununfoldability/Edge/ConvexFaced/CornerConeOverlap.lean)
proves that a direction strictly inside both incident-edge cones gives an
actual common interior point of two convex regions, with the point and its
positive scale constructed explicitly. It also proves that two faces on
the same side of a shared hinge overlap, so disjoint interiors force
successive corner orientations to agree.
[`PolarFanOverlap.lean`](../../../Ununfoldability/Edge/ConvexFaced/PolarFanOverlap.lean)
then derives actual overlap from angular excess in three- and four-face
fans whose incident points are expressed in coherent polar coordinates.
The remaining connections are construction of the actual `PolyhedralSurface`
and derivation of those coherent polar coordinates and source angles from
arbitrary rigid face placements. Those connections remain outside the
current Lean theorem chain.
The complete mathematical result is therefore not yet a complete
Palomar formalization. No Lean, Lake, build, compilation, elaboration,
kernel audit, or CI was run.

## 7. Consequences and remaining question

The [universal local lower bound](local-overlap-minima.md) proves that
every eligible surface with at most six vertices or at most seven faces
admits a tree without an excessive connected vertex sector. Therefore this
construction attains the **sharp local-overlap minima `(7,13,8)`**, also
within the star-shaped subclass. Its mathematical proof and exact
lower-bound certificate are complete at that local level.

The established unrestricted bounds for this convex-faced class are now

\[
\boxed{
6\le V_{\min}\le7,\qquad
10\le E_{\min}\le13,\qquad
6\le F_{\min}\le8.}
\]

To prove the displayed construction attains all three sharp minima,
one would need to prove unfoldability for every eligible realization
with \(V\le6\) or \(F\le7\). Euler would then supply
\(E\ge7+8-2=13\). These universal lower bounds remain open.

There are **46** incidence types in that target: 10 with at most six
vertices, 44 with at most seven faces, and 8 in their intersection.
Fifteen already have universal unfolding proofs, leaving **31 open
geometric families**. The original 314-type archive retains its identifiers;
the new obstruction is `CF022`, and the symmetric eight-vertex example
is `CF084`.

The obstruction has only three negative-curvature vertices (`4,5,6`).
Thus a general assertion that three or fewer such vertices guarantee
edge unfoldability, or even freedom from unavoidable local overlap,
is false. This observation does not settle the remaining six-vertex
or seven-face cases.

## Literature comparison

The audited primary construction of Lubiw–Lucier has eight vertices,
fifteen edges, and nine convex faces. Their work also develops local-angle
obstructions, so the method is not being claimed as new. The present
integer fixture and its forced-path proof give the smaller triple above.
The literature audit did not locate an earlier convex-faced construction
with seven vertices or eight faces; this is a reported search result,
not a definitive priority certification.

- A. Lubiw and B. Lucier, *Local Overlaps in Unfoldings of Polyhedra*,
  2005/2006, §3.
  [Author-hosted PDF](https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf).
- B. Lucier, *Unfolding and Reconstructing Polyhedra*, M.Math. thesis,
  University of Waterloo, 2006, §4.4.
  [University record](https://uwspace.uwaterloo.ca/items/69b70b9e-d3ba-4e86-98fc-042f61dea62f).
- H. Akitaya, E. Demaine, D. Eppstein, T. Tachi, and R. Uehara,
  *Minimal Ununfoldable Polyhedron*, 2019 extended abstract; journal
  successor *Ununfoldable polyhedra with 6 vertices or 6 faces*, 2022.
  [Author-hosted precursor](https://erikdemaine.org/papers/MinimalUnunfoldable_JCDCGGG2019/paper.pdf).
  Their smaller-count examples have nonconvex original faces.
- E. Demaine and J. O'Rourke, *Updates to Chapter 22, Section 22.4*,
  September 3, 2025.
  [Official update](https://gfalop.org/updates/22.4.pdf).
