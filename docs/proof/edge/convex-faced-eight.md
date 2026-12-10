# Eight convex faces suffice for edge ununfoldability

Research proof, 2026-12-10. The mathematical argument below is complete.
Lean sources accompanying it are uncompiled drafts; their exact scope is
listed at the end. The sharp minimum over all convex-faced surfaces remains
open.

## Theorem

There is an embedded, star-shaped polyhedral sphere with **eight vertices,
fourteen edges, and eight strictly convex faces** that has no connected
edge unfolding with disjoint face interiors. Its coordinates are integers
of absolute value at most four. No adjacent faces are coplanar. The graph is
simple and three-connected, and has the combinatorics of a gyrobifastigium.

The obstruction applies even when unrelated face boundaries may touch in the
plane and when the retained hinge graph is allowed to have cycles. Original
quadrilaterals stay intact; their diagonals are not available as cuts.

This gives an eight-face construction below the nine-face construction of
Lubiw–Lucier located in the literature audit. It does not establish that eight
is the global minimum. The [local lower bound](local-overlap-minima.md)
does prove eight minimal for unavoidable 1-local overlap. The earlier
nine-face construction remains credited to its
authors. See [the comparison below](#literature-and-scope).

The subsequent [seven-vertex construction](convex-faced-seven-vertices.md)
improves this example's counts further to `(7,13,8)`. The present symmetric
example is retained for its especially simple geometry and proof.

![Integer eight-face surface and a forced cut cycle.](../../figures/convex_faced_eight.png)

## 1. Integer coordinates and original faces

| Vertex | Coordinates |
|---|---|
| 0 | `(-4,-1,0)` |
| 1 | `(0,1,-4)` |
| 2 | `(0,1,4)` |
| 3 | `(4,-1,0)` |
| 4 | `(-1,0,1)` |
| 5 | `(-1,0,-1)` |
| 6 | `(1,0,1)` |
| 7 | `(1,0,-1)` |

The original face boundary cycles are:

| Face | Cycle | Shape |
|---|---|---|
| 0 | `0,4,5` | Triangle |
| 1 | `1,2,6,7` | Trapezoid |
| 2 | `3,6,7` | Triangle |
| 3 | `0,3,6,4` | Trapezoid |
| 4 | `0,3,7,5` | Trapezoid |
| 5 | `1,5,7` | Triangle |
| 6 | `1,2,4,5` | Trapezoid |
| 7 | `2,4,6` | Triangle |

Cycles specify boundaries, not a common outward orientation. The four middle
vertices form the square cycle

\[
4\longrightarrow5\longrightarrow7\longrightarrow6\longrightarrow4.
\]

Its four edges have length 2. The eight edges joining a middle vertex to
one of the remaining vertices have length \(\sqrt{11}\). The two edges
`03` and `12` have length 8. Each triangle is isosceles, and each
quadrilateral is an isosceles trapezoid with parallel sides of lengths
2 and 8.

## 2. An actual embedded, star-shaped sphere

Define two convex solids by linear inequalities:

\[
\begin{aligned}
K_-={}&\{(x,y,z):-1\le y\le0,\quad
 |x|\le1-3y,\quad |z|\le1+y\},\\
K_+={}&\{(x,y,z):0\le y\le1,\quad
 |x|\le1-y,\quad |z|\le1+3y\}.
\end{aligned}
\]

The redundant endpoint inequalities \(y\ge-1\) and \(y\le1\) make the
description explicit. Their equality sets at the extreme heights are the
edges `03` and `12`, respectively, not additional faces.

The vertices of \(K_-\) are `0,3,4,5,6,7`; its boundary consists of the
four lower faces `045`, `367`, `0364`, `0375` and the square `4576` at
\(y=0\). The vertices of \(K_+\) are `1,2,4,5,6,7`; it has the four
upper faces `157`, `246`, `1267`, `1245` and the same square.

The two solids intersect exactly in that square and lie on its opposite
sides. Gluing two convex three-balls along a whole boundary disk gives a
three-ball. Its boundary is precisely the eight listed faces. In particular,
there are no face crossings or hidden self-intersections. Faces within
either cap meet only in their prescribed common cells, and faces belonging
to opposite caps can meet only on the shared square boundary.

Every listed face is planar and strictly convex. The triangle side lengths
above are nondegenerate. Each trapezoid has positive height \(\sqrt2\),
positive parallel sides, and strictly positive corner turns. The eight face
planes have normals proportional to

\[
(\pm1,3,0),\quad (0,-1,\pm1),\quad
(\pm1,1,0),\quad (0,-3,\pm1).
\]

The corresponding adjacent planes are distinct. The exact checker also
verifies every plane equation and strict face turn directly over the
integers, as well as the complete incidence graph and three-connectivity.

The origin belongs to both convex solids and is interior to their union;
for example, the open coordinate box of radius \(1/4\) is contained in
the union. Every segment from the origin to either cap stays in its convex
solid. Thus the union is star-shaped about an interior point, in the usual
strong sense that every surface point is visible from that point.

The union is not convex: the midpoint of vertices `0` and `2` is
\((-2,0,2)\), which is outside the middle square and hence outside the
solid. This is a convex-faced, topologically convex example, not a
geometrically convex one.

For an explicit convex realization of the same incidences, replace each
outer coordinate `4` or `-4` by `1` or `-1`, leaving the middle square and
the heights unchanged. The resulting solid is
\(\{|x|\le1,\ |z|\le1,\ |x|+y\le1,\ |z|-y\le1\}\), an
intersection of eight half-spaces with exactly the same face cycles.
This also verifies topological convexity directly.

## 3. One strict angle inequality

Let \(\alpha\) be an acute angle of a trapezoid, and let \(\beta\)
be a base angle of a triangle. Both lie in \((0,\pi/2)\). Dot products
give

\[
\cos\alpha=\frac3{\sqrt{11}},\qquad
\cos\beta=\frac1{\sqrt{11}}.
\]

Since

\[
\frac9{11}>\frac34,\qquad
\frac1{11}<\frac14,
\]

monotonicity of cosine on \([0,\pi]\) gives

\[
\alpha<\frac\pi6,\qquad \beta>\frac\pi3.
\]

The middle corners of a trapezoid have angle
\(q=\pi-\alpha>5\pi/6\). Therefore

\[
\boxed{\ 2q+\beta>2\pi.\ }
\]

The strict arithmetic certificates for these comparisons are just
\(36>33\) and \(4<11\). No decimal approximation or limit argument
is needed.

At each middle vertex, two trapezoids and two triangles occur alternately.
If the two hinges connecting a triangle corner to the two neighboring
trapezoid corners are both retained, all three corners have one planar
image. Their incident interior sectors have total angle \(2q+\beta>2\pi\).
They cannot have disjoint interiors: intersecting a sufficiently small
circle centered at the common corner would give disjoint open arcs of
total length greater than the circle's circumference. Thus every such pair
of retained hinges is forbidden. This is an interior-overlap obstruction,
not a prohibition on boundary contact.

## 4. Four forced paths form a cut cycle

Each triangle has one edge of the middle square and an outer tip:

| Middle edge \(uv\) | Tip \(w\) | Triangle |
|---|---|---|
| `45` | `0` | `045` |
| `57` | `1` | `157` |
| `76` | `3` | `367` |
| `64` | `2` | `246` |

At endpoint \(u\), the preceding angle inequality says that the middle
edge \(uv\) and spoke \(uw\) cannot both be retained. The corresponding
statement holds at \(v\). Consequently:

\[
uv\text{ is cut}\quad\text{or}\quad
uw\text{ and }wv\text{ are both cut}.
\]

In either case the cut graph contains a path from \(u\) to \(v\)
inside this triangle: use its middle edge, or use the two-spoke detour
through its tip. The four triangles have distinct tips. Concatenating
these four paths around the middle square therefore gives a simple cycle
consisting entirely of cut edges.

If a connected nonoverlapping edge layout existed, restrict its retained
hinges to a dual spanning tree without changing any face placement.
For a cellular sphere, the complementary primal edges form a spanning
tree. The forced cut cycle is impossible in that tree. Hence the assumed
layout does not exist.

There is also a direct proof that avoids tree duality. The two lower
trapezoids form one group, and the two upper trapezoids form another.
A triangle has two spoke adjacencies to one group and its middle-edge
adjacency to the other. The angle obstruction prevents retaining the
middle-edge adjacency together with either spoke adjacency. Thus no
triangle can connect the two groups. The only direct trapezoid-to-trapezoid
adjacencies stay within a group, along `03` or `12`. The retained dual
graph is therefore disconnected. This also excludes connected layouts
with additional hinges or holes directly.

## 5. Exact replay and Lean scope

The standard-library checker
[`convex_faced_eight_certificate.py`](../../../scripts/edge/convex_faced_eight_certificate.py)
checks the integer coordinates, all face planes and strict convexity tests,
the original incidence structure, and the strict angle comparisons.
It independently enumerates all 1,176 spanning trees and checks that each
violates at least one of the eight necessary cut clauses. The proof above
does not depend on that enumeration.

```sh
python scripts/edge/convex_faced_eight_certificate.py
```

The accompanying Lean development formalizes the finite incidence and
retained-graph disconnection argument as an **uncompiled draft**. It does
not yet turn the integer coordinates into an actual `PolyhedralSurface`
or derive the local corner-sector inequality for arbitrary rigid layouts
in the repository's surface model. Therefore the complete mathematical
theorem above is not yet a complete geometric Lean theorem or a Palomar
submission. No Lean, Lake, build, compilation, elaboration, kernel audit,
or CI was run.

## 6. Consequences for the minimum problem

This construction alone, together with the proved lower bounds, gives

\[
6\le V_{\min}\le8,\qquad
10\le E_{\min}\le14,\qquad
6\le F_{\min}\le8.
\]

The [stronger seven-vertex construction](convex-faced-seven-vertices.md)
now improves the vertex and edge upper bounds to 7 and 13. Its current
sharpness target has **46** incidence types, with **31** still open.
The temporary `(8,14,8)` target had 70 types; it is no longer the active
minimum target. The original larger census and its identifiers are retained
for provenance; the present example is `CF084`. Counting types does not
settle their continuous geometry.

## Literature and scope

Lubiw and Lucier explicitly construct an ununfoldable star-shaped surface
with nine convex faces; Lucier's thesis gives the detailed construction.
The present example has one fewer face and one fewer edge, with the same
eight vertices. The 2019/2022 examples of Akitaya et al. with six faces or
six vertices use nonconvex original faces and therefore do not answer the
convex-faced question.

The audit searched for eight-face examples, convex-faced no-net polyhedra,
and gyrobifastigia, and checked the primary sources below. No earlier
eight-convex-face obstruction was located. This supports comparison with
the audited nine-face construction; it is not an exhaustive priority
certification. The local-overlap method itself has clear precedents in
Bern et al. and Lubiw–Lucier.

- A. Lubiw and B. Lucier, *Local Overlaps in Unfoldings of Polyhedra*,
  workshop abstract, 2005/2006, §3.
  [Author-hosted PDF](https://cs.uwaterloo.ca/~alubiw/papers/localunf.pdf).
- B. Lucier, *Unfolding and Reconstructing Polyhedra*, M.Math. thesis,
  University of Waterloo, 2006, §4.4.
  [University record](https://uwspace.uwaterloo.ca/items/69b70b9e-d3ba-4e86-98fc-042f61dea62f).
- H. Akitaya, E. Demaine, D. Eppstein, T. Tachi, and R. Uehara,
  *Minimal Ununfoldable Polyhedron*, JCDCGGG 2019 extended abstract.
  [Author-hosted PDF](https://erikdemaine.org/papers/MinimalUnunfoldable_JCDCGGG2019/paper.pdf).
  Journal successor: *Ununfoldable polyhedra with 6 vertices or 6 faces*,
  Computational Geometry 103 (2022), 101857.
- E. Demaine and J. O'Rourke, *Updates to Chapter 22, Section 22.4*,
  September 3, 2025.
  [Official update](https://gfalop.org/updates/22.4.pdf).
